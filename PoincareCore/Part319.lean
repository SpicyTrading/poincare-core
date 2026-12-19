/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.CompactOpen
import PoincareCore.Part311
import PoincareCore.Part312
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => AddCircle
local notation:max "Qe" => IsManifold
local notation:max "Qf" => Continuous
local notation:max "Qg" => ContDiff
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => HasDerivAt
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => IsCompact
local notation:max "Qo" => TangentBundle
local notation:max "Qp" => MDifferentiableAt
local notation:max "Qq" => NormedAddCommGroup
local notation:max "Qr" => DifferentiableAt
local notation:max "Qs" => HasCompactSupport
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => MeasurableSet
local notation:max "Qv" => NormedSpace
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
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem h8n
    {f : aW → M} {p : aW}
    (hf : Qt (𝓡 2) (𝓡 n) ∞ f p) (v : aW) :
    Qt (𝓡 2) ((𝓡 n).prod (𝓡 n)) ∞
      (fun q => (⟨f q, mfderiv (𝓡 2) (𝓡 n) f q v⟩ : Qo (𝓡 n) M)) p := by
  have hv : Qt (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun q : aW => (⟨q, v⟩ : Qo (𝓡 2) aW)) p := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  exact (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hv hf
omit [Qe (𝓡 n) ∞ M] in
theorem k7a
    {f : aW → M} {x s : ℝ}
    (hf : Qp (𝓡 2) (𝓡 n) f (g8 x s)) :
    jV (fun y => f (g8 y s)) x =
      mfderiv (𝓡 2) (𝓡 n) f (g8 x s)
        (EuclideanSpace.single (0 : Fin 2) 1) := by
  have w8 := c9W s x
  have hmd : Qp 𝓘(ℝ, ℝ) (𝓡 2)
      (fun y => g8 y s) x := w8.differentiableAt.mdifferentiableAt
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun y => g8 y s) x 1 =
      EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [mfderiv_eq_fderiv, w8.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ _
  have hchain := mfderiv_comp_apply x hf hmd (1 : ℝ)
  rw [hd] at hchain
  exact hchain
omit [Qe (𝓡 n) ∞ M] in
theorem k7b
    {f : aW → M} {x s : ℝ}
    (hf : Qp (𝓡 2) (𝓡 n) f (g8 x s)) :
    jV (fun t => f (g8 x t)) s =
      mfderiv (𝓡 2) (𝓡 n) f (g8 x s)
        (EuclideanSpace.single (1 : Fin 2) 1) := by
  have w8 := cZT x s
  have hmd : Qp 𝓘(ℝ, ℝ) (𝓡 2) (g8 x) s :=
    w8.differentiableAt.mdifferentiableAt
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (g8 x) s 1 =
      EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [mfderiv_eq_fderiv, w8.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ _
  have hchain := mfderiv_comp_apply s hf hmd (1 : ℝ)
  rw [hd] at hchain
  exact hchain
theorem uva
    {f : aW → M} {O : Set aW} (hO : IsOpen O)
    (hf : Ql (𝓡 2) (𝓡 n) ∞ f O) {q : ℝ × ℝ}
    (hq : g8 q.1 q.2 ∈ O) :
    Qt 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ => (⟨f (g8 z.1 z.2),
        jV (fun y => f (g8 y z.2)) z.1⟩ :
          Qo (𝓡 n) M)) q := by
  have hP : Qm 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (fun z : ℝ × ℝ => g8 z.1 z.2) := by
    apply contMDiff_iff_contDiff.mpr
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · simpa [g8] using (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
    · simpa [g8] using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
  have h := (h8n (hf.contMDiffAt (hO.mem_nhds hq))
    (EuclideanSpace.single (0 : Fin 2) 1)).comp q (hP q)
  apply h.congr_of_eventuallyEq
  filter_upwards [(hP q).continuousAt (hO.mem_nhds hq)] with z hz
  congr 1
  exact k7a
    ((hf.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp))
theorem uvb
    {f : aW → M} {O : Set aW} (hO : IsOpen O)
    (hf : Ql (𝓡 2) (𝓡 n) ∞ f O) {q : ℝ × ℝ}
    (hq : g8 q.1 q.2 ∈ O) :
    Qt 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ => (⟨f (g8 z.1 z.2),
        jV (fun t => f (g8 z.1 t)) z.2⟩ :
          Qo (𝓡 n) M)) q := by
  have hP : Qm 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (fun z : ℝ × ℝ => g8 z.1 z.2) := by
    apply contMDiff_iff_contDiff.mpr
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · simpa [g8] using (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
    · simpa [g8] using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
  have h := (h8n (hf.contMDiffAt (hO.mem_nhds hq))
    (EuclideanSpace.single (1 : Fin 2) 1)).comp q (hP q)
  apply h.congr_of_eventuallyEq
  filter_upwards [(hP q).continuousAt (hO.mem_nhds hq)] with z hz
  congr 1
  exact k7b
    ((hf.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT
variable {E : Type*} [Qq E] [Qv ℝ E]
  {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
theorem lau
    {dQ : ℝ × E → M} {h : aW → E} {s : ℝ} {p : aW}
    (aaV : Qp 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, h p))
    (hh : Qr ℝ h p) (w : aW) :
    mfderiv (𝓡 2) (𝓡 n) (fun q => dQ (s, h q)) p w =
      mfderiv 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, h p) (0, fderiv ℝ h p w) := by
  have harg := (hasFDerivAt_const s p).prodMk hh.hasFDerivAt
  have hd : mfderiv (𝓡 2) 𝓘(ℝ, ℝ × E) (fun q => (s, h q)) p w =
      (0, fderiv ℝ h p w) := by
    rw [mfderiv_eq_fderiv, harg.fderiv]
    rfl
  have hc := mfderiv_comp_apply p aaV harg.differentiableAt.mdifferentiableAt w
  rw [hd] at hc
  exact hc
theorem uuT
    {dQ : ℝ × E → M} {h k : aW → E} {s : ℝ} {p : aW}
    (aaV : Qp 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, h p))
    (hh : Qr ℝ h p) (hk : Qr ℝ k p)
    (hvalue : h p = k p) (hderiv : fderiv ℝ h p = fderiv ℝ k p) (w : aW) :
    mfderiv (𝓡 2) (𝓡 n) (fun q => dQ (s, h q)) p w =
      mfderiv (𝓡 2) (𝓡 n) (fun q => dQ (s, k q)) p w := by
  have hp : (h p, fderiv ℝ h p w) = (k p, fderiv ℝ k p w) :=
    Prod.ext hvalue (congrArg (fun L : aW →L[ℝ] E => L w) hderiv)
  have nQ := congrArg (fun q : E × E =>
    (mfderiv 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, q.1) (0, q.2) :
      Qa ℝ (Fin n))) hp
  exact (lau aaV hh w).trans
    (nQ.trans (lau (hvalue ▸ aaV) hk w).symm)
theorem uuU
    [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (r : ℝ) {dQ : ℝ × E → M}
    {h k : aW → E} {s : ℝ} {p : aW}
    (aaV : Qp 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, h p))
    (hh : Qr ℝ h p) (hk : Qr ℝ k p)
    (hvalue : h p = k p) (hderiv : fderiv ℝ h p = fderiv ℝ k p) :
    aE9 g r (fun q => dQ (s, h q)) p =
      aE9 g r (fun q => dQ (s, k q)) p := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  let L : E × (aW →L[ℝ] E) → ℝ := fun q =>
    (r * g.inner (dQ (s, q.1))
      (mfderiv 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, q.1) (0, q.2 (B 0)))
      (mfderiv 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, q.1) (0, q.2 (B 0))) +
    r⁻¹ * g.inner (dQ (s, q.1))
      (mfderiv 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, q.1) (0, q.2 (B 1)))
      (mfderiv 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, q.1) (0, q.2 (B 1)))) / 2
  have oA (u : aW → E) (hu : Qr ℝ u p)
      (hP : Qp 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (s, u p)) :
      aE9 g r (fun q => dQ (s, u q)) p = L (u p, fderiv ℝ u p) := by
    simp only [aE9, xZ,
      lau hP hu, L, B]
  have hp : (h p, fderiv ℝ h p) = (k p, fderiv ℝ k p) := Prod.ext hvalue hderiv
  exact (oA h hh aaV).trans ((congrArg L hp).trans
    (oA k hk (hvalue ▸ aaV)).symm)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open abq ah8 aRH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem udE
    (g : RiemannianMetric n M) (r : ℝ) (b : M) (f : aW → M)
    {U : Set aW} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) ∞ f U)
    (hfU : MapsTo f U (extChartAt (𝓡 n) b).source)
    (V : aW → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ ∞ V)
    {v : ℝ × aW → M} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v
      (Ioo (-epsilon) epsilon ×ˢ U))
    (jU : ∀ s ∈ Ioo (-epsilon) epsilon, ∀ z ∈ U,
      v (s, z) ∈ (extChartAt (𝓡 n) b).source ∧
        extChartAt (𝓡 n) b (v (s, z)) =
          extChartAt (𝓡 n) b (f z) + s • V z)
    (z : aW) (hz : z ∈ U) :
    let u := (extChartAt (𝓡 n) b) ∘ f
    let B := g.c7 (extChartAt (𝓡 n) b).symm
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    HasDerivAt (fun s => aE9 g r (fun p => v (s, p)) z)
      (r * B (u z) (aco (aaZ B) u V (e 0) z)
        (fderiv ℝ u z (e 0)) +
      r⁻¹ * B (u z) (aco (aaZ B) u V (e 1) z)
        (fderiv ℝ u z (e 1))) 0 := by
  let c := extChartAt (𝓡 n) b
  let u := c ∘ f
  let B := g.c7 c.symm
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hu : ContDiffAt ℝ ∞ u z := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source] using hfU hz)).comp z
        (hf.contMDiffAt (hU.mem_nhds hz)))
  have hB : DifferentiableAt ℝ B (u z) :=
    ((g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (c.map_source (hfU hz)))).differentiableAt
        (by simp)
  have hterm (i : Fin 2) := q6.nU8 (u := u) (V := V)
    z (e i) hB (cYl g b (c.map_source (hfU hz)))
    (fun _ _ => g.symm _ _ _) (c7E g b (u z))
  apply (((hterm 0).const_mul r).add ((hterm 1).const_mul r⁻¹)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds
    (show (0 : ℝ) ∈ Ioo (-epsilon) epsilon from ⟨by linarith, hepsilon⟩)] with s hs
  have juv : ContMDiffAt (𝓡 2) (𝓡 n) ∞ (fun p => v (s, p)) z :=
    (hv.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨hs, hz⟩)).comp z
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have heq : (fun p => c (v (s, p))) =ᶠ[𝓝 z] (fun p => u p + s • V p) := by
    filter_upwards [hU.mem_nhds hz] with p hp
    exact (jU s hs p hp).2
  have hd : HasFDerivAt (fun p => u p + s • V p)
      (fderiv ℝ u z + s • fderiv ℝ V z) z :=
    (hu.differentiableAt (by simp)).hasFDerivAt.add
      ((hV.differentiable (by simp) z).hasFDerivAt.const_smul s)
  unfold aE9
  rw [k61 g b (juv.mdifferentiableAt (by simp))
      (jU s hs z hz).1 0 0,
    k61 g b (juv.mdifferentiableAt (by simp))
      (jU s hs z hz).1 1 1]
  dsimp only [Function.comp_def]
  rw [heq.fderiv_eq, hd.fderiv, (jU s hs z hz).2]
  simp only [add_apply, smul_apply, u, B, e, c, Pi.add_apply, Function.comp_apply]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem k64
    (r : ℝ) {f : aW → M} {O : Set aW} (hO : IsOpen O)
    (hf : Ql (𝓡 2) (𝓡 n) ∞ f O) :
    ContDiffOn ℝ ∞ (aE9 g r f) O := by
  intro p hp
  have hfp := hf.contMDiffAt (hO.mem_nhds hp)
  exact (((contDiffAt_const.mul (eqY hfp 0 0)).add
    (contDiffAt_const.mul (eqY hfp 1 1))).div_const 2).contDiffWithinAt
theorem k65 (r : ℝ) (hr : 0 ≤ r)
    (f : aW → M) (p : aW) : 0 ≤ aE9 g r f p := by
  exact div_nonneg (add_nonneg
    (mul_nonneg hr (bZU g f p 0))
    (mul_nonneg (inv_nonneg.mpr hr) (bZU g f p 1))) (by norm_num)
theorem oui
    (A : agw g c0 c1) (r : ℝ)
    (hf : Ql (𝓡 2) (𝓡 n) ∞ A.map ay3)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0) :
    ∀ p ∈ ay3,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0 := by
  have hcont (i j : Fin 2) :
      Qi (fun p => xZ g A.map p i j) ay3 := by
    intro p hp
    exact (eqY
      (hf.contMDiffAt (a8W.mem_nhds hp)) i j).continuousAt.continuousWithinAt
  rw [Measure.restrict_congr_set cfM] at aD2
  have hclosure : ay3 ⊆ closure (interior ay3) := by
    rw [a8W.interior_eq]
    exact subset_closure
  have hdiag := MeasureTheory.Measure.eqOn_of_ae_eq (aD2.mono fun _ h => h.1)
    (continuousOn_const.mul (hcont 0 0)) (continuousOn_const.mul (hcont 1 1)) hclosure
  have mD := MeasureTheory.Measure.eqOn_of_ae_eq (aD2.mono fun _ h => h.2)
    (hcont 0 1) continuousOn_const hclosure
  exact fun p hp => ⟨hdiag hp, mD hp⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.M64
private theorem urN
    {n : ℕ} {M : Type*} [Qb M] [T2Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    {p : aW} (hp : p ∈ interior pJ) (i : Fin 2) :
    xZ g A.map p i i ≤ (2 * A.axD) ^ 2 := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qh (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  let K : ℝ≥0 := ⟨A.axD, A.aLK⟩
  have zO : LipschitzOnWith K A.map (interior pJ) := by
    intro x hx y hy
    change g.edist (A.map x) (A.map y) ≤ _
    rw [edist_dist, dist_eq_norm, ENNReal.coe_nnreal_eq]
    change g.edist (A.map x) (A.map y) ≤
      ENNReal.ofReal A.axD * ENNReal.ofReal ‖x - y‖
    exact A.dme ⟨x, interior_subset hx⟩ ⟨y, interior_subset hy⟩
  have hb := q6.nRj
    (F := Qa ℝ (Fin n)) isOpen_interior zO hp
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one] at hb
  change inner ℝ (mfderiv (𝓡 2) (𝓡 n) A.map p
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ i)) ≤ _
  rw [real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem urJ
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    (hA : Ql (𝓡 2) (𝓡 (n + 1)) 1 A.map (interior pJ))
    (L : aW → ℝ) (hL : Qf L)
    (hL1 : ContDiffOn ℝ 1 L (interior pJ))
    (hquot : ∀ p ∈ pJ, P.circle.quotient (L p) = (A.map p).2) :
    LipschitzOnWith ⟨4 * A.axD,
      mul_nonneg (by norm_num) A.aLK⟩ L pJ := by
  have hnonneg := A.aLK
  have hd (p : aW) (hp : p ∈ interior pJ) :
      Qr ℝ L p :=
    ((hL1 p hp).contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt one_ne_zero
  have hcol (p : aW) (hp : p ∈ interior pJ) (i : Fin 2) :
      ‖fderiv ℝ L p (EuclideanSpace.single i 1)‖ ≤ 2 * A.axD := by
    have hq : P.circle.quotient ∘ L =ᶠ[𝓝 p] Prod.snd ∘ A.map := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      exact hquot q (interior_subset hq)
    have hh := (k9o P t A.map L p
      (((hA p hp).contMDiffAt (isOpen_interior.mem_nhds hp)).mdifferentiableAt one_ne_zero)
      (hd p hp) hq i).trans (urN A hp i)
    have hnonneg : 0 ≤ 2 * A.axD := by positivity
    rw [EuclideanSpace.basisFun_apply] at hh
    simpa only [Real.norm_eq_abs] using
      (sq_le_sq₀ (abs_nonneg _) hnonneg).mp (by simpa only [sq_abs] using hh)
  have hbound (p : aW) (hp : p ∈ interior pJ) :
      ‖fderiv ℝ L p‖ ≤ 4 * A.axD := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i
      fin_cases i <;> simp
    calc
      ‖fderiv ℝ L p v‖ = ‖v 0 • fderiv ℝ L p (EuclideanSpace.single (0 : Fin 2) 1) +
          v 1 • fderiv ℝ L p (EuclideanSpace.single (1 : Fin 2) 1)‖ := by
        conv_lhs => rw [hv, map_add, map_smul, map_smul]
      _ ≤ ‖v 0‖ * ‖fderiv ℝ L p (EuclideanSpace.single (0 : Fin 2) 1)‖ +
          ‖v 1‖ * ‖fderiv ℝ L p (EuclideanSpace.single (1 : Fin 2) 1)‖ := by
        simpa only [norm_smul] using norm_add_le
          (v 0 • fderiv ℝ L p (EuclideanSpace.single (0 : Fin 2) 1))
          (v 1 • fderiv ℝ L p (EuclideanSpace.single (1 : Fin 2) 1))
      _ ≤ ‖v‖ * (2 * A.axD) + ‖v‖ * (2 * A.axD) :=
        add_le_add (mul_le_mul (PiLp.norm_apply_le v 0) (hcol p hp 0)
          (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (PiLp.norm_apply_le v 1) (hcol p hp 1)
            (norm_nonneg _) (norm_nonneg _))
      _ = (4 * A.axD) * ‖v‖ := by ring
  have zO : LipschitzOnWith ⟨4 * A.axD, by positivity⟩
      L (interior pJ) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le hd (fun p hp => hbound p hp)
      gtY.interior
  have hsub : ay3 ⊆ interior pJ := by
    apply interior_maximal _ a8W
    rw [← dPK]
    exact subset_closure
  have hclosure : pJ ⊆ closure (interior pJ) := by
    calc
      pJ = closure ay3 := dPK.symm
      _ ⊆ closure (interior pJ) := closure_mono hsub
  exact (LipschitzOnWith.closure hL.continuousOn zO).mono hclosure
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
variable {E : Type*} [Qq E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem k8L
    (f : ℕ → aW → E) (hf : ∀ j, Qg ℝ 1 (f j))
    (p8 : ∀ j x s, f j (g8 (x + c9) s) = f j (g8 x s))
    (u v : aW → E) (hu : MemLp u 2 mu) (hv : MemLp v 2 mu)
    (hval : Tendsto (fun j => ∫ p in S, ‖f j p - u p‖ ^ 2) atTop (𝓝 0))
    (hder : Tendsto (fun j => ∫ p in S,
      ‖fderiv ℝ (f j) p (EuclideanSpace.single (0 : Fin 2) 1) - v p‖ ^ 2) atTop (𝓝 0)) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      MemLp (fun x => v (g8 x s)) 2 (volume.restrict (Icc (0 : ℝ) c9)) ∧
      ∃ (k : ℕ → ℕ) (W : ℝ → E), StrictMono k ∧
        Qi W (Icc (0 : ℝ) c9) ∧
        W 0 = W c9 ∧
        W =ᵐ[volume.restrict (Icc (0 : ℝ) c9)] (fun x => u (g8 x s)) ∧
        TendstoUniformlyOn (fun j x => f (k j) (g8 x s)) W
          atTop (Icc (0 : ℝ) c9) ∧
        Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
          ‖fderiv ℝ (f (k j)) (g8 x s) (EuclideanSpace.single (0 : Fin 2) 1) -
            v (g8 x s)‖ ^ 2) atTop (𝓝 0) ∧
        ∀ x ∈ Icc (0 : ℝ) c9,
          W x - W 0 = ∫ t in (0 : ℝ)..x, v (g8 t s) := by
  obtain ⟨k, hk, sO⟩ := umT
    f hf u v hu hv hval hder
  let d := fun j p => fderiv ℝ (f j) p (EuclideanSpace.single (0 : Fin 2) 1)
  have hd (j : ℕ) : Qf (d j) :=
    ((hf j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdl (j : ℕ) : MemLp (d j) 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm (hd j).aestronglyMeasurable).mpr
    exact ((hd j).norm.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  have hi (j : ℕ) (_ : Fin 1) : IntegrableOn (fun p => ‖d (k j) p - v p‖ ^ 2) S volume :=
    (memLp_two_iff_integrable_sq_norm ((hdl (k j)).sub hv).aestronglyMeasurable).mp
      ((hdl (k j)).sub hv)
  have hl (_ : Fin 1) : Tendsto (fun j => ∫ p in S, ‖d (k j) p - v p‖ ^ 2)
      atTop (𝓝 0) := hder.comp hk.tendsto_atTop
  obtain ⟨l, jmv, umV⟩ := oxP
    (fun j (_ : Fin 1) => d (k j)) (fun _ => v) hi hl
  filter_upwards [sO, umV, k8K hv] with s hs hds hvs
  obtain ⟨W, hW, hWu, hlim⟩ := hs
  have hT : 0 < c9 := by unfold c9; positivity
  have j6 (j : ℕ) : f (k j) (g8 c9 s) =
      f (k j) (g8 0 s) := by simpa only [zero_add] using p8 (k j) 0 s
  have h0 : Tendsto (fun j => f (k j) (g8 c9 s)) atTop (𝓝 (W 0)) := by
    simpa only [j6] using hlim.tendsto_at ⟨le_rfl, hT.le⟩
  have rP : W 0 = W c9 :=
    (tendsto_nhds_unique (hlim.tendsto_at ⟨hT.le, le_rfl⟩) h0).symm
  have jvi : TendstoUniformlyOn (fun j x => f (k (l j)) (g8 x s)) W
      atTop (Icc (0 : ℝ) c9) :=
    fun U hU => jmv.tendsto_atTop.eventually (hlim U hU)
  refine ⟨hvs, k ∘ l, W, hk.comp jmv, hW, rP, hWu,
    jvi, hds 0, ?_⟩
  have hpoint : Continuous (fun x => g8 x s) := by unfold g8; fun_prop
  apply ouC
    (fun j x => f (k (l j)) (g8 x s)) (fun j x => d (k (l j)) (g8 x s))
    (fun j => (hd (k (l j))).comp hpoint)
    (fun j x => ((hf (k (l j))).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
      (c9W s x)) hT
    (fun x => v (g8 x s)) W hvs (hds 0)
  exact jvi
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
theorem k7z (a : aW) {rho : ℝ} (jD : 0 < rho)
    {q : aW → Prop} (hq : ∀ᵐ p ∂volume.restrict (Metric.closedBall a rho), q p) :
    ∀ᵐ p ∂volume.restrict (interior pJ), q (aWn a rho p) := by
  classical
  let F : aW → ℝ := fun p => if q p then 0 else 1
  have hzero : F =ᵐ[volume.restrict (Metric.closedBall a rho)] (fun _ => (0 : ℝ)) :=
    hq.mono (fun p hp => by simp only [F, if_pos hp])
  have hi : IntegrableOn F (Metric.closedBall a rho) volume :=
    (integrable_zero _ _ _).congr hzero.symm
  have hpos : ∀ p, 0 ≤ F p := by intro p; dsimp [F]; split_ifs <;> norm_num
  have hz : (∫ p in Metric.closedBall a rho, F p) = 0 := by
    simpa only [integral_zero] using integral_congr_ae hzero
  have hp := juB a jD hi
  have hb := ou0 a jD hi hpos
  rw [hz, mul_zero] at hb
  have hpi : (∫ p in interior pJ, F (aWn a rho p)) = 0 :=
    le_antisymm hb (integral_nonneg (fun p => hpos _))
  have ufG := (integral_eq_zero_iff_of_nonneg (fun p => hpos _) hp).mp hpi
  filter_upwards [ufG] with p hp0
  by_contra hnot
  simp only [F, if_neg hnot, Pi.zero_apply, one_ne_zero] at hp0
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
def cfN {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : aW) (rho : ℝ) (V : Fin 2 → aW → E) (p : aW) : E :=
  (fderiv ℝ (aWn a rho) p (EuclideanSpace.single (0 : Fin 2) 1)) 0 •
      V 0 (aWn a rho p) +
    (fderiv ℝ (aWn a rho) p (EuclideanSpace.single (0 : Fin 2) 1)) 1 •
      V 1 (aWn a rho p)
private theorem ufH {E : Type*} [Qq E] [Qv ℝ E]
    (L : aW →L[ℝ] E) (w : aW) :
    L w = w 0 • L (EuclideanSpace.single (0 : Fin 2) 1) +
      w 1 • L (EuclideanSpace.single (1 : Fin 2) 1) := by
  have hw : w = w 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      w 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
theorem ou1
    {m : ℕ} (a : aW) {rho : ℝ} (jD : 0 < rho)
    (u : aW → Qa ℝ (Fin m))
    (V : Fin 2 → aW → Qa ℝ (Fin m))
    (huK : MemLp u 2 (volume.restrict (Metric.closedBall a rho)))
    (hVK : ∀ i, MemLp (V i) 2 (volume.restrict (Metric.closedBall a rho)))
    (f : ℕ → aW → Qa ℝ (Fin m)) (hf : ∀ j, Qg ℝ ∞ (f j))
    (hval : Tendsto (fun j => ∫ p in Metric.closedBall a rho, ‖f j p - u p‖ ^ 2)
      atTop (𝓝 0))
    (hcol : ∀ i, Tendsto (fun j => ∫ p in Metric.closedBall a rho,
      ‖fderiv ℝ (f j) p (EuclideanSpace.single i 1) - V i p‖ ^ 2) atTop (𝓝 0)) :
    MemLp (fun p => u (aWn a rho p)) 2 mu ∧
      MemLp (cfN a rho V) 2 mu ∧
      Tendsto (fun j => ∫ p in S,
        ‖f j (aWn a rho p) - u (aWn a rho p)‖ ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ p in S,
        ‖fderiv ℝ (f j ∘ aWn a rho) p (EuclideanSpace.single (0 : Fin 2) 1) -
          cfN a rho V p‖ ^ 2) atTop (𝓝 0) := by
  let P := aWn a rho
  let v0 : aW := EuclideanSpace.single (0 : Fin 2) 1
  let A := fun (i : Fin 2) (p : aW) => (fderiv ℝ P p v0) i
  have hP : Qg ℝ ∞ P := fel a rho
  have hA (i : Fin 2) : Qf (A i) := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hP.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hbd (i : Fin 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ pJ, ‖A i p‖ ≤ C := by
    obtain ⟨C, hC⟩ := aR3.exists_bound_of_continuousOn
      (hA i).continuousOn
    exact ⟨max 0 C, le_max_left _ _, fun p hp => (hC p hp).trans (le_max_right _ _)⟩
  choose C hC hbound using hbd
  have hat (i : Fin 2) : MemLp (A i) ∞ mu := by
    apply memLp_top_of_bound (hA i).aestronglyMeasurable (C i)
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact hbound i p (interior_subset hp)
  have hVP (i : Fin 2) : MemLp (fun p => V i (P p)) 2 mu :=
    k7A a jD (hVK i)
  have hv : MemLp (cfN a rho V) 2 mu :=
    (MemLp.smul (hVP 0) (hat 0)).add (MemLp.smul (hVP 1) (hat 1))
  refine ⟨k7A a jD huK, hv, ?_⟩
  let D := fun j i p => fderiv ℝ (f j) p (EuclideanSpace.single i 1)
  have hD (j : ℕ) (i : Fin 2) : Qf (D j i) :=
    ((hf j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hfl (j : ℕ) : MemLp (f j) 2 (volume.restrict (Metric.closedBall a rho)) := by
    apply (memLp_two_iff_integrable_sq_norm (hf j).continuous.aestronglyMeasurable).mpr
    exact ((hf j).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a rho)
  have hDl (j : ℕ) (i : Fin 2) :
      MemLp (D j i) 2 (volume.restrict (Metric.closedBall a rho)) := by
    apply (memLp_two_iff_integrable_sq_norm (hD j i).aestronglyMeasurable).mpr
    exact ((hD j i).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a rho)
  let R := fun j i p => D j i (P p) - V i (P p)
  have hR (j : ℕ) (i : Fin 2) : MemLp (R j i) 2 mu :=
    (k7A a jD (hDl j i)).sub (hVP i)
  have dPm (i : Fin 2) : Tendsto (fun j => ∫ p in S, ‖R j i p‖ ^ 2) atTop (𝓝 0) := by
    apply ou2 a jD (fun j => D j i) (V i)
    · intro j
      exact (memLp_two_iff_integrable_sq_norm ((hDl j i).sub (hVK i)).aestronglyMeasurable).mp
        ((hDl j i).sub (hVK i))
    · exact hcol i
  have hAR (j : ℕ) (i : Fin 2) : MemLp (fun p => A i p • R j i p) 2 mu :=
    MemLp.smul (hR j i) (hat i)
  have ou3 (i : Fin 2) :
      Tendsto (fun j => ∫ p in S, ‖A i p • R j i p‖ ^ 2) atTop (𝓝 0) := by
    apply ufI (fun j => R j i) (fun j => hR j i)
      (A i) (hA i).aestronglyMeasurable (hC i) ?_ (dPm i)
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact hbound i p (interior_subset hp)
  have zL (j : ℕ) (p : aW) :
      fderiv ℝ (f j ∘ P) p v0 - cfN a rho V p =
        A 0 p • R j 0 p + A 1 p • R j 1 p := by
    rw [fderiv_comp p ((hf j).differentiable (by simp) (P p))
      (hP.differentiable (by simp) p), ContinuousLinearMap.comp_apply, ufH]
    dsimp only [A, R, D, cfN, P, v0]
    module
  refine ⟨?_, ?_⟩
  · apply ou2 a jD f u
    · intro j
      exact (memLp_two_iff_integrable_sq_norm ((hfl j).sub huK).aestronglyMeasurable).mp
        ((hfl j).sub huK)
    · exact hval
  · have hl := ufJ (fun j p => A 0 p • R j 0 p)
      (fun j p => A 1 p • R j 1 p) (fun j => hAR j 0) (fun j => hAR j 1)
      (ou3 0) (ou3 1)
    change Tendsto (fun j => ∫ p in S,
      ‖fderiv ℝ (f j ∘ P) p v0 - cfN a rho V p‖ ^ 2) atTop (𝓝 0)
    simp_rw [zL]
    exact hl
theorem k7B
    {m : ℕ} {O : Set aW} (hO : IsOpen O)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKO : Metric.closedBall a rho ⊆ O)
    (u : aW → Qa ℝ (Fin m))
    (V : Fin 2 → aW → Qa ℝ (Fin m))
    (hu : MemLp u 2 (volume.restrict O)) (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i b, aaK i (fun p => V i p b) (fun p => u p b) O) :
    MemLp (fun p => u (aWn a rho p)) 2 mu ∧
      MemLp (cfN a rho V) 2 mu ∧
      ∃ f : ℕ → aW → Qa ℝ (Fin m),
        (∀ j, Qg ℝ ∞ (f j)) ∧
        (∀ j x s, f j (g8 (x + c9) s) = f j (g8 x s)) ∧
        Tendsto (fun j => ∫ p in S, ‖f j p - u (aWn a rho p)‖ ^ 2)
          atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ p in S,
          ‖fderiv ℝ (f j) p (EuclideanSpace.single (0 : Fin 2) 1) -
            cfN a rho V p‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨f, hf, hval, hcol⟩ := ou4
    hO (isCompact_closedBall a rho) hKO u V hu hV hw
  obtain ⟨huP, hvP, k7C, k7D⟩ := ou1 a jD u V
    (hu.mono_measure (Measure.restrict_mono hKO le_rfl))
    (fun i => (hV i).mono_measure (Measure.restrict_mono hKO le_rfl)) f hf hval hcol
  refine ⟨huP, hvP, fun j => f j ∘ aWn a rho,
    fun j => (hf j).comp (fel a rho), ?_, k7C, k7D⟩
  intro j x s
  exact congrArg (f j) (k7E a rho x s)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Bundle
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.M64
private lemma e9g {I : Type*} [Fintype I] {k : ℕ}
    (f : (Fin (k + 1) → I) → ℝ) :
    (∑ a : Fin (k + 1) → I, f a) = ∑ i : I, ∑ a : Fin k → I, f (Fin.cons i a) := by
  classical
  simpa only [Fintype.sum_prod_type] using
    (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => I))
      (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
set_option maxHeartbeats 800000 in
theorem ovf
    (P : oY.ac5 F circumference) (time : ℝ) (q : P.charts.Point) :
    (P.flow.connection time).iQ q =
      (F.connection time).iQ q.1 := by
  classical
  let := P.charts.chartedSpace
  let g := F.metric time
  let G := P.flow.metric time
  let D := F.connection time
  let DG := P.flow.connection time
  let : RiemannianBundle (Qh (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (Qh (𝓡 1) : P.circle.Point → Type _) :=
    ⟨P.circle.abN.toRiemannianMetric⟩
  let : RiemannianBundle (Qh (𝓡 (n + 1)) : P.charts.Point → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let E := Qh (𝓡 n) q.1
  let H := Qh (𝓡 1) q.2
  let L : Qh (𝓡 (n + 1)) q ≃ₗ[ℝ] WithLp 2 (E × H) :=
    (P.charts.split q).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (E × H)).symm
  have hL (u v : Qh (𝓡 (n + 1)) q) :
      inner ℝ (L u) (L v) = inner ℝ u v := by
    change inner ℝ (WithLp.toLp 2 (P.charts.split q u))
      (WithLp.toLp 2 (P.charts.split q v)) = _
    rw [WithLp.prod_inner_apply]
    exact (P.ahN time q u v).symm
  let J := L.isometryOfInner hL
  let beta := g.orthonormalBasis q.1
  let eta := P.circle.abN.orthonormalBasis q.2
  let B := (beta.prod eta).map J.symm
  have hb (i : Fin (Module.finrank ℝ E)) :
      P.charts.split q (B (Sum.inl i)) = (beta i, 0) := by
    change P.charts.split q (J.symm ((beta.prod eta) (Sum.inl i))) = _
    rw [OrthonormalBasis.prod_apply]
    exact (P.charts.split q).apply_symm_apply _
  have hc (i : Fin (Module.finrank ℝ H)) :
      P.charts.split q (B (Sum.inr i)) = (0, eta i) := by
    change P.charts.split q (J.symm ((beta.prod eta) (Sum.inr i))) = _
    rw [OrthonormalBasis.prod_apply]
    exact (P.charts.split q).apply_symm_apply _
  obtain ⟨A, hA⟩ := DG.dPh.1.1 q
  have hnorm : DG.iQ q =
      Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l,
        (DG.jW q (B i) (B j) (B k) (B l)) ^ 2) := by
    have heq := glC A A (G.orthonormalBasis q) B
    simp_rw [← hA, aO.wX, e9g] at heq
    simp only [Fintype.sum_unique] at heq
    norm_num [Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] at heq
    simpa only [aO.iQ, pow_two,
      Fintype.sum_sum_type] using congrArg Real.sqrt heq
  have hz0 (u v w : Qh (𝓡 n) q.1) : D.jW q.1 0 u v w = 0 := by
    simpa using D.bnX q.1 0 0 u v w
  have hz1 (u v w : Qh (𝓡 n) q.1) : D.jW q.1 u 0 v w = 0 := by
    simpa using D.bxr q.1 0 u 0 v w
  have hz2 (u v w : Qh (𝓡 n) q.1) : D.jW q.1 u v 0 w = 0 := by
    simpa using D.bN8 q.1 0 u v 0 w
  have hz3 (u v w : Qh (𝓡 n) q.1) : D.jW q.1 u v w 0 = 0 := by
    simpa using D.bst q.1 0 u v w 0
  dsimp only [D] at hz0 hz1 hz2 hz3
  rw [hnorm]
  apply congrArg Real.sqrt
  simp only [Fintype.sum_sum_type]
  simp only [DG, oY.h3P (F.metric time) (F.connection time)
    P.circle P.charts (P.flow.metric time) (P.flow.connection time) (P.ahN time),
    hb, hc, hz0, hz1, hz2, hz3, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero]
  rfl
theorem ufW
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ) (q : Q.charts.Point) :
    (Q.flow.connection time).iQ q =
      (F.connection time).iQ q.1.1 := by
  rw [ovf Q, ovf P]
theorem ufX
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ) (q : Q.charts.Point)
    (u v : Qh (𝓡 ((n + 1) + 1)) q) :
    |(Q.flow.connection time).oH q u v| ≤
      (F.connection time).iQ q.1.1 := by
  rw [← ufW P Q time q]
  exact (Q.flow.connection time).dMz q u v
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ufV
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (hn : 1 ≤ n)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K) (q : Q.charts.Point)
    (hunit : ∀ v : Fin 4 → Qh (𝓡 n) q.1.1,
      (∀ i, (F.metric t).cV q.1.1 (v i) ≤ 1) →
        |(F.connection t).jW q.1.1 (v 0) (v 1) (v 2) (v 3)| ≤ K)
    (v : Qh (𝓡 ((n + 1) + 1)) q) :
    |(Q.flow.connection t).e4 q v v| ≤
      ((n : ℝ) - 1) * K * (Q.flow.metric t).inner q v v := by
  have hbase := udL
    P hn t hK q.1 hunit (Q.charts.split q v).1
  have d7 : (P.flow.metric t).inner q.1
      (Q.charts.split q v).1 (Q.charts.split q v).1 ≤
      (Q.flow.metric t).inner q v v := by
    rw [Q.ahN]
    exact le_add_of_nonneg_right
      ((Q.circle.abN.toRiemannianMetric.toCore q.2).re_inner_nonneg _)
  have hcoef : 0 ≤ ((n : ℝ) - 1) * K := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (sub_nonneg.mpr hn') hK
  rw [oY.ep1 (P.flow.metric t) (P.flow.connection t)
    Q.circle Q.charts (Q.flow.metric t) (Q.flow.connection t) (Q.ahN t)]
  exact hbase.trans (mul_le_mul_of_nonneg_left d7 hcoef)
omit [T2Space M] in
theorem ove
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {K0 K1 K2 : ℝ} (hK0 : 0 ≤ K0)
    (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Icc a b) (q : Q.charts.Point)
    (u v : Qh (𝓡 ((n + 1) + 1)) q) :
    |(Q.flow.connection t).oH q u v| ≤ K0 :=
  ouf (Q.flow.connection t) q hK0
    ((Q.k7I (P.k7I af6)).cPK t ht q) u v
end PoincareMT.M64
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
private theorem ui2 {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (1 : ℝ) 2)) (hnon : ∀ s, 0 ≤ q s)
    {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) :
    (∫ s in (1 : ℝ)..r, q s) ≤ (∫ s in Ioo (1 : ℝ) 2, q s) ∧
      (∫ s in r..(2 : ℝ), q s) ≤ ∫ s in Ioo (1 : ℝ) 2, q s := by
  have kL : IntegrableOn q (Ioc (1 : ℝ) 2) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set
      (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
    exact hq
  constructor
  · rw [intervalIntegral.integral_of_le hr.1.le]
    calc
      _ ≤ ∫ s in Ioc (1 : ℝ) 2, q s :=
        setIntegral_mono_set kL (ae_of_all _ hnon)
          (Ioc_subset_Ioc le_rfl hr.2.le).eventuallyLE
      _ = _ := integral_Ioc_eq_integral_Ioo
  · rw [intervalIntegral.integral_of_le hr.2.le]
    calc
      _ ≤ ∫ s in Ioc (1 : ℝ) 2, q s :=
        setIntegral_mono_set kL (ae_of_all _ hnon)
          (Ioc_subset_Ioc hr.1.le le_rfl).eventuallyLE
      _ = _ := integral_Ioc_eq_integral_Ioo
theorem ui3 {H : Plane → ℝ}
    (hHc : Qf H)
    (hHs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) :
    (∫ t in Ioo (0 : ℝ) 1, H (afM (r, t)) ^ 2) ≤ (r - 1) *
      (∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1,
        (fderiv ℝ (H ∘ afM) z (1, 0)) ^ 2) ∧
    (∫ t in Ioo (0 : ℝ) 1, (1 - H (afM (r, t))) ^ 2) ≤ (2 - r) *
      (∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1,
        (fderiv ℝ (H ∘ afM) z (1, 0)) ^ 2) := by
  let q : Cover → ℝ := fun z => (fderiv ℝ (H ∘ afM) z (1, 0)) ^ 2
  have hq := owf hHs hE
  have hprod : Integrable q
      ((volume.restrict (Ioo (1 : ℝ) 2)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hq
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      H (afM (r, t)) ^ 2 ≤ (r - 1) * (∫ s in Ioo (1 : ℝ) 2, q (s, t)) ∧
      (1 - H (afM (r, t))) ^ 2 ≤
        (2 - r) * (∫ s in Ioo (1 : ℝ) 2, q (s, t)) := by
    filter_upwards [ui4 hHc hHs hE hinner o9,
      hprod.prod_left_ae] with t ht hqt
    have hpartial := ui2 hqt (fun _ => sq_nonneg _) hr
    exact ⟨(ht r hr).1.trans (mul_le_mul_of_nonneg_left hpartial.1 (sub_pos.mpr hr.1).le),
      (ht r hr).2.trans (mul_le_mul_of_nonneg_left hpartial.2 (sub_pos.mpr hr.2).le)⟩
  have agL : Qf (fun t : ℝ => H (afM (r, t))) :=
    hHc.comp (bfx.continuous.comp (continuous_const.prodMk continuous_id))
  have hin : IntegrableOn (fun t : ℝ => H (afM (r, t)) ^ 2) (Ioo (0 : ℝ) 1) :=
    ((agL.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hout : IntegrableOn (fun t : ℝ => (1 - H (afM (r, t))) ^ 2)
      (Ioo (0 : ℝ) 1) :=
    (((continuous_const.sub agL).pow 2).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ajC : (∫ t in Ioo (0 : ℝ) 1, ∫ s in Ioo (1 : ℝ) 2, q (s, t)) =
      ∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, q z := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integral_prod_symm q hprod).symm
  constructor
  · have h := integral_mono_ae hin (hprod.integral_prod_right.const_mul (r - 1))
      (hpoint.mono (fun _ h => h.1))
    simpa only [integral_const_mul, ajC] using h
  · have h := integral_mono_ae hout (hprod.integral_prod_right.const_mul (2 - r))
      (hpoint.mono (fun _ h => h.2))
    simpa only [integral_const_mul, ajC] using h
end PoincareMT.agK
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
theorem bWv
    {S : Set aW} {i : Fin 2} {f g f' g' : aW → ℝ}
    (hf : f =ᵐ[volume.restrict S] f') (hg : g =ᵐ[volume.restrict S] g')
    (h : aaK i g f S) : aaK i g' f' S := by
  intro phi jw hc hs
  calc
    (∫ p in S, f' p * fderiv ℝ phi p (EuclideanSpace.single i 1)) =
        ∫ p in S, f p * fderiv ℝ phi p (EuclideanSpace.single i 1) :=
      integral_congr_ae (hf.symm.mono fun p hp =>
        congrArg (fun r : ℝ => r * fderiv ℝ phi p (EuclideanSpace.single i 1)) hp)
    _ = -(∫ p in S, g p * phi p) := h phi jw hc hs
    _ = -(∫ p in S, g' p * phi p) := by
      congr 1
      exact integral_congr_ae (hg.mono fun p hp => congrArg (fun r : ℝ => r * phi p) hp)
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
private theorem eMT
    (phi : aW → ℝ) (hp : MemLp phi 2 mu) (b : Fin m) (u : Lp E 2 mu) :
    bqv phi hp (caw.b5x mu b u) =
      ∫ p in S, phi p * u p b := by
  rw [dmu]
  apply integral_congr_ae
  filter_upwards [caw.fKj mu b u] with p hp
  simp only [hp, smul_eq_mul]
theorem une
    {u v : ℕ → Lp E 2 mu} {U V : Lp E 2 mu}
    (hu : aLL u U) (hv : aLL v V) (i : Fin 2) (b : Fin m)
    (hw : ∀ j, aaK i (fun p => v j p b) (fun p => u j p b) S) :
    aaK i (fun p => V p b) (fun p => U p b) S := by
  intro phi jw hc hs
  let azE : aW → ℝ := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hp : MemLp phi 2 mu :=
    (jw.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hdp : MemLp azE 2 mu :=
    (((jw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).mono_measure Measure.restrict_le_self
  let P := caw.b5x mu b
  have hup : aLL (fun j => P (u j)) (P U) := fun L => hu (L.comp P)
  have hvp : aLL (fun j => P (v j)) (P V) := fun L => hv (L.comp P)
  have hlim := h7e hvp hup
    (bqv (F := ℝ) azE hdp) (bqv phi hp) (fun j => by
      rw [eMT, eMT]
      simpa only [azE, mul_comm] using hw j phi jw hc hs)
  rw [eMT, eMT] at hlim
  simpa only [azE, mul_comm] using hlim
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ot8
    (g : RiemannianMetric n M) (r : ℝ) {v : ℝ × aW → M}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {O K : Set aW} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) (cZN : K ⊆ pJ)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v
      (Ioo (-epsilon) epsilon ×ˢ O))
    (hfix : ∀ s ∈ Ioo (-epsilon) epsilon, ∀ z ∉ K,
      v (s, z) = v (0, z))
    (hint : ∀ s ∈ Ioo (-epsilon) epsilon,
      IntegrableOn (aE9 g r (fun z => v (s, z)))
        pJ volume) :
    let D := fun q : ℝ × aW =>
      aE9 g r (fun z => v (q.1, z)) q.2 -
        aE9 g r (fun z => v (0, z)) q.2
    Integrable (fun z => fderiv ℝ D (0, z) (1, 0)) volume ∧
      HasDerivAt
        (fun s => ∫ z in pJ,
          aE9 g r (fun y => v (s, y)) z)
        (∫ z, fderiv ℝ D (0, z) (1, 0)) 0 := by
  let E := fun q : ℝ × aW => aE9 g r (fun z => v (q.1, z)) q.2
  let D := fun q : ℝ × aW => E q - E (0, q.2)
  let G := fun s z => fderiv ℝ D (s, z) (1, 0)
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have hopen : IsOpen (Ioo (-epsilon) epsilon ×ˢ (univ : Set aW)) :=
    isOpen_Ioo.prod isOpen_univ
  have asP (s : ℝ) (hs : s ∈ Ioo (-epsilon) epsilon)
      (z : aW) (hz : z ∉ K) : D (s, z) = 0 := by
    apply sub_eq_zero.mpr
    apply k6Z g r
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact hfix s hs y hy
  have hD : ContDiffOn ℝ ∞ D (Ioo (-epsilon) epsilon ×ˢ univ) := by
    intro q hq
    by_cases hqO : q.2 ∈ O
    · have hEq : ContDiffAt ℝ ∞ E q := k60 g r
        (hv.contMDiffAt ((isOpen_Ioo.prod hO).mem_nhds ⟨hq.1, hqO⟩))
      have bqq : ContDiffAt ℝ ∞ E (0, q.2) := k60 g r
        (hv.contMDiffAt ((isOpen_Ioo.prod hO).mem_nhds ⟨hzero, hqO⟩))
      exact (hEq.sub (bqq.comp q
        (contDiffAt_const.prodMk contDiffAt_snd))).contDiffWithinAt
    · have hqK : q.2 ∉ K := fun h => hqO (hKO h)
      have hconst : ContDiffAt ℝ ∞ D q :=
        (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_Ioo.prod hK.isClosed.isOpen_compl).mem_nhds
            ⟨hq.1, hqK⟩] with p hp
          exact asP p.1 hp.1 p.2 hp.2)
      exact hconst.contDiffWithinAt
  have hDs (s : ℝ) (hs : s ∈ Ioo (-epsilon) epsilon) :
      Continuous (fun z => D (s, z)) :=
    hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨hs, mem_univ z⟩)
  have hG : ContinuousOn (Function.uncurry G)
      (Ioo (-epsilon) epsilon ×ˢ univ) :=
    ((hD.fderiv_of_isOpen hopen (m := ∞) (by simp)).clm_apply
      contDiffOn_const).continuousOn
  have hder (s : ℝ) (hs : s ∈ Ioo (-epsilon) epsilon) (z : aW) :
      HasDerivAt (fun t => D (t, z)) (G s z) s := by
    have hDp : ContDiffAt ℝ ∞ D (s, z) :=
      hD.contDiffAt (hopen.mem_nhds ⟨hs, mem_univ z⟩)
    exact (hDp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))
  obtain ⟨bOM, hderiv⟩ := q6.kMi
    (μ := volume) (F := fun s z => D (s, z)) (F' := G) hK hepsilon
    hDs hG hder asP
  refine ⟨bOM, ?_⟩
  have kL (s : ℝ) (hs : s ∈ Ioo (-epsilon) epsilon) :
      (∫ z, D (s, z)) =
        (∫ z in pJ, E (s, z)) -
          ∫ z in pJ, E (0, z) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_sub (hint s hs) (hint 0 hzero)
    · intro z hz
      exact asP s hs z (fun h => hz (cZN h))
  apply (hderiv.add_const (∫ z in pJ, E (0, z))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hzero] with s hs
  rw [kL s hs]
  change (∫ z in pJ, E (s, z)) =
    (∫ z in pJ, E (s, z)) -
      (∫ z in pJ, E (0, z)) + ∫ z in pJ, E (0, z)
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT
private theorem gtZ (c : ℝ) :
    volume {p : aW | p 1 = c} = 0 := by
  let e : aW → (Fin 2 → ℝ) := @WithLp.ofLp 2 (Fin 2 → ℝ)
  let q : (Fin 2 → ℝ) → ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hq : MeasurePreserving q volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hcomp : MeasurePreserving (q ∘ e) volume volume := hq.comp he
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ {c}
  have hS : NullMeasurableSet S volume := by measurability
  have hzero : volume S = 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    simp
  have hpre := hcomp.measure_preimage hS
  have heq : (q ∘ e) ⁻¹' S = {p : aW | p 1 = c} := by
    ext p
    simp [q, e, S, MeasurableEquiv.finTwoArrow_apply]
  rw [← heq, hpre, hzero]
private def gt1 : Set aW :=
  pJ ∩ {p | p 1 ≤ (1 / 2 : ℝ)}
private def gt2 : Set aW :=
  pJ ∩ {p | (1 / 2 : ℝ) ≤ p 1}
private theorem udw :
    bFr 2 0 '' gt1 = pJ := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change 0 ≤ q 0 ∧ q 0 ≤ c9 ∧ 0 ≤ 2 * q 1 + 0 ∧ 2 * q 1 + 0 ≤ 1
    have kF : q 1 ≤ (1 / 2 : ℝ) := hq.2
    exact ⟨hq.1.1, hq.1.2.1, by linarith [hq.1.2.2.1], by linarith⟩
  · intro hp
    refine ⟨g8 (p 0) (p 1 / 2), ?_, ?_⟩
    · change (0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 / 2 ∧ p 1 / 2 ≤ 1) ∧
        p 1 / 2 ≤ 1 / 2
      exact ⟨⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩,
        by linarith [hp.2.2.2]⟩
    · ext i
      fin_cases i <;> simp [bFr, g8]
      ring
private theorem udx :
    bFr 2 (-1) '' gt2 = pJ := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change 0 ≤ q 0 ∧ q 0 ≤ c9 ∧ 0 ≤ 2 * q 1 + -1 ∧ 2 * q 1 + -1 ≤ 1
    have kF : (1 / 2 : ℝ) ≤ q 1 := hq.2
    exact ⟨hq.1.1, hq.1.2.1, by linarith, by linarith [hq.1.2.2.2]⟩
  · intro hp
    refine ⟨g8 (p 0) ((p 1 + 1) / 2), ?_, ?_⟩
    · change (0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ (p 1 + 1) / 2 ∧
        (p 1 + 1) / 2 ≤ 1) ∧ 1 / 2 ≤ (p 1 + 1) / 2
      exact ⟨⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩,
        by linarith [hp.2.2.1]⟩
    · ext i
      fin_cases i <;> simp [bFr, g8]
      ring
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [T2Space M] in
theorem udy {g : RiemannianMetric n M} {c0 c1 c2 : ℝ → M}
    (A : agw g c0 c1) (B : agw g c1 c2)
    (C : agw g c0 c2) (hmap : C.map = c9U A.map B.map) :
    C.area = A.area + B.area := by
  have hleft : Qu gt1 := cZR.inter
    (measurableSet_le (by fun_prop) measurable_const)
  have hright : Qu gt2 := cZR.inter
    (measurableSet_le measurable_const (by fun_prop))
  have w8 : ∀ᵐ p ∂(volume : Measure aW), p 1 ≠ (1 / 2 : ℝ) :=
    compl_mem_ae_iff.mpr (gtZ _)
  have k6V : ∀ᵐ p ∂volume.restrict gt1,
      abV g C.map p =
        abV g (A.map ∘ bFr 2 0) p := by
    filter_upwards [w8.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hleft] with p hp hpd
    have hlt : p 1 < (1 / 2 : ℝ) := lt_of_le_of_ne hpd.2 hp
    apply cOx g
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
      continuous_const).mem_nhds hlt] with q hq
    rw [hmap]
    simp only [c9U, if_pos hq.le, Function.comp_def]
    congr 1
    ext i
    fin_cases i <;> simp [czR, bFr, g8]
  have k6W : ∀ᵐ p ∂volume.restrict gt2,
      abV g C.map p =
        abV g (B.map ∘ bFr 2 (-1)) p := by
    filter_upwards [w8.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hright] with p hp hpd
    have hlt : (1 / 2 : ℝ) < p 1 := lt_of_le_of_ne hpd.2 (Ne.symm hp)
    apply cOx g
    filter_upwards [(isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mem_nhds hlt] with q hq
    rw [hmap]
    simp only [c9U, if_neg (not_le_of_gt hq), Function.comp_def]
    congr 1
  have k6X : (∫ p in gt1, abV g C.map p) = A.area := by
    rw [integral_congr_ae k6V,
      ot6 g A.map (by norm_num) 0 hleft, udw]
    rfl
  have udz : (∫ p in gt2, abV g C.map p) = B.area := by
    rw [integral_congr_ae k6W,
      ot6 g B.map (by norm_num) (-1) hright, udx]
    rfl
  have hunion : gt1 ∪ gt2 = pJ := by
    ext p
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      rcases le_total (p 1) (1 / 2 : ℝ) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hdis : AEDisjoint volume gt1 gt2 := by
    apply measure_mono_null ?_ (gtZ (1 / 2))
    intro p hp
    exact le_antisymm hp.1.2 hp.2.2
  change (∫ p in pJ, abV g C.map p) = _
  rw [← hunion, setIntegral_union₀ hdis hright.nullMeasurableSet
    (C.a2y.mono_set inter_subset_left)
    (C.a2y.mono_set inter_subset_left), k6X, udz]
theorem dPJ
    {g : RiemannianMetric n M} {c0 c1 c2 : ℝ → M}
    (A : agw g c0 c1) (B : agw g c1 c2) :
    ∃ C : agw g c0 c2,
      C.map = c9U A.map B.map ∧ C.area = A.area + B.area := by
  obtain ⟨C, hmap⟩ := k6R A B
  exact ⟨C, hmap, udy A B C hmap⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Bundle MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
noncomputable def dAf (s t u : ℝ) : ℝ :=
  s + (t - s) * max 0 (min 1 u)
theorem k6T {s t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    dAf s t u = s + (t - s) * u := by
  simp only [dAf, min_eq_right hu.2, max_eq_right hu.1]
theorem jut {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (u : ℝ) :
    dAf s t u ∈ Icc a b := by
  let v := max 0 (min 1 u)
  have hv0 : 0 ≤ v := le_max_left _ _
  have hv1 : v ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hv : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  have heq : dAf s t u = (1 - v) * s + v * t := by
    dsimp [dAf, v]
    ring
  rw [heq]
  constructor
  · calc
      a = (1 - v) * a + v * a := by ring
      _ ≤ (1 - v) * s + v * t := add_le_add
        (mul_le_mul_of_nonneg_left hs.1 hv) (mul_le_mul_of_nonneg_left ht.1 hv0)
  · calc
      _ ≤ (1 - v) * b + v * b := add_le_add
        (mul_le_mul_of_nonneg_left hs.2 hv) (mul_le_mul_of_nonneg_left ht.2 hv0)
      _ = b := by ring
noncomputable def cHB {M : Type u} (c : ℝ → ℝ → M) (s t : ℝ)
    (p : aW) : M := c (p 0) (dAf s t (p 1))
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {c : ℝ → ℝ → M}
theorem udk
    (hc : akG F c (Icc a b)) (g : RiemannianMetric n M)
    {S H : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H)
    (aev : ∀ x ∈ Icc 0 c9, ∀ u ∈ Icc a b,
      g.cV (c x u) (jV (fun y => c y u) x) ≤ S)
    (acn : ∀ x ∈ Icc 0 c9, ∀ u ∈ Icc a b,
      g.cV (c x u) (adK F c u x) ≤ H)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∀ p q : pJ,
      g.edist (cHB c s t p) (cHB c s t q) ≤
        ENNReal.ofReal (S + H * |t - s|) * ENNReal.ofReal ‖(p : aW) - q‖ := by
  let : RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p q
  let up := dAf s t ((p : aW) 1)
  let uq := dAf s t ((q : aW) 1)
  have hup : up ∈ Icc a b := jut hs ht _
  have huq : uq ∈ Icc a b := jut hs ht _
  have hp : (p : aW) 0 ∈ Icc 0 c9 := ⟨p.property.1, p.property.2.1⟩
  have hq : (q : aW) 0 ∈ Icc 0 c9 := ⟨q.property.1, q.property.2.1⟩
  have jU (i : Fin 2) : |(p : aW) i - (q : aW) i| ≤
      ‖(p : aW) - q‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((p : aW) - (q : aW)) i
  have htime : |up - uq| ≤ |t - s| * ‖(p : aW) - q‖ := by
    dsimp only [up, uq]
    rw [k6T ⟨p.property.2.2.1, p.property.2.2.2⟩,
      k6T ⟨q.property.2.2.1, q.property.2.2.2⟩,
      show s + (t - s) * (p : aW) 1 - (s + (t - s) * (q : aW) 1) =
        (t - s) * ((p : aW) 1 - (q : aW) 1) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (jU 1) (abs_nonneg _)
  have ag1 := k6S hc g hup hS
    (fun x hx => aev x hx up hup) hp hq
  have kXx := otV hc g hH (acn _ hq) hup huq
  calc
    _ ≤ g.edist (c ((p : aW) 0) up) (c ((q : aW) 0) up) +
        g.edist (c ((q : aW) 0) up) (c ((q : aW) 0) uq) :=
      Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal S * ENNReal.ofReal |(p : aW) 0 - (q : aW) 0| +
        ENNReal.ofReal H * ENNReal.ofReal |up - uq| := add_le_add ag1 kXx
    _ ≤ ENNReal.ofReal S * ENNReal.ofReal ‖(p : aW) - q‖ +
        ENNReal.ofReal H * ENNReal.ofReal (|t - s| * ‖(p : aW) - q‖) := by
      gcongr
      exact jU 0
    _ = _ := by
      rw [ENNReal.ofReal_add hS (mul_nonneg hH (abs_nonneg _)),
        ENNReal.ofReal_mul hH, ENNReal.ofReal_mul (abs_nonneg _)]
      ring
theorem k6Q
    (hc : akG F c (Icc a b)) (g : RiemannianMetric n M)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∃ A : agw g (fun x => c x s) (fun x => c x t),
      A.map = cHB c s t := by
  obtain ⟨S, H, hS, hH, aev, acn⟩ := otY hc g
  have htime : Qf (fun p : aW => dAf s t (p 1)) := by
    unfold dAf
    fun_prop
  have afe : Qi (cHB c s t) pJ := by
    apply hc.continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).prodMk htime).continuousOn
    intro p _
    exact ⟨mem_univ _, jut hs ht _⟩
  have aDY : ∀ x u : ℝ,
      cHB c s t (g8 (x + c9) u) =
        cHB c s t (g8 x u) := by
    intro x u
    exact hc.periodic _ (jut hs ht u) x
  have jG (x : ℝ) : cHB c s t (g8 x 0) = c x s := by
    simp [cHB, g8, dAf]
  have j4 (x : ℝ) : cHB c s t (g8 x 1) = c x t := by
    simp [cHB, g8, dAf]
  have hfinite : volume ay3 ≠ (⊤ : ENNReal) := by
    rw [← measure_congr cfM]
    exact dmp
  obtain ⟨A, hmap, _⟩ := eMJ g _ afe aDY jG j4
    (add_nonneg hS (mul_nonneg hH (abs_nonneg _)))
    (udk hc g hS hH aev acn hs ht) hfinite
    (show cfH g (cHB c s t) <
      cfH g (cHB c s t) + 1 by linarith)
  exact ⟨A, hmap⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uHS
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {A B p : ℝ}
    (hinj : InjOn gamma (Icc A B))
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0) (hp : p ∈ Ioo A B)
    {C : Set d6} (hC : Qn C) (hpC : gamma p ∉ C) :
    ∃ (e : aVx d6) (W : Set d6),
      e.map (1 / 2) = gamma p ∧ InjOn e.map (Icc (0 : ℝ) 1) ∧
      e.map '' Icc (0 : ℝ) 1 ⊆ gamma '' Icc A B ∧
      IsOpen W ∧ gamma p ∈ W ∧
      W ∩ (gamma '' Icc A B ∪ C) ⊆ e.map '' Icc (0 : ℝ) 1 := by
  let radius := min (p - A) (B - p) / 2
  have hr : 0 < radius := half_pos (lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2))
  have hrA : radius < p - A :=
    (half_lt_self (lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2))).trans_le (min_le_left _ _)
  have hrB : radius < B - p :=
    (half_lt_self (lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2))).trans_le (min_le_right _ _)
  let a := p - radius
  let b := p + radius
  have ha : A < a := by dsimp only [a]; linarith
  have hb : b < B := by dsimp only [b]; linarith
  have hap : a < p := sub_lt_self p hr
  have hpb : p < b := lt_add_of_pos_right p hr
  have hab : a < b := hap.trans hpb
  let parameter : ℝ → ℝ := fun t => a + t * (b - a)
  have apA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : parameter t ∈ Icc a b := by
    dsimp only [parameter]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_pos.mpr hab).le)
    · nlinarith [ht.2]
  have eNS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : parameter t ∈ Ioo A B :=
    ⟨ha.trans_le (apA t ht).1, (apA t ht).2.trans_lt hb⟩
  have lea (t : ℝ) : Qj parameter (b - a) t := by
    convert! ((hasDerivAt_id t).mul_const (b - a)).const_add a using 1
    simp
  have hderiv (t : ℝ) : Qj (gamma ∘ parameter)
      ((b - a) • deriv gamma (parameter t)) t :=
    ((hg.differentiable (by simp)) (parameter t)).hasDerivAt.scomp t (lea t)
  let e : aVx d6 := {
    map := gamma ∘ parameter
    smooth := (hg.comp (by dsimp [parameter]; fun_prop)).contMDiff.contMDiffOn
    regular := by
      intro t ht
      rw [mfderiv_eq_fderiv, (hderiv t).hasFDerivAt.fderiv]
      have hne : (b - a) • deriv gamma (parameter t) ≠ 0 :=
        smul_ne_zero (sub_pos.mpr hab).ne' (l7 _ (eNS t (Ioo_subset_Icc_self ht)))
      exact smul_left_injective ℝ hne }
  have heq (s : ℝ) : e.map s = gamma (parameter s) := rfl
  have kF : parameter (1 / 2) = p := by dsimp [parameter, a, b]; ring
  have himage : e.map '' Icc (0 : ℝ) 1 = gamma '' Icc a b := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨parameter t, apA t ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le,
          (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)⟩, ?_⟩
      rw [heq]
      congr 1
      dsimp [parameter]
      rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne', add_sub_cancel]
  let tail := gamma '' (Icc A a ∪ Icc b B) ∪ C
  have htail : IsClosed tail :=
    (((isCompact_Icc.union isCompact_Icc).image hg.continuous).union hC).isClosed
  have aSL : gamma p ∉ tail := by
    rintro (⟨t, ht, htp⟩ | hp')
    · have htI : t ∈ Icc A B := by
        rcases ht with ht | ht
        · exact ⟨ht.1, ht.2.trans (hab.le.trans hb.le)⟩
        · exact ⟨(ha.le.trans hab.le).trans ht.1, ht.2⟩
      have uHT := hinj htI (Ioo_subset_Icc_self hp) htp
      subst t
      rcases ht with ht | ht <;> linarith [ht.1, ht.2]
    · exact hpC hp'
  refine ⟨e, tailᶜ, by rw [heq, kF], ?_, ?_, htail.isOpen_compl, aSL, ?_⟩
  · intro s hs t ht hst
    have h := hinj (Ioo_subset_Icc_self (eNS s hs))
      (Ioo_subset_Icc_self (eNS t ht)) hst
    dsimp [parameter] at h
    exact mul_right_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel h)
  · rw [himage]
    exact image_mono (Icc_subset_Icc ha.le hb.le)
  · rintro z ⟨bi6, (⟨t, ht, rfl⟩ | hzC)⟩
    · rw [himage]
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · by_contra hn
        exact bi6 (Or.inl ⟨t, Or.inl ⟨ht.1, (lt_of_not_ge hn).le⟩, rfl⟩)
      · by_contra hn
        exact bi6 (Or.inl ⟨t, Or.inr ⟨(lt_of_not_ge hn).le, ht.2⟩, rfl⟩)
    · exact False.elim (bi6 (Or.inr hzC))
theorem h9T
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {A B p : ℝ}
    (hinj : InjOn gamma (Icc A B))
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0) (hp : p ∈ Ioo A B)
    {C : Set d6} (hC : Qn C) (hpC : gamma p ∉ C)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc A B ∪ C)
    (hfV : frontier V = gamma '' Icc A B ∪ C)
    {K : Set d6} (hK : IsClosed K)
    (bSL : closure (interior K) = K) (hKsub : K ⊆ closure U)
    (hpK : gamma p ∈ K) {N : Set d6} (hN : N ∈ 𝓝 (gamma p))
    (aHS : N ∩ frontier K ⊆ gamma '' Icc A B ∪ C) :
    ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧ W ∩ closure U ⊆ K := by
  obtain ⟨e, O, he, gvL, uHU, hO, hpO, erM⟩ :=
    uHS hg hinj l7 hp hC hpC
  have erN := caC hU hV hdisj (hfU.trans hfV.symm)
  have d7a := caC hV hU hdisj.symm (hfV.trans hfU.symm)
  have aG1 : interior (e.map '' Icc (0 : ℝ) 1) = ∅ := by
    apply subset_empty_iff.mp
    rw [← interior_frontier (isClosed_closure : IsClosed (closure U))]
    apply interior_mono
    rw [erN.2, hfU]
    exact uHU.trans subset_union_left
  have hdisjoint : Disjoint (interior K) (interior (closure V)) := by
    rw [d7a.1]
    apply hdisj.mono_left
    rw [← erN.1]
    exact interior_mono hKsub
  have hpV : gamma p ∈ closure V := by
    apply frontier_subset_closure
    rw [hfV]
    exact Or.inl ⟨p, Ioo_subset_Icc_self hp, rfl⟩
  have bV1 : N ∩ O ∈ 𝓝 (e.map (1 / 2)) := by
    rw [he]
    exact inter_mem hN (hO.mem_nhds hpO)
  have h9U : gamma p ∈ interior (K ∪ closure V) := by
    rw [← he]
    apply e.gvM (0 : d6)
      gvL (by intro z _; simp) aG1 hK isClosed_closure bSL
      (by rw [d7a.1]) hdisjoint (by norm_num)
      (he ▸ hpK) (he ▸ hpV) bV1
    · intro z hz
      exact erM ⟨hz.1.2, aHS ⟨hz.1.1, hz.2⟩⟩
    · intro z hz
      apply erM
      refine ⟨hz.1.2, ?_⟩
      simpa only [d7a.2, hfV] using hz.2
  refine ⟨interior (K ∪ closure V), isOpen_interior, h9U, ?_⟩
  intro z hz
  apply hK.closure_subset
  apply mem_closure_iff.mpr
  intro O hO hzO
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff.mp hz.2
    (O ∩ interior (K ∪ closure V)) (hO.inter isOpen_interior) ⟨hzO, hz.1⟩
  refine ⟨y, hy.1, ?_⟩
  rcases interior_subset hy.2 with hyK | hyV
  · exact hyK
  · exact False.elim (disjoint_left.mp (hdisj.closure_right hU) hyU hyV)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ENNReal Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uMR
    (G : RiemannianMetric 2 d6)
    {alpha : ℝ → d6} (ha : Qg ℝ ∞ alpha) {a b p : ℝ}
    (hinj : InjOn alpha (Icc a b)) (hp : p ∈ Ioo a b) (l7 : deriv alpha p ≠ 0)
    (ow : G.og alpha (Ioo a b))
    {W U V : Set d6} (hW : Qn W) (hpW : alpha p ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc a b ∪ W) (hfV : frontier V = frontier U)
    (hK : Qn (closure U)) {gamma : ℝ → d6} {L u : ℝ}
    (hc : Qi gamma (Icc 0 L))
    (abP : MapsTo gamma (Icc 0 L) (closure U))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ c ∈ Icc 0 L, ∀ d ∈ Icc 0 L, c ≤ d →
      ∀ tau : ℝ → d6, Qi tau (Icc 0 1) →
        tau 0 = gamma c → tau 1 = gamma d → MapsTo tau (Icc 0 1) (closure U) →
        ENNReal.ofReal (d - c) ≤ a7Q G tau 0 1)
    (hu : u ∈ Ioo 0 L) (hpoint : gamma u = alpha p) :
    ∃ c : ℝ, c ≠ 0 ∧ gamma =ᶠ[𝓝 u] (fun t => alpha (c * t + (p - c * u))) ∧
      ∀ᶠ t in 𝓝 u, gamma t ∈ alpha '' Ioo a b := by
  have cW : frontier (closure U) ⊆ alpha '' Icc a b ∪ W :=
    frontier_closure_subset.trans hfU.subset
  have kH : MapsTo alpha (Icc a b) (closure U) := by
    intro s hs
    apply frontier_subset_closure
    rw [hfU]
    exact Or.inl ⟨s, hs, rfl⟩
  obtain ⟨epsilon, hepsilon, ahM, feT, uMS⟩ :=
    uMT G hK.isClosed hW
      ha.continuous.continuousOn hinj ow hp cW kH hpW abP hlip hmin hu hpoint
  let T := u + epsilon / 2
  have huT : u < T := by dsimp only [T]; linarith
  have hTL : T ≤ L := by
    have hh := (ahM (show u + epsilon ∈ Icc (u - epsilon) (u + epsilon) from
      ⟨by linarith, le_rfl⟩)).2
    dsimp only [T]
    linarith
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 L := fun t ht => ⟨ht.1, ht.2.trans hTL⟩
  have uMU : G.og gamma (Ioo u T) := by
    intro t ht
    apply feT t
    dsimp only [T] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨v, hv, _, c, hcne, hcv⟩ :=
    oHt G ha hinj hp l7
      hW hpW hU hV hdisj hfU hfV hK (hc.mono hsub) (fun t ht => abP (hsub ht))
      (fun s hs t ht => hlip s (hsub hs) t (hsub ht))
      (fun s hs t ht => hmin s (hsub hs) t (hsub ht)) ⟨hu.1, huT⟩ hpoint uMU
  have huJ : u ∈ Ioo (u - epsilon) (u + epsilon) := ⟨by linarith, by linarith⟩
  have ldF : Qj gamma (deriv gamma u) u :=
    (contMDiffAt_iff_contDiffAt.mp
      (uMS.contMDiffAt (isOpen_Ioo.mem_nhds huJ))).differentiableAt
        (by simp) |>.hasDerivAt
  have aev : deriv gamma u = c • deriv alpha p :=
    ((ldF.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)).symm.trans
      (hv.derivWithin (uniqueDiffWithinAt_Ioi u))).trans hcv
  let eta := fun t : ℝ => alpha (c * t + (p - c * u))
  have apA : c * u + (p - c * u) = p := by ring
  have uMV : eta u = alpha p := by dsimp only [eta]; rw [apA]
  have eNK : Qj alpha (deriv alpha p) (c * u + (p - c * u)) := by
    rw [apA]
    exact (ha.differentiable (by simp) p).hasDerivAt
  have bHO : Qj eta (c • deriv alpha p) u := by
    simpa only [eta, Function.comp_def, id_eq, mul_one] using!
      eNK.scomp u (((hasDerivAt_id u).const_mul c).add_const (p - c * u))
  have hgg : G.og gamma {u} := by
    intro t ht
    have heq : t = u := ht
    subst t
    exact feT u huJ
  have heg : G.og eta {u} := by
    intro t ht
    have heq : t = u := ht
    subst t
    apply ow.bip c (p - c * u)
    simpa only [mem_preimage, apA] using hp
  have hagree : gamma =ᶠ[𝓝 u] eta :=
    hgg.dNj heg (mem_singleton u) (gamma u) (by simp)
      (hpoint.trans uMV.symm) (by
        simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
          aev.trans bHO.deriv.symm)
  have ldH : Tendsto (fun t : ℝ => c * t + (p - c * u)) (𝓝 u) (𝓝 p) := by
    have hcont : ContinuousAt (fun t : ℝ => c * t + (p - c * u)) u := by fun_prop
    simpa only [apA] using hcont.tendsto
  refine ⟨c, hcne, hagree, ?_⟩
  filter_upwards [hagree, ldH.eventually (isOpen_Ioo.mem_nhds hp)] with t ht htp
  exact ⟨c * t + (p - c * u), htp, ht.symm⟩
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
theorem uFf
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {X : Set ℝ} (hX : IsOpen X) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f X)
    {a b ua wa ub wb rho : ℝ} (P : aF9 f a b ua wa ub wb)
    (jD : 0 < rho) (right : Bool) {U : Set d6}
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      L (if right then (b, f b) else (a, f a)) +
        r • L (if right then (ub, wb) else (ua, wa)) ∈ U) :
    ∃ z ∈ Ioo (0 : ℝ) rho,
      P.aIh L hX hf (if right then 1 else 0, z) ∈ U := by
  cases right
  · obtain ⟨epsilon, hepsilon, j8⟩ :=
      P.left.eNE (lt_min jD P.radius_pos)
    have cQ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) epsilon :=
      Ioo_mem_nhdsGT hepsilon
    obtain ⟨r, hr, hrU⟩ := (cQ.and acX).exists
    have caE := j8 r hr
    have hz : P.left.parameter r ∈ Ioo (-P.radius) P.radius :=
      ⟨by linarith [caE.2.1, P.radius_pos], caE.2.2.trans_le (min_le_right _ _)⟩
    refine ⟨P.left.parameter r,
      ⟨caE.2.1, caE.2.2.trans_le (min_le_left _ _)⟩, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    rw [P.fLm L hX hf hz, P.left.parameter.left_inv caE.1]
    exact hrU
  · obtain ⟨epsilon, hepsilon, j8⟩ :=
      P.right.eNE (lt_min jD P.radius_pos)
    have cQ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) epsilon :=
      Ioo_mem_nhdsGT hepsilon
    obtain ⟨r, hr, hrU⟩ := (cQ.and acX).exists
    have caE := j8 r hr
    have hz : P.right.parameter r ∈ Ioo (-P.radius) P.radius :=
      ⟨by linarith [caE.2.1, P.radius_pos], caE.2.2.trans_le (min_le_right _ _)⟩
    refine ⟨P.right.parameter r,
      ⟨caE.2.1, caE.2.2.trans_le (min_le_left _ _)⟩, ?_⟩
    simp only [if_true]
    rw [P.gvu L hX hf hz, P.right.parameter.left_inv caE.1]
    exact hrU
theorem oED
    {U : Set d6} (hU : IsOpen U)
    (S : OpenPartialHomeomorph (ℝ × ℝ) d6) {rho : ℝ} (jD : 0 < rho)
    (aa9 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < rho →
      (t, z) ∈ S.source ∧ (S (t, z) ∈ frontier U ↔ z = 0))
    (hpoint : ∃ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ Ioo (0 : ℝ) rho, S (t, z) ∈ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) (rho / 2),
      (t, z) ∈ S.source ∧ S (t, z) ∈ closure U ∧ (0 < z → S (t, z) ∈ U) := by
  let Q := Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) rho
  have hQ : Q ⊆ S.source := fun q hq =>
    (aa9 q.1 hq.1 q.2 (by simpa only [abs_of_pos hq.2.1] using hq.2.2)).1
  have hconn : IsPreconnected (S '' Q) :=
    (isPreconnected_Icc.prod isPreconnected_Ioo).image S (S.continuousOn.mono hQ)
  obtain ⟨t, ht, z, hz, hp⟩ := hpoint
  have hsub : S '' Q ⊆ U := hconn.subset_of_closure_inter_subset hU
    ⟨S (t, z), ⟨(t, z), ⟨ht, hz⟩, rfl⟩, hp⟩ (by
      rintro p ⟨hp, q, hq, rfl⟩
      by_contra hn
      have hpf : S q ∈ frontier U := ⟨hp, by simpa only [hU.interior_eq] using hn⟩
      exact hq.2.1.ne' ((aa9 q.1 hq.1 q.2
        (by simpa only [abs_of_pos hq.2.1] using hq.2.2)).2.mp hpf))
  intro t ht z hz
  have hzr : z < rho := hz.2.trans_lt (half_lt_self jD)
  have fe4 : |z| < rho := by simpa only [abs_of_nonneg hz.1] using hzr
  have hpos : 0 < z → S (t, z) ∈ U := fun hp => hsub ⟨(t, z), ⟨ht, hp, hzr⟩, rfl⟩
  refine ⟨(aa9 t ht z fe4).1, ?_, hpos⟩
  rcases hz.1.eq_or_lt with hz0 | hp
  · exact frontier_subset_closure ((aa9 t ht z fe4).2.mpr hz0.symm)
  · exact subset_closure (hpos hp)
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
theorem uFe
    (G : RiemannianMetric 2 d6)
    {alpha : ℝ → d6} (ha : Qg ℝ ∞ alpha) {a b : ℝ}
    (hinj : InjOn alpha (Icc a b)) (l7 : ∀ p ∈ Ioo a b, deriv alpha p ≠ 0)
    {W U V : Set d6} (hW : Qn W)
    (aDB : ∀ p ∈ Ioo a b, alpha p ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc a b ∪ W) (hfV : frontier V = frontier U)
    (hK : Qn (closure U)) {gamma : ℝ → d6} {L : ℝ}
    (hc : Qi gamma (Icc 0 L))
    (abP : MapsTo gamma (Icc 0 L) (closure U))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ c ∈ Icc 0 L, ∀ d ∈ Icc 0 L, c ≤ d →
      ∀ tau : ℝ → d6, Qi tau (Icc 0 1) →
        tau 0 = gamma c → tau 1 = gamma d → MapsTo tau (Icc 0 1) (closure U) →
        ENNReal.ofReal (d - c) ≤ a7Q G tau 0 1)
    (kH : ∀ t ∈ Ioo 0 L, gamma t ∉ W)
    (aCa : ∀ t ∈ Ioo 0 L, gamma t ≠ alpha a ∧ gamma t ≠ alpha b)
    (j6 : gamma L ∉ alpha '' Icc a b)
    (kS : ∃ t ∈ Ioo 0 L, gamma t ∈ alpha '' Icc a b) :
    ∃ u p : ℝ, ∃ v : d6, ∃ c : ℝ,
      u ∈ Ioo 0 L ∧ p ∈ Ioo a b ∧ gamma u = alpha p ∧
      MapsTo gamma (Ioo u L) (interior (closure U)) ∧
      G.og gamma (Ioo u L) ∧
      (∀ t ∈ Ioo u L, Qt 𝓘(ℝ, ℝ) (𝓡 2) ∞ gamma t) ∧
      HasDerivWithinAt gamma v (Ioi u) u ∧ v ≠ 0 ∧
      G.cV (gamma u) v = 1 ∧ c ≠ 0 ∧ v = c • deriv alpha p := by
  obtain ⟨u, hu, b0n, hlast⟩ := uAM hc
    (isCompact_Icc.image ha.continuous).isClosed j6 kS
  obtain ⟨p, hp, hpoint⟩ := b0n
  have hpa : a < p := lt_of_le_of_ne hp.1 (fun heq =>
    (aCa u hu).1 (hpoint.symm.trans (congrArg alpha heq.symm)))
  have hpb : p < b := lt_of_le_of_ne hp.2 (fun heq =>
    (aCa u hu).2 (hpoint.symm.trans (congrArg alpha heq)))
  have lU : MapsTo gamma (Ioo u L) (interior (closure U)) := by
    intro t ht
    have iaX : t ∈ Ioo 0 L := ⟨hu.1.trans ht.1, ht.2⟩
    by_contra hout
    have cW : gamma t ∈ frontier (closure U) :=
      ⟨subset_closure (abP (Ioo_subset_Icc_self iaX)), hout⟩
    have hf : gamma t ∈ alpha '' Icc a b ∪ W :=
      hfU ▸ frontier_closure_subset cW
    exact hf.elim (hlast t ⟨ht.1, ht.2.le⟩) (kH t iaX)
  obtain ⟨ow, hsmooth⟩ :=
    lcx G hK hlip hmin
  have lgq : G.og gamma (Ioo u L) :=
    fun t ht => ow t ⟨⟨hu.1.trans ht.1, ht.2⟩, lU ht⟩
  obtain ⟨v, hv, aZy, c, hcne, hvc⟩ :=
    oHt G ha hinj ⟨hpa, hpb⟩
      (l7 p ⟨hpa, hpb⟩) hW (aDB p ⟨hpa, hpb⟩)
      hU hV hdisj hfU hfV hK hc abP hlip hmin hu hpoint.symm lgq
  have dPT : G.cV (gamma u) v = 1 :=
    uDQ G hK hu.2 lgq
      (fun t ht => abP ⟨hu.1.le.trans ht.1.le, ht.2.le⟩)
      (hc.continuousAt (Icc_mem_nhds hu.1 hu.2)).continuousWithinAt
      (fun t ht => oE8 G hK hlip hmin
        ⟨hu.1.trans ht.1, ht.2⟩ (lU ht)) hv
  exact ⟨u, p, v, c, hu, ⟨hpa, hpb⟩, hpoint.symm, lU, lgq,
    fun t ht => hsmooth t ⟨hu.1.trans ht.1, ht.2⟩ (lU ht), hv, aZy, dPT, hcne, hvc⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Metric
open scoped intervalIntegral
namespace PoincareMT
theorem uHO
    (N : ajz) {a M L : ℝ}
    (kq : aD1 N.metric N.connection 1 a < M) (hL : 0 < L) :
    ∃ l u : ℝ, l < a ∧ a < u ∧ u - l < acA ∧
      aki N.metric 1 l u < L ∧
      ∀ p ∈ Icc l u, aD1 N.metric N.connection 1 p ≤ M := by
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, aot N.metric 1 t
  have hs := (bWE N one_ne_zero).continuous
  have hF : Qf F := continuous_iff_continuousAt.mpr
    (fun x => (hs.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt)
  have hk := fKZ N one_ne_zero
  let V : Set ℝ := {p | aD1 N.metric N.connection 1 p < M} ∩
    {p | |F p - F a| < L / 4} ∩ {p | |p - a| < acA / 4}
  have hV : IsOpen V :=
    ((isOpen_lt hk continuous_const).inter
      (isOpen_lt (hF.sub continuous_const).abs continuous_const)).inter
      (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)
  have haV : a ∈ V := by
    refine ⟨⟨kq, ?_⟩, ?_⟩
    · change |F a - F a| < L / 4
      simpa only [sub_self, abs_zero] using (by positivity : (0 : ℝ) < L / 4)
    · change |a - a| < acA / 4
      simpa only [sub_self, abs_zero] using
        (by exact div_pos Real.two_pi_pos (by norm_num) : (0 : ℝ) < acA / 4)
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hV a haV
  let l := a - d / 2
  let u := a + d / 2
  have hla : l < a := by dsimp only [l]; linarith only [hd]
  have hau : a < u := by dsimp only [u]; linarith only [hd]
  have hlu : l < u := hla.trans hau
  have hsub : Icc l u ⊆ V := by
    intro p hp
    apply hball
    rw [mem_ball, Real.dist_eq, abs_lt]
    dsimp only [l, u] at hp
    constructor <;> linarith only [hp.1, hp.2, hd]
  have hl := hsub (show l ∈ Icc l u from ⟨le_rfl, hlu.le⟩)
  have hu := hsub (show u ∈ Icc l u from ⟨hlu.le, le_rfl⟩)
  refine ⟨l, u, hla, hau, ?_, ?_, fun p hp => (hsub hp).1.1.le⟩
  · have hleft := (abs_lt.mp (show |l - a| < acA / 4 from hl.2)).1
    have hright := (abs_lt.mp (show |u - a| < acA / 4 from hu.2)).2
    have hP : 0 < acA := Real.two_pi_pos
    linarith only [hleft, hright, hP]
  · have hleft := (abs_lt.mp (show |F l - F a| < L / 4 from hl.1.2)).1
    have hright := (abs_lt.mp (show |F u - F a| < L / 4 from hu.1.2)).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hs.intervalIntegrable 0 l) (hs.intervalIntegrable l u)
    change F l + aki N.metric 1 l u = F u at hadd
    linarith only [hleft, hright, hadd, hL]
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
private theorem uO0
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma)
    {T a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < T)
    (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0) :
    ∃ l u : ℝ, 0 < l ∧ l < a ∧ b < u ∧ u < T ∧
      ∀ t ∈ Icc l u, deriv gamma t ≠ 0 := by
  let X := Ioo (0 : ℝ) T ∩ {t | deriv gamma t ≠ 0}
  have hX : IsOpen X := isOpen_Ioo.inter
    (isOpen_ne.preimage (contDiff_infty_iff_deriv.mp hg).2.continuous)
  have hI : Icc a b ⊆ X :=
    fun t ht => ⟨⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩, l7 t ht⟩
  obtain ⟨l, r, hlr, hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hX.mem_nhds (hI (left_mem_Icc.mpr hab)))
  obtain ⟨s, u, hsu, hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hX.mem_nhds (hI (right_mem_Icc.mpr hab)))
  let l' := (l + a) / 2
  let u' := (b + u) / 2
  have hl'a : l' < a := by dsimp [l']; linarith [hlr.1]
  have oIa : b < u' := by dsimp [u']; linarith [hsu.2]
  have hl' : l' ∈ X := hleft ⟨by dsimp [l']; linarith [hlr.1], hl'a.trans hlr.2⟩
  have hu' : u' ∈ X := hright ⟨hsu.1.trans oIa, by dsimp [u']; linarith [hsu.2]⟩
  refine ⟨l', u', hl'.1.1, hl'a, oIa, hu'.1.2, ?_⟩
  intro t ht
  by_cases hta : t < a
  · exact (hleft ⟨by dsimp [l'] at ht; linarith [ht.1, hlr.1], hta.trans hlr.2⟩).2
  by_cases hbt : b < t
  · exact (hright ⟨hsu.1.trans hbt, by dsimp [u'] at ht; linarith [ht.2, hsu.2]⟩).2
  exact l7 t ⟨le_of_not_gt hta, le_of_not_gt hbt⟩
theorem jxm
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {T a b : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hab : a ≤ b) (ha : 0 < a) (hb : b < T)
    (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0) :
    ∃ delta > 0, ∃ H : OpenPartialHomeomorph (ℝ × ℝ) d6,
      Icc a b ×ˢ Ioo (-delta) delta ⊆ H.source ∧
      (∀ q, H q = bkz gamma q) ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      ∀ q ∈ H.source, H q ∈ gamma '' Icc 0 T ↔ q.2 = 0 := by
  obtain ⟨l, u, hl0, hla, hbu, huT, hreg⟩ := uO0 hg hab ha hb l7
  have hlu : l < u := hla.trans_le hab |>.trans hbu
  have hsub : Icc l u ⊆ Ico (0 : ℝ) T :=
    fun t ht => ⟨hl0.le.trans ht.1, ht.2.trans_lt huT⟩
  obtain ⟨epsilon, hepsilon, F, _, aa9, oA, hF, hFi, _⟩ :=
    oFD hg (hinj.mono hsub) hreg
  let tail := gamma '' (Icc (0 : ℝ) l ∪ Icc u T)
  have htail : IsClosed tail :=
    ((isCompact_Icc.union isCompact_Icc).image hg.continuous).isClosed
  have kO (t : ℝ) (ht : t ∈ Icc a b) : gamma t ∉ tail := by
    rintro ⟨s, hs, heq⟩
    have htI : t ∈ Ico (0 : ℝ) T := ⟨ha.le.trans ht.1, ht.2.trans_lt hb⟩
    have hsI : s ∈ Icc (0 : ℝ) T := by
      rcases hs with hs | hs
      · exact ⟨hs.1, hs.2.trans (hlu.le.trans huT.le)⟩
      · exact ⟨(hl0.le.trans hlu.le).trans hs.1, hs.2⟩
    have hsT : s < T := by
      by_contra hn
      have heT : s = T := le_antisymm hsI.2 (le_of_not_gt hn)
      have h0t := hinj ⟨le_rfl, ha.trans_le hab |>.trans hb⟩ htI
        (j6.trans (heT ▸ heq))
      linarith [ha.trans_le ht.1]
    have hst := hinj ⟨hsI.1, hsT⟩ htI heq
    subst s
    rcases hs with hs | hs
    · linarith [ht.1, hs.2]
    · linarith [ht.2, hs.1]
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
    simpa only [oA, dQd] using kO t ht
  obtain ⟨A, B, _, hB, hIA, h0B, hAB⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton H.open_source mJ
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp
    (hB.mem_nhds (h0B (mem_singleton (0 : ℝ))))
  refine ⟨delta, hdelta, H, ?_, eNV, hF.mono inter_subset_left,
    hFi.mono inter_subset_left, ?_⟩
  · rintro ⟨t, z⟩ ⟨ht, hz⟩
    exact hAB ⟨hIA ht, hball (by
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr hz)⟩
  · intro q hq
    constructor
    · rintro ⟨t, ht, heq⟩
      have eNW : t ∈ Ioo l u := by
        have gvQ : H q ∉ tail := hq.2.2.2
        have hnot : gamma t ∉ tail := heq ▸ gvQ
        constructor
        · by_contra hn
          exact hnot ⟨t, Or.inl ⟨ht.1, le_of_not_gt hn⟩, rfl⟩
        · by_contra hn
          exact hnot ⟨t, Or.inr ⟨le_of_not_gt hn, ht.2⟩, rfl⟩
      have hts : (t, (0 : ℝ)) ∈ F.source :=
        aa9 ⟨⟨eNW.1.le, eNW.2.le⟩, ⟨by linarith, hepsilon⟩⟩
      have he : q = (t, 0) := F.injOn hq.1 hts (by
        calc
          F q = H q := rfl
          _ = gamma t := heq.symm
          _ = F (t, 0) := by rw [oA (t, 0), dQd])
      exact congrArg Prod.snd he
    · intro hz
      refine ⟨q.1, ⟨hl0.le.trans hq.2.1.1.1.le, hq.2.1.1.2.le.trans huT.le⟩, ?_⟩
      rw [eNV]
      simp only [bkz, hz, zero_smul, add_zero]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem oEU
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ} (hab : a < b)
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      f a b ua wa ub wb ra rb) :
    ∃ cutoff > 0, ∀ sa ∈ Ioo (0 : ℝ) cutoff, ∀ sb ∈ Ioo (0 : ℝ) cutoff,
      ∃ C : ajc
        (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
        f a b ua wa ub wb sa sb,
        C.cuts.left = B.cuts.left ∧ C.cuts.right = B.cuts.right ∧
        (∀ q, C.coordinates q = B.coordinates q) ∧
        C.akz = B.akz ∧ C.rE ⊆ B.rE ∧ C.carrier ⊆ B.carrier ∧
        C.akV = segment ℝ (L (a, f a)) (L (a, f a) + sa • L (ua, wa)) ∧
        C.ajW = segment ℝ (L (b, f b)) (L (b, f b) + sb • L (ub, wb)) := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) B.erF
  obtain ⟨cutoff, aix, aQl⟩ := h9c L
    B.acq B.ajT hab B.adn B.cuts (B.height_pos ht)
  let S := B.cuts.aIh L B.acq B.ajT
  have oE2 (q : d6) : B.coordinates q = S (m8 q) := by
    change L (m8 (m8.symm
      (B.cuts.coordinates B.acq B.ajT (m8 q)))) = _
    rw [m8.apply_symm_apply]
    rfl
  refine ⟨cutoff, aix, ?_⟩
  intro sa hsa sb hsb
  obtain ⟨C, hleft, hright, aM4, ju, o7, dAD, bkA⟩ :=
    aQl sa hsa sb hsb
  have aap (q : d6) : C.coordinates q = B.coordinates q :=
    (aM4 q).trans (oE2 q).symm
  have sW : C.rE ⊆ B.rE := by
    intro q hq
    rw [C.a7A] at hq
    rw [B.a7A]
    exact ⟨hq.1, hq.2.1,
      (hq.2.2.trans_lt (ju _ hq.1)).le.trans (hmin hq.1)⟩
  refine ⟨C, hleft, hright, aap, rfl, sW, ?_, dAD, bkA⟩
  rw [o7, B.bOw]
  rintro p ⟨q, hq, rfl⟩
  refine ⟨m8.symm q, ?_, ?_⟩
  · rw [B.a7A]
    simp only [mem_ofPred_eq, m8.apply_symm_apply]
    exact ⟨hq.1, hq.2.1, (hq.2.2.trans_lt (ju q.1 hq.1)).le.trans (hmin hq.1)⟩
  · rw [oE2, m8.apply_symm_apply]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uCS
    (N : ajz) {q : ℝ → d6} {I : Set ℝ} {b t : ℝ}
    (hb : 0 < b) (hI : IsOpen I) (hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ q I)
    (hsub : Icc (0 : ℝ) b ⊆ I)
    {P : ℝ → d6 →L[ℝ] d6}
    (hPi : ∀ s ∈ Icc (0 : ℝ) b, (P s).IsInvertible)
    (hP : ∀ s ∈ Icc (0 : ℝ) b, ∀ u,
      ContDiffAt ℝ ∞ (af5 q (q s) (fun r => P r u)) s ∧
      afs N.metric q (fun r => P r u) 1 s = 0)
    {X : ℝ → d6}
    (hX : ∀ s ∈ I, ContDiffAt ℝ ∞ (af5 q (q s) X) s)
    (hjac : ∀ s ∈ Icc (0 : ℝ) b,
      afs N.metric q (afs N.metric q X 1) 1 s =
        -N.connection.curvature (q s) (X s) (jV (n := 2) q s)
          (jV (n := 2) q s))
    (ht : t ∈ Icc (0 : ℝ) b) :
    let Y := fun s => (P s).inverse (X s)
    HasDerivAt (deriv Y)
      (-(P t).inverse (N.connection.curvature (q t) (X t)
        (jV (n := 2) q t) (jV (n := 2) q t))) t := by
  let Y : ℝ → d6 := fun s => (P s).inverse (X s)
  have hqt (s : ℝ) (hs : s ∈ I) := hq.contMDiffAt (hI.mem_nhds hs)
  have hY (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) : ContDiffAt ℝ ∞ Y s :=
    RiemannianMetric.emX (hqt s (hsub hs)) (hPi s hs)
      (fun u => (hP s hs u).1) (hX s (hsub hs))
  have hval (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) :
      deriv Y s = (P s).inverse (afs N.metric q X 1 s) :=
    (bZL N.metric hb hs hPi
      (hqt s (hsub hs)) (hP s hs) ((hX s (hsub hs)).differentiableAt (by simp))).deriv
  have hDX := djR N.metric hI hq hX (hsub ht)
    (mem_extChartAt_source _)
  have hd := bZL N.metric hb ht hPi
    (hqt t (hsub ht)) (hP t ht) (hDX.differentiableAt (by simp))
  rw [hjac t ht, map_neg] at hd
  have ars := hd.hasDerivWithinAt.congr (fun s hs => hval s hs) (hval t ht)
  have hV : ContDiffAt ℝ ∞ (deriv Y) t := (hY t ht).derivWithin (by simp)
  have heq := ((hV.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hb t ht)).symm.trans
      (ars.derivWithin (uniqueDiffOn_Icc hb t ht))
  exact heq ▸ (hV.differentiableAt (by simp)).hasDerivAt
theorem uCT
    (N : ajz) {q : ℝ → d6} {I : Set ℝ} {b t : ℝ}
    (hb : 0 < b) (hI : IsOpen I) (hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ q I)
    (hsub : Icc (0 : ℝ) b ⊆ I)
    {P : ℝ → d6 →L[ℝ] d6}
    (hPi : ∀ s ∈ Icc (0 : ℝ) b, (P s).IsInvertible)
    (hP : ∀ s ∈ Icc (0 : ℝ) b, ∀ u,
      ContDiffAt ℝ ∞ (af5 q (q s) (fun r => P r u)) s ∧
      afs N.metric q (fun r => P r u) 1 s = 0)
    (hpair : ∀ s ∈ Icc (0 : ℝ) b, ∀ u v,
      N.metric.inner (q s) (P s u) (P s v) = inner ℝ u v)
    (theta nu : d6) (lX : inner ℝ theta theta = 1)
    (horth : inner ℝ theta nu = 0)
    (aev : ∀ s ∈ Icc (0 : ℝ) b, P s theta = jV (n := 2) q s)
    {X : ℝ → d6}
    (hX : ∀ s ∈ I, ContDiffAt ℝ ∞ (af5 q (q s) X) s)
    (hjac : ∀ s ∈ Icc (0 : ℝ) b,
      afs N.metric q (afs N.metric q X 1) 1 s =
        -N.connection.curvature (q s) (X s) (jV (n := 2) q s)
          (jV (n := 2) q s))
    (ht : t ∈ Icc (0 : ℝ) b) :
    let Y := fun s => (P s).inverse (X s)
    HasDerivAt (fun s => inner ℝ nu (deriv Y s))
      (-(N.connection.aF (q t) / 2) * inner ℝ nu (Y t)) t := by
  have hd := uCS N hb hI hq hsub hPi hP hX hjac ht
  have h := (hasDerivAt_const t nu).inner ℝ hd
  simp only [inner_zero_left, add_zero, inner_neg_right] at h
  rw [← aev t ht] at h
  have kq := oDr N (q t) (P t)
    (hPi t ht) (hpair t ht) theta nu ((P t).inverse (X t)) lX horth
  rw [(hPi t ht).self_apply_inverse, N.metric.eKL N.connection]
    at kq
  rw [kq, ← neg_mul] at h
  exact h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
omit [T2Space M] in
theorem lbM
    {g : RiemannianMetric 3 M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    {gamma : ℝ → M} {r : ℝ}
    (tO : ∀ x : ℝ,
      g.edist (gamma x) (polygon.map x) < ENNReal.ofReal r)
    (j : Fin N) {z : aW}
    (hz : z ∈ baj j) :
    g.edist (gamma (z 0)) ((polygon.side j).map
      (z 0 - acv N j)) < ENNReal.ofReal r := by
  have hs : z 0 - acv N j ∈
      Icc (0 : ℝ) (agY N) := by
    change acv N j ≤ z 0 ∧
      z 0 ≤ acv N j + agY N ∧
        0 ≤ z 1 ∧ z 1 ≤ 1 at hz
    constructor
    · exact sub_nonneg.mpr hz.1
    · linarith [hz.2.1]
  have hc := polygon.d42 j (z 0 - acv N j) hs
  rw [← hc]
  rw [show acv N j + (z 0 - acv N j) = z 0 by ring]
  exact tO (z 0)
omit [T2Space M] in
theorem uBi
    {g : RiemannianMetric 3 M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    {gamma : ℝ → M} {U : Set (M × M)} {H : ℝ × (M × M) → M}
    (hU : IsOpen U)
    (hH : Ql
      ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U))
    (kN : Ql 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma Set.univ)
    (hpair : ∀ j : Fin N, ∀ p ∈ baj j,
      (gamma (p 0), (polygon.side j).map
        (p 0 - acv N j)) ∈ U)
    (j : Fin N) {x : aW}
    (hx : x ∈ interior (baj j))
    {r : ℝ}
    (tO : ∀ y : ℝ,
      g.edist (gamma y) (polygon.map y) < ENNReal.ofReal r)
    (ad5 : g.edist (gamma (x 0)) ((polygon.side j).map
      (x 0 - acv N j)) < ENNReal.ofReal r →
      H (0, gamma (x 0), (polygon.side j).map
        (x 0 - acv N j)) = gamma (x 0) ∧
      H (1, gamma (x 0), (polygon.side j).map
        (x 0 - acv N j)) =
          (polygon.side j).map (x 0 - acv N j) ∧
      g.og
        (fun t => H (t, gamma (x 0), (polygon.side j).map
          (x 0 - acv N j))) (Ioo (-1 : ℝ) 2) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV
          (H (t, gamma (x 0), (polygon.side j).map
            (x 0 - acv N j)))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
            (fun s => H (s, gamma (x 0), (polygon.side j).map
              (x 0 - acv N j))) t 1) =
            (g.edist (gamma (x 0)) ((polygon.side j).map
              (x 0 - acv N j))).toReal) ∧
      g.pathELength
        (fun t => H (t, gamma (x 0), (polygon.side j).map
          (x 0 - acv N j))) 0 1 =
        g.edist (gamma (x 0)) ((polygon.side j).map
          (x 0 - acv N j))) :
    g.cV
      (H (x 1, gamma (x 0), (polygon.side j).map
        (x 0 - acv N j)))
      (mfderiv (𝓡 2) (𝓡 3)
        (fun p : aW => H (p 1, gamma (p 0),
          (polygon.side j).map (p 0 - acv N j))) x
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      (g.edist (gamma (x 0)) ((polygon.side j).map
        (x 0 - acv N j))).toReal := by
  apply uA5 polygon hU hH kN hpair j
    (interior_subset hx)
    (lbM polygon tO j
      (interior_subset hx))
    ad5
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
omit [T2Space M] in
theorem oCZ
    (g : RiemannianMetric n M) (D : aO g)
    {p q : M} {r : ℝ} {H : ℝ × (M × M) → M}
    (hr : g.edist p q < ENNReal.ofReal r)
    (hsmooth : Ql 𝓘(ℝ, ℝ) (𝓡 n)
      ∞ (fun t : ℝ => H (t, p, q)) (Ioo (-1 : ℝ) 2))
    (aDX : g.edist p q < ENNReal.ofReal r →
      H (0, p, q) = p ∧ H (1, p, q) = q ∧
      g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV (H (t, p, q))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
            (fun s => H (s, p, q)) t 1) = (g.edist p q).toReal) ∧
      g.pathELength (fun t => H (t, p, q)) 0 1 = g.edist p q) :
    ∃ side : cfk g D 1 p q,
      ∀ t : ℝ, side.map t = H (t, p, q) := by
  rcases aDX hr with ⟨h0, h1, ow, oM, uj⟩
  let side : cfk g D 1 p q := {
    map := fun t => H (t, p, q)
    domain := Ioo (-1 : ℝ) 2
    aHN := isOpen_Ioo
    adn := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    smooth := hsmooth
    start := h0
    finish := h1
    speed := (g.edist p q).toReal
    eK1 := ENNReal.toReal_nonneg
    epr := by
      intro t ht
      have hIoo : t ∈ Ioo (-1 : ℝ) 2 := by
        constructor <;> linarith [ht.1, ht.2]
      exact oM t hIoo
    equation := by
      intro t ht
      have hIoo : t ∈ Ioo (-1 : ℝ) 2 := by
        constructor <;> linarith [ht.1, ht.2]
      exact ow.joT D hIoo
    minimizing := uj }
  refine ⟨side, ?_⟩
  intro t
  rfl
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem uBe
    (g : RiemannianMetric n M) {f F : aW → M}
    {N : ℕ} (hN : 0 < N) (j : Fin N)
    (afe : Qi f pJ)
    (hF : ∀ x ∈ baj j,
      Qt (𝓡 2) (𝓡 n) 1 F x)
    (hEq : EqOn f F (baj j)) :
    ∃ K : ℝ≥0, ∀ x ∈ baj j, ∀ y ∈ baj j,
      g.edist (f x) (f y) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖ := by
  let S := baj j
  have hsub : S ⊆ pJ :=
    lbP hN j
  have hfinite : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (f x) (f y) ≠ (⊤ : ENNReal) := by
    intro x hx y hy
    exact h6J g afe x (hsub hx) y (hsub hy)
  obtain ⟨K, hK⟩ := uBs g
    (uBQ hN j) hfinite hF hEq
  exact ⟨K, hK⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem oC7
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (hN : 0 < N) (polygon : aO2 g D N)
    {gamma : ℝ → M}
    (kN : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (aDY : Function.Periodic gamma c9)
    (aeu : ∀ j : Fin N, polygon.vertices j = gamma (acv N j))
    {S : ℝ} (hS : 0 ≤ S)
    (hbound : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (gamma x) (jV gamma x) ≤ S) :
    ∀ j : Fin N, (polygon.side j).speed ≤ S := by
  intro j
  have hell : 0 < agY N := bve hN
  have hleft : 0 ≤ acv N j :=
    mul_nonneg (Nat.cast_nonneg _) hell.le
  have hj : (j.val : ℝ) + 1 ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hright : acv N j + agY N ≤ c9 := by
    calc
      _ = ((j.val : ℝ) + 1) * agY N := by
        dsimp only [acv]
        ring
      _ ≤ (N : ℝ) * agY N :=
        mul_le_mul_of_nonneg_right hj hell.le
      _ = c9 := bLm hN
  have hadj : g.edist (polygon.vertices j) (polygon.vertices (finRotate N j)) ≤
      ENNReal.ofReal (S * agY N) := by
    rw [aeu j, aeu (finRotate N j),
      fcy aDY hN j]
    simpa only [add_sub_cancel_left] using
      lbO g kN hleft
        (le_add_of_nonneg_right hell.le) hright hbound
  rw [(polygon.side j).gqV hell.le] at hadj
  have uj : agY N * (polygon.side j).speed ≤
      S * agY N :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS hell.le)).mp hadj
  nlinarith only [uj, hell]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qe (𝓡 3) ∞ M]
theorem jun
    (g : RiemannianMetric 3 M)
    {Z : Type*} [Qb Z] [CompactSpace Z]
    (Gamma : Z → yW (M := M)) (ahj : Qf Gamma) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z : Z, ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (qo (Gamma z) x)
        (jV (qo (Gamma z)) x) ≤ S := by
  let : RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle lQ (Qh (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let Y := Z × Icc (0 : ℝ) c9
  have nQ : Qf (fun w : Y =>
      bsK (qo (Gamma w.1)) w.2) :=
    fcw.comp
      ((ahj.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have oM : Qf (fun w : Y =>
      g.cV (qo (Gamma w.1) w.2)
        (jV (qo (Gamma w.1)) w.2)) :=
    (nQ.inner_bundle nQ).sqrt
  obtain ⟨S0, hS0⟩ := (isCompact_range oM).bddAbove
  refine ⟨max S0 0, le_max_right _ _, ?_⟩
  intro z x hx
  exact (hS0 (mem_range_self (z, (⟨x, hx⟩ : Icc (0 : ℝ) c9)))).trans
    (le_max_left _ _)
theorem jwM {S r : ℝ} (hr : 0 < r) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      2 * S * agY N < r := by
  obtain ⟨N0, abo⟩ := exists_nat_gt
    (max (1 : ℝ) (2 * S * c9 / r))
  have hN0 : 0 < N0 := by
    have h1 : (1 : ℝ) < N0 := (le_max_left _ _).trans_lt abo
    exact_mod_cast (zero_lt_one.trans h1)
  refine ⟨N0, hN0, ?_⟩
  intro N cfS
  have hN : 0 < N := hN0.trans_le cfS
  have b43 : (0 : ℝ) < N := by exact_mod_cast hN
  have hratio : 2 * S * c9 / r < (N : ℝ) :=
    ((le_max_right _ _).trans_lt abo).trans_le (by exact_mod_cast cfS)
  have hprod := (div_lt_iff₀ hr).mp hratio
  dsimp only [agY]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ b43).mpr
  nlinarith only [hprod]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter
open scoped Topology ContDiff SchwartzMap
namespace Complex
private def t67 (e : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ where
  toFun z := (e z - e 0) / (e 1 - e 0)
  invFun z := e.symm ((e 1 - e 0) * z + e 0)
  left_inv z := by
    have hd : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (e.injective.ne one_ne_zero)
    simp only [mul_div_cancel₀ _ hd, sub_add_cancel, e.symm_apply_apply]
  right_inv z := by
    have hd : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (e.injective.ne one_ne_zero)
    simp only [e.apply_symm_apply, add_sub_cancel_right, mul_div_cancel_left₀ _ hd]
  continuous_toFun := (e.continuous.sub continuous_const).div_const _
  continuous_invFun := e.symm.continuous.comp
    ((continuous_const.mul continuous_id).add continuous_const)
theorem t68 (μ : 𝓢(ℂ, ℂ))
    (hμ : Qs (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) :
    ∃ e : ℂ ≃ₜ ℂ, Qg ℝ ∞ (e : ℂ → ℂ) ∧ Qg ℝ ∞ (e.symm : ℂ → ℂ) ∧
      e 0 = 0 ∧ e 1 = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧
        Tendsto (fderiv ℝ (e : ℂ → ℂ)) (cocompact ℂ)
          (𝓝 (c • ContinuousLinearMap.id ℝ ℂ)) ∧
        ∀ z, fderiv ℝ (e : ℂ → ℂ) z 1 + I * fderiv ℝ (e : ℂ → ℂ) z I =
          μ z * (fderiv ℝ (e : ℂ → ℂ) z 1 - I * fderiv ℝ (e : ℂ → ℂ) z I) := by
  obtain ⟨f, hf, hfi, hlim, heq⟩ := t69 μ hμ hk hbound
  have hd : f 1 - f 0 ≠ 0 := sub_ne_zero.mpr (f.injective.ne one_ne_zero)
  let c : ℂ := (f 1 - f 0)⁻¹
  let e := t67 f
  have he (z : ℂ) : e z = c * (f z - f 0) := by
    change (f z - f 0) / (f 1 - f 0) = _
    simp only [div_eq_mul_inv, c, mul_comm]
  have hef : (e : ℂ → ℂ) = fun z => c * (f z - f 0) := funext he
  have hD (z : ℂ) : fderiv ℝ (e : ℂ → ℂ) z = c • fderiv ℝ (f : ℂ → ℂ) z := by
    have h := ((hf.differentiable (by simp) z).hasFDerivAt.sub_const (f 0)).const_smul c
    rw [hef]
    simpa only [Pi.smul_apply, smul_eq_mul] using! h.fderiv
  refine ⟨e, ?_, ?_, ?_, ?_, c, inv_ne_zero hd, ?_, ?_⟩
  · rw [hef]
    exact contDiff_const.mul (hf.sub (contDiff_const (c := f 0)))
  · change ContDiff ℝ ∞ (fun z => f.symm ((f 1 - f 0) * z + f 0))
    exact hfi.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  · simp only [he, sub_self, mul_zero]
  · rw [he]
    exact inv_mul_cancel₀ hd
  · simpa only [funext hD] using hlim.const_smul c
  · intro z
    simp only [hD, smul_apply, smul_eq_mul]
    calc
      _ = c * (fderiv ℝ (f : ℂ → ℂ) z 1 + I * fderiv ℝ (f : ℂ → ℂ) z I) := by ring
      _ = c * (μ z * (fderiv ℝ (f : ℂ → ℂ) z 1 - I * fderiv ℝ (f : ℂ → ℂ) z I)) := by
        rw [heq]
      _ = _ := by ring
end Complex
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M] [T2Space M]
  [Qc lQ M] [Qe (𝓡 3) ∞ M]
theorem tVF (g : RiemannianMetric 3 M)
    (compact : Qn (univ : Set M)) (gamma : yW (M := M))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ eta in 𝓝 gamma,
      ∃ A : agw g (qo gamma) (qo eta),
        Qm (𝓡 2) (𝓡 3) 1 A.map ∧ A.area < epsilon := by
  obtain ⟨C, U, hU, gl5, h0, h1, hdiag, hC⟩ :=
    eHW (𝓡 3) compact 1
  let S : Set (yW (M := M)) := {eta | ∀ z : q9, (eta z, gamma z) ∈ U}
  have kN : gamma ∈ S := fun z => gl5 (by rfl : (gamma z, gamma z) ∈ diagonal M)
  have hpair : Qf (fun q : yW (M := M) × q9 =>
      (q.1 q.2, gamma q.2)) :=
    d3m.prodMk (gamma.continuous.comp continuous_snd)
  have hS : S ∈ 𝓝 gamma := by
    have agL : Qn (univ : Set q9) := isCompact_univ
    have h := agL.eventually_forall_of_forall_eventually
      (x₀ := gamma) (P := fun eta z => (eta z, gamma z) ∈ U)
        (fun z _ => hpair.continuousAt.preimage_mem_nhds
          (hU.mem_nhds (gl5 (by rfl : (gamma z, gamma z) ∈ diagonal M))))
    filter_upwards [h] with eta jh
    exact fun z => jh z (mem_univ z)
  have hangle (eta : S) (x : ℝ) :
      (qo eta.val x, qo gamma x) ∈ U := by
    have he : qo eta.val x = eta.val ⟨lO x, amC x⟩ :=
      eta.val.boundary ⟨lO x, amC x⟩
    have hg : qo gamma x = gamma ⟨lO x, amC x⟩ :=
      gamma.boundary ⟨lO x, amC x⟩
    rw [he, hg]
    exact eta.property _
  have l7 (eta : S) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      Qt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (s, qo eta.val x, qo gamma x) :=
    hC _ ⟨hs, hangle eta x⟩
  have hdensity := tVG g C
    (fun _ : S => gamma) (fun eta : S => eta.val) continuous_const continuous_subtype_val
    (fun q => l7 q.1 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _)
  let V : ℝ := volume.real pJ
  let delta : ℝ := epsilon / (V + 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hV1 : 0 < V + 1 := by linarith
  have hdelta : 0 < delta := div_pos hepsilon hV1
  have cQ : ∀ᶠ eta : S in 𝓝 (⟨gamma, kN⟩ : S),
      ∀ p ∈ pJ,
        abV g (cZJ C gamma eta.val) p < delta := by
    apply gsY.eventually_forall_of_forall_eventually
    intro p _
    apply (isOpen_lt hdensity continuous_const).mem_nhds
    change abV g (cZJ C gamma gamma) p < delta
    rw [tVH g C hdiag]
    exact hdelta
  have akj : ∀ᶠ eta : S in 𝓝 (⟨gamma, kN⟩ : S),
      ∃ A : agw g (qo gamma) (qo eta.val),
        Qm (𝓡 2) (𝓡 3) 1 A.map ∧ A.area < epsilon := by
    filter_upwards [cQ] with eta jh
    let f := cZJ C gamma eta.val
    have hf := tVI C gamma eta.val (l7 eta)
    let A := jsr g f hf
      (tVJ C gamma eta.val)
      (tVK C h0 gamma eta.val)
      (tVL C gamma eta.val (fun x => h1 _ (hangle eta x)))
    refine ⟨A, hf, ?_⟩
    have hnorm : ‖A.area‖ ≤ delta * V := by
      apply norm_setIntegral_le_of_norm_le_const gsY.measure_lt_top
      intro p hp
      rw [Real.norm_eq_abs, abs_of_nonneg
        (show 0 ≤ abV g A.map p from Real.sqrt_nonneg _)]
      exact (jh p hp).le
    have hbound : A.area ≤ delta * V := (le_abs_self _).trans hnorm
    have aed : delta * (V + 1) = epsilon := div_mul_cancel₀ epsilon hV1.ne'
    exact hbound.trans_lt (by nlinarith)
  rw [← map_nhds_subtype_coe_eq_nhds kN hS]
  exact akj
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ} (F : bY 3 M (Icc a b))
theorem t9J (compact : Qn (univ : Set M))
    {A L eta : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (jh : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ n : ℕ, ∃ error : ℝ, 0 < error ∧
      ∀ (f : ℝ → ℝ) (time : ℕ → ℝ) (good : Finset ℕ),
        (∀ t ∈ Icc a b, |f t| ≤ A) →
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ L * |t - s|) →
        time 0 = a → time n = b → (∀ i ≤ n, time i ∈ Icc a b) →
        (∀ i < n, time i ≤ time (i + 1)) →
        (∀ i < n, i ∈ good → f (time (i + 1)) ≤
          cQh F (time i) (f (time i)) (time (i + 1)) + error) →
        (∑ i ∈ Finset.range n, if i ∈ good then 0 else time (i + 1) - time i) ≤ delta →
        f b < aVD F (f a) b + eta := by
  obtain ⟨G, hG, U, hU, acM⟩ := t9K F compact hA hL
  let W := aNI F b
  have hW : 0 < W := h5h F b
  let delta := eta * W / (4 * G)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  refine ⟨delta, hdelta, ?_⟩
  intro n
  let error := eta * W / (4 * U * ((n : ℝ) + 1))
  have yJ : 0 < error := by dsimp [error]; positivity
  refine ⟨error, yJ, ?_⟩
  intro f time good hbound hlip hstart j6 htime aj4 adX o8
  have h := acM f n time good delta error hbound hlip hstart j6 htime aj4
    yJ.le adX o8
  have aed : (G * delta + U * (n : ℝ) * error) / W ≤ eta / 2 := by
    calc
      _ ≤ (G * delta + U * ((n : ℝ) + 1) * error) / W := by
        apply div_le_div_of_nonneg_right _ hW.le
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hU.le) yJ.le
      _ = eta / 2 := by
        dsimp [delta, error]
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
  change f b ≤ aVD F (f a) b +
    (G * delta + U * (n : ℝ) * error) / W at h
  linarith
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
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
noncomputable def bWr (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (p : M) (i : ℕ) (t x : ℝ) :
    Qa ℝ (Fin n) :=
  mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (c x t).1
    (P.charts.split (c x t) (cao P.flow c i t x)).1
theorem k6i (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    jV (n := n) (fun y => (c y t).1) x = oc P.flow c t x •
      (P.charts.split (c x t) (cao P.flow c 0 t x)).1 := by
  let := P.charts.chartedSpace
  have hfst : Qm (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have hchain := mfderiv_comp_apply (f := fun y => c y t)
    (g := (Prod.fst : P.charts.Point → M)) x
    (hfst.mdifferentiableAt (by simp))
    ((hc.wA_regular t ht x).mdifferentiableAt (by norm_num)) (1 : ℝ)
  change jV (n := n) (fun y => (c y t).1) x = _ at hchain
  rw [← P.charts.bmo] at hchain
  change jV (n := n) (fun y => (c y t).1) x =
    (P.charts.split (c x t) (jV (n := n + 1) (fun y => c y t) x)).1 at hchain
  rw [hchain]
  simp only [cao, afv, map_smul, Prod.smul_fst,
    smul_smul, mul_inv_cancel₀ (oY.aDl P.flow c hc ht x).ne', one_smul]
theorem gtR (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    (p : M) {t x : ℝ} (ht : t ∈ Icc a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qj (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1)
      (oc P.flow c t x • bWr P c p 0 t x) x := by
  let := P.charts.chartedSpace
  have hfst : Qm (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have kN : Qp 𝓘(ℝ, ℝ) (𝓡 n) (fun y => (c y t).1) x :=
    (hfst.mdifferentiableAt (by simp)).comp x
      ((hc.wA_regular t ht x).mdifferentiableAt (by norm_num))
  have he := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hx
  have h : Qj (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (c x t).1
        (jV (n := n) (fun y => (c y t).1) x)) x :=
    (he.hasMFDerivAt.comp x kN.hasMFDerivAt).hasFDerivAt.hasDerivAt
  rw [k6i P c hc ht, map_smul] at h
  exact h
theorem otd [T2Space M]
    (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) (i : ℕ) :
    Qj (bWr P c p i t)
      (oc P.flow c t x • bWr P c p (i + 1) t x -
        M04.axl (F.connection t) (chartAt (Qa ℝ (Fin n)) p)
          ((chartAt (Qa ℝ (Fin n)) p) (c x t).1)
          (oc P.flow c t x • bWr P c p 0 t x)
          (bWr P c p i t x)) x := by
  let := P.charts.chartedSpace
  have hfst : Qm (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have aak : Qm 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ (fun y => c y t) :=
    hc.aoa.comp_contMDiff (contDiff_id.prodMk contDiff_const).contMDiff
      (fun _ => ⟨mem_univ _, ht⟩)
  have hbase : Qm 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => (c y t).1) := hfst.comp aak
  have nQ : Qm 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent ∞
      (fun y => (⟨c y t, cao P.flow c i t y⟩ :
        Qo (𝓡 (n + 1)) P.charts.Point)) :=
    (juj c hc i).comp_contMDiff
      (contDiff_id.prodMk contDiff_const).contMDiff (fun _ => ⟨mem_univ _, ht⟩)
  have hpull := ua8 P t (nQ.mdifferentiableAt (by simp) (x := x))
  rw [ote c hc (Ioo_subset_Icc_self ht),
    map_smul, Prod.smul_fst] at hpull
  have h := ua9 (F.connection t) p
    hbase (otf P c hc ht i) hx
  dsimp only at h
  rw [← hpull,
    k6i P c hc (Ioo_subset_Icc_self ht), map_smul,
    map_smul] at h
  exact h
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.atB
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qe (𝓡 3) ∞ M]
def bow (f : aW → M) (z : aW) (i : Fin 2) :
    Qh (𝓡 3) (f z) :=
  mfderivWithin (𝓡 2) (𝓡 3) f n7 z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
theorem jrS (f : aW → M)
    (hf : Ql (𝓡 2) (𝓡 3) 1 f n7) (i : Fin 2) :
    Qi (fun z => (⟨f z, bow f z i⟩ : Qo (𝓡 3) M))
      n7 :=
  (hf.continuousOn_tangentMapWithin le_rfl h4n).comp
    (((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn) (fun _ hw => hw)
omit [Qe (𝓡 3) ∞ M] in
theorem tQC (f : aW → M) {z : aW}
    (hz : z ∈ Metric.ball (0 : aW) 1) (i : Fin 2) :
    bow f z i = mfderiv (𝓡 2) (𝓡 3) f z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  have hmem : n7 ∈ 𝓝 z :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  exact congrArg (fun L : Qh (𝓡 2) z →L[ℝ] Qh (𝓡 3) (f z) =>
    L (EuclideanSpace.basisFun (Fin 2) ℝ i)) (mfderivWithin_of_mem_nhds hmem)
def bLu (g : RiemannianMetric 3 M) (f : aW → M)
    (z : aW) : ℝ := g.inner (f z) (bow f z 0) (bow f z 0)
theorem oli (g : RiemannianMetric 3 M)
    (f : aW → M) (hf : Ql (𝓡 2) (𝓡 3) 1 f n7) :
    Qi (bLu g f) n7 :=
  fIS g f (fun z => bow f z 0)
    (fun z => bow f z 0) (jrS f hf 0)
    (jrS f hf 0)
theorem tQD (g : RiemannianMetric 3 M) (f : aW → M)
    (hf : Ql (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ z ∈ Metric.ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {z : aW} (hz : z ∈ n7) (i j : Fin 2) :
    g.inner (f z) (bow f z i) (bow f z j) =
      if i = j then bLu g f z else 0 := by
  have heq : EqOn
      (fun w => g.inner (f w) (bow f w i) (bow f w j))
      (fun w => if i = j then bLu g f w else 0)
      (Metric.ball (0 : aW) 1) := by
    intro w hw
    obtain ⟨c, hc⟩ := abP w hw
    have hp (k l : Fin 2) : g.inner (f w) (bow f w k) (bow f w l) =
        if k = l then c else 0 := by
      simpa only [tQC f hw, xZ, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A k l) hc
    have hc0 : bLu g f w = c := by
      simpa only [bLu, ite_true] using hp 0 0
    dsimp only
    rw [hc0]
    exact hp i j
  have hleft := fIS g f
    (fun w => bow f w i) (fun w => bow f w j)
    (jrS f hf i) (jrS f hf j)
  have hright : Qi
      (fun w => if i = j then bLu g f w else 0) n7 := by
    split_ifs
    · exact oli g f hf
    · exact continuousOn_const
  exact heq.of_subset_closure hleft hright Metric.ball_subset_closedBall (by
    rw [closure_ball (0 : aW) one_ne_zero]
    exact Subset.rfl) hz
theorem k2e (g : RiemannianMetric 3 M) (f : aW → M)
    (hf : Ql (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ z ∈ Metric.ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {z : aW} (hz : z ∈ n7) (v : aW) :
    g.inner (f z) (mfderivWithin (𝓡 2) (𝓡 3) f n7 z v)
      (mfderivWithin (𝓡 2) (𝓡 3) f n7 z v) =
        bLu g f z * ‖v‖ ^ 2 := by
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hd : mfderivWithin (𝓡 2) (𝓡 3) f n7 z v =
      v 0 • bow f z 0 + v 1 • bow f z 1 := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, bow]
  rw [hd]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    tQD g f hf abP hz]
  simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false, mul_zero,
    add_zero, zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring
theorem k2g (g : RiemannianMetric 3 M) (f : aW → M)
    (hf : Ql (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ z ∈ Metric.ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {z : aW} (hz : z ∈ n7) :
    bLu g f z = 0 ↔ mfderivWithin (𝓡 2) (𝓡 3) f n7 z = 0 := by
  constructor
  · intro hc
    ext v
    change mfderivWithin (𝓡 2) (𝓡 3) f n7 z v = 0
    by_contra hv
    have hpos := g.pos (f z) (mfderivWithin (𝓡 2) (𝓡 3) f n7 z v) hv
    rw [k2e g f hf abP hz, hc, zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  · intro hd
    simp [bLu, bow, hd]
theorem tQE (g : RiemannianMetric 3 M)
    (f : aW → M) (hf : Ql (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ z ∈ Metric.ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {z : aW} (hz : z ∈ n7) {v : aW} (hv : v ≠ 0)
    (hd : mfderivWithin (𝓡 2) (𝓡 3) f n7 z v = 0) :
    mfderivWithin (𝓡 2) (𝓡 3) f n7 z = 0 := by
  apply (k2g g f hf abP hz).mp
  have hnorm := k2e g f hf abP hz v
  rw [hd] at hnorm
  have hh : bLu g f z * ‖v‖ ^ 2 = 0 := by simpa using hnorm.symm
  exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
end PoincareMT.atB
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
open aLT
private theorem t16
    {M : Type*} [Qb M] [Qc lQ M]
    [Qe (𝓡 3) ∞ M] {N : ℕ}
    (e : M → Qa ℝ (Fin N)) (he : Qm (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p)) (p : M)
    (E : OpenPartialHomeomorph lQ lQ)
    (hsource : (chartAt lQ p) p ∈ E.source)
    (hE : ContDiffOn ℝ ∞ E E.source) :
    ∃ (B : Qa ℝ (Fin N) → lQ) (L : NNReal),
      Qg ℝ 1 B ∧ LipschitzWith L B ∧
        (∀ y, ‖fderiv ℝ B y‖ ≤ (L : ℝ)) ∧
        ∀ᶠ q in 𝓝 p, B (e q) = E ((chartAt lQ p) q) := by
  obtain ⟨H, C, hH, hHD, hHL, aYL⟩ := ooz e he hinj p
  have jix : ∀ᶠ q in 𝓝 p, H (e q) = (chartAt lQ p) q := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using aYL
  have hEH : ContDiffAt ℝ 1 E (H (e p)) := by
    rw [jix.self_of_nhds]
    exact (hE.contDiffAt (E.open_source.mem_nhds hsource)).of_le (by simp)
  obtain ⟨A, K, hA, hAD, aH8⟩ := h5r hEH
  have hAL : LipschitzWith K A := lipschitzWith_of_nnnorm_fderiv_le
    (hA.differentiable one_ne_zero) (fun y => hAD y)
  refine ⟨A ∘ H, K * C, hA.comp hH, hAL.comp hHL, ?_, ?_⟩
  · intro y
    rw [fderiv_comp y (hA.differentiable one_ne_zero _) (hH.differentiable one_ne_zero _),
      NNReal.coe_mul]
    exact ((fderiv ℝ A (H y)).opNorm_comp_le _).trans
      (mul_le_mul (hAD _) (hHD _) (norm_nonneg _) K.coe_nonneg)
  · filter_upwards [(hH.continuous.comp he.continuous).continuousAt.eventually aH8,
      jix] with q hAq hHq
    change A (H (e q)) = E ((chartAt lQ p) q)
    change A (H (e q)) = E (H (e q)) at hAq
    rw [hAq, hHq]
set_option maxHeartbeats 1400000 in
theorem t17
    {M : Type*} [TopologicalSpace M] [ChartedSpace lQ M]
    [IsManifold (𝓡 3) ∞ M] {N : ℕ}
    (e : M → EuclideanSpace ℝ (Fin N)) (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    {R : ℝ} (hR : 0 < R) (F : atO e (ball (0 : aW) R))
    {q : aW → M} (hq : ContinuousOn q (closedBall (0 : aW) R))
    (gtn : q =ᵐ[volume.restrict (ball (0 : aW) R)] F.value)
    (hqs : ContMDiffOn (𝓡 2) (𝓡 3) ∞ q
      (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (C : ℝ → M) (hC : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ C) (s : ℝ)
    (l7 : jV (n := 3) C s ≠ 0)
    (b : ℝ → ℝ) (hb : ContinuousAt b 0) (hb0 : b 0 = s)
    (htrace : ∀ t ∈ Icc (-R) R,
      q (t • EuclideanSpace.basisFun (Fin 2) ℝ 0) = C (b t)) :
    let c := chartAt lQ (C s)
    ∃ (j : Fin 3) (E : OpenPartialHomeomorph lQ lQ)
      (r : ℝ) (B : EuclideanSpace ℝ (Fin N) → lQ) (L : NNReal),
      0 < r ∧ r < R ∧ ContDiffOn ℝ ∞ E E.source ∧
      ContDiffOn ℝ ∞ E.symm E.target ∧
      ContDiff ℝ 1 B ∧ LipschitzWith L B ∧ (∀ y, ‖fderiv ℝ B y‖ ≤ (L : ℝ)) ∧
      MapsTo q (closedBall (0 : aW) r) c.source ∧
      MapsTo (c ∘ q) (closedBall (0 : aW) r) E.source ∧
      ∃ X : atO (id : lQ → lQ) (ball (0 : aW) r),
        (∀ z, X.value z = B (e (q z))) ∧
        (∀ i z, X.derivative i z = fderiv ℝ B (e (q z)) (F.derivative i z)) ∧
        EqOn X.value (E ∘ c ∘ q) (closedBall (0 : aW) r) ∧
        ContinuousOn X.value (closedBall (0 : aW) r) ∧
        ContDiffOn ℝ ∞ X.value (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
        ∀ t ∈ Icc (-r) r,
          X.value (t • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
            (b t - s) • EuclideanSpace.basisFun (Fin 3) ℝ j := by
  let c := chartAt lQ (C s)
  let I := C ⁻¹' c.source
  have hI : IsOpen I := c.open_source.preimage hC.continuous
  have hs : s ∈ I := mem_chart_source lQ (C s)
  have hc : ContDiffOn ℝ ∞ (c ∘ C) I :=
    (contMDiffOn_chart.comp hC.contMDiffOn (fun _ ht => ht)).contDiffOn
  have hJh : deriv (c ∘ C) s = mfderiv (𝓡 3) (𝓡 3) c (C s)
      (jV (n := 3) C s) := by
    have hh := congrArg (fun A : ℝ →L[ℝ] lQ => A 1)
      (mfderiv_comp s ((mdifferentiable_chart (I := 𝓡 3) (C s)).mdifferentiableAt hs)
        ((hC s).mdifferentiableAt (by simp)))
    simpa +instances only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_one_eq_deriv, jV, c] using! hh
  have hcne : deriv (c ∘ C) s ≠ 0 := by
    intro hz
    apply l7
    apply ((mdifferentiable_chart (I := 𝓡 3) (C s)).mfderiv hs).injective
    change mfderiv (𝓡 3) (𝓡 3) c (C s) (jV (n := 3) C s) =
      mfderiv (𝓡 3) (𝓡 3) c (C s) 0
    rw [← hJh, hz, map_zero]
  obtain ⟨j, J, E, hJ, hsJ, _hJI, hsrc, _hzero, _hmap, hE, hEs, mJ, _hinv⟩ :=
    opB hI hs hc hcne
  obtain ⟨B, L, hB, zO, hBD, aUp⟩ := t16 e he hinj (C s) E hsrc hE
  have hq0 : q 0 = C s := by
    simpa only [zero_smul, hb0] using htrace 0 ⟨by linarith, hR.le⟩
  have cXU : ContinuousAt q 0 := hq.continuousAt (closedBall_mem_nhds _ hR)
  have bsL : ContinuousAt c (q 0) := by
    rw [hq0]
    exact c.continuousOn.continuousAt (c.open_source.mem_nhds hs)
  have iJ : ∀ᶠ z in 𝓝 (0 : aW),
      q z ∈ c.source ∧ c (q z) ∈ E.source ∧ B (e (q z)) = E (c (q z)) := by
    have ha : ∀ᶠ z in 𝓝 (0 : aW), q z ∈ c.source :=
      cXU.eventually (by rw [hq0]; exact c.open_source.mem_nhds hs)
    have hb' : ∀ᶠ z in 𝓝 (0 : aW), c (q z) ∈ E.source :=
      (bsL.comp cXU).eventually (by
        change ∀ᶠ y in 𝓝 (c (q 0)), y ∈ E.source
        rw [hq0]
        exact E.open_source.mem_nhds hsrc)
    have hd : ∀ᶠ z in 𝓝 (0 : aW), B (e (q z)) = E (c (q z)) :=
      cXU.eventually (by simpa only [hq0, c] using aUp)
    exact ha.and (hb'.and hd)
  obtain ⟨eta, jh, hcap⟩ := Metric.mem_nhds_iff.mp iJ
  have hbJ : ∀ᶠ t in 𝓝 (0 : ℝ), b t ∈ J :=
    hb.eventually (by rw [hb0]; exact hJ.mem_nhds hsJ)
  obtain ⟨delta, hdelta, hbc⟩ := Metric.mem_nhds_iff.mp hbJ
  let r := min (R / 2) (min (eta / 2) (delta / 2))
  have hr : 0 < r := lt_min (half_pos hR) (lt_min (half_pos jh) (half_pos hdelta))
  have hrR : r < R := (min_le_left _ _).trans_lt (by linarith)
  have hre : r < eta := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hrd : r < delta := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have cQ (z : aW) (hz : z ∈ closedBall 0 r) :
      q z ∈ c.source ∧ c (q z) ∈ E.source ∧ B (e (q z)) = E (c (q z)) :=
    hcap (closedBall_subset_ball hre hz)
  let Fq := jsY F q (gtn.mono fun _ hz => congrArg e hz)
  let X := gs0 Fq isOpen_ball 0 hr.le (closedBall_subset_ball hrR) B hB L hBD
  have hX (z : aW) : X.value z = B (e (q z)) := rfl
  have hXe : EqOn X.value (E ∘ c ∘ q) (closedBall (0 : aW) r) :=
    fun z hz => (hX z).trans (cQ z hz).2.2
  have hU : ball (0 : aW) r ∩ {z | 0 < z 1} ⊆ closedBall (0 : aW) r :=
    inter_subset_left.trans ball_subset_closedBall
  have t18 : ContinuousOn X.value (closedBall (0 : aW) r) :=
    (hB.continuous.comp_continuousOn (he.continuous.comp_continuousOn
      (hq.mono (closedBall_subset_closedBall hrR.le)))).congr (fun z _ => hX z)
  have t19 : ContDiffOn ℝ ∞ X.value (ball (0 : aW) r ∩ {z | 0 < z 1}) := by
    have hqc := (contMDiffOn_chart.comp
      (hqs.mono (inter_subset_inter_left _ (ball_subset_ball hrR.le)))
      (fun z hz => (cQ z (hU hz)).1)).contDiffOn
    exact (hE.comp hqc (fun z hz => (cQ z (hU hz)).2.1)).congr (hXe.mono hU)
  refine ⟨j, E, r, B, L, hr, hrR, hE, hEs, hB, zO, hBD,
    (fun z hz => (cQ z hz).1), (fun z hz => (cQ z hz).2.1),
    X, hX, (fun _ _ => rfl), hXe, t18, t19, ?_⟩
  intro t ht
  have htn : ‖t • EuclideanSpace.basisFun (Fin 2) ℝ 0‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one]
    exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  rw [hXe (mem_closedBall_zero_iff.mpr htn)]
  change E (c (q (t • EuclideanSpace.basisFun (Fin 2) ℝ 0))) = _
  rw [htrace t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  exact mJ (b t) (hbc (show t ∈ ball (0 : ℝ) delta by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans_lt hrd))
end PoincareMT.avb
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff ENNReal
namespace PoincareMT.avb
open atB
def aoX (p : ℂ) (z : aW) : aW :=
  orthonormalBasisOneI.repr (awh p (orthonormalBasisOneI.repr.symm z))
def bfr (p : ℂ) (w : aW) : aW :=
  orthonormalBasisOneI.repr (clk p (orthonormalBasisOneI.repr.symm w))
theorem bWn (p : ℂ) : Qg ℝ ∞ (aoX p) :=
  orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
    (((gsI p).restrict_scalars ℝ).comp
      orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff)
theorem d6d {p : ℂ} (hp : ‖p‖ = 1) (z : aW) :
    ‖aoX p z‖ = Real.exp (-z 1) := by
  rw [aoX, orthonormalBasisOneI.repr.norm_map,
    fIU hp]
  simp [orthonormalBasisOneI_repr_symm_apply]
private theorem oqG (K : Set aW) (hK : Qn K)
    (φ ψ : aW → aW) (hφ : Qf φ)
    (hcap : MapsTo φ K n7)
    (hψ : ∀ w ∈ φ '' K, ContDiffAt ℝ 1 ψ w)
    (hleft : ∀ z ∈ K, ψ (φ z) = z) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (volume.restrict K).map φ ≤ C • volume.restrict n7 := by
  let L := φ '' K
  have hL : Qn L := hK.image hφ
  have hJ : Qi (fun z => |(fderiv ℝ ψ z).det|) L := by
    intro z hz
    exact ((ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hψ z hz).continuousAt_fderiv one_ne_zero)).abs).continuousWithinAt
  obtain ⟨B, hB⟩ := hL.bddAbove_image hJ
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, Measure.le_iff.mpr ?_⟩
  intro A hA
  have heq : φ ⁻¹' A ∩ K = ψ '' (A ∩ L) := by
    ext z
    constructor
    · rintro ⟨hzA, hz⟩
      exact ⟨φ z, ⟨hzA, mem_image_of_mem φ hz⟩, hleft z hz⟩
    · rintro ⟨w, ⟨hwA, v, hv, rfl⟩, rfl⟩
      rw [hleft v hv]
      exact ⟨hwA, hv⟩
  rw [Measure.map_apply hφ.measurable hA, Measure.restrict_apply' hK.measurableSet,
    heq, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  calc
    _ ≤ ∫⁻ z in A ∩ L, ENNReal.ofReal |(fderiv ℝ ψ z).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume (hA.inter hL.measurableSet)
        (fun z hz => ((hψ z hz.2).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    _ ≤ ∫⁻ _z in A ∩ L, ENNReal.ofReal B := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hA.inter hL.measurableSet)] with z hz
      exact ENNReal.ofReal_le_ofReal (hB ⟨z, hz.2, rfl⟩)
    _ = ENNReal.ofReal B * volume (A ∩ L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (measure_mono (inter_subset_inter_right A hcap.image_subset)) bot_le
theorem oqj {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ R : ℝ, 0 < R ∧
      (∀ z ∈ closedBall (0 : aW) R,
        bfr p (aoX p z) = z) ∧
      let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
      MapsTo (aoX p) K n7 ∧
        (∀ w ∈ aoX p '' K, ContDiffAt ℝ 1 (bfr p) w) ∧
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
          (volume.restrict K).map (aoX p) ≤ C • volume.restrict n7 := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let P := aoX p
  let Q := bfr p
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  have hP := bWn p
  have hP0 : P 0 = e p := by simp [P, e, aoX, awh]
  have hQ : ContDiffAt ℝ 1 Q (e p) := by
    have hc : ContDiffAt ℝ 1 (clk p) p :=
      ((k2A hp0).restrict_scalars ℝ).of_le (by simp)
    have hcomp := e.contDiff.contDiffAt.comp p hc
    have hinv : ContDiffAt ℝ 1 e.symm (e p) := e.symm.contDiff.contDiffAt
    have hcomp' : ContDiffAt ℝ 1 (e ∘ clk p) (e.symm (e p)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hcomp
    exact hcomp'.comp (e p) hinv
  have l7 : ∀ᶠ z in 𝓝 (0 : aW), ContDiffAt ℝ 1 Q (P z) := by
    have hconv : Tendsto P (𝓝 0) (𝓝 (e p)) := by
      have hh : Tendsto P (𝓝 0) (𝓝 (P 0)) := hP.continuous.tendsto 0
      rwa [hP0] at hh
    exact hconv.eventually (hQ.eventually (by simp))
  have hleft : ∀ᶠ z in 𝓝 (0 : aW), Q (P z) = z := by
    have hconv : Tendsto e.symm (𝓝 (0 : aW)) (𝓝 (0 : ℂ)) := by
      simpa only [map_zero] using e.symm.continuous.tendsto 0
    filter_upwards [hconv.eventually (k2B hp0)] with z hz
    change clk p (awh p (orthonormalBasisOneI.repr.symm z)) =
      orthonormalBasisOneI.repr.symm z at hz
    change orthonormalBasisOneI.repr
      (clk p (orthonormalBasisOneI.repr.symm
        (orthonormalBasisOneI.repr (awh p (orthonormalBasisOneI.repr.symm z))))) = z
    rw [LinearIsometryEquiv.symm_apply_apply, hz, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨δ, hδ, eMs⟩ := Metric.mem_nhds_iff.mp (inter_mem hleft l7)
  let R := δ / 2
  have hr : 0 < R := half_pos hδ
  have hball (z : aW) (hz : z ∈ closedBall (0 : aW) R) :
      Q (P z) = z ∧ ContDiffAt ℝ 1 Q (P z) :=
    eMs ((closedBall_subset_ball (by dsimp only [R]; linarith)) hz)
  let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  have hK : IsCompact K := (isCompact_closedBall (0 : aW) R).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hcap : MapsTo P K n7 := by
    intro z hz
    rw [n7, mem_closedBall_zero_iff, d6d hp,
      Real.exp_le_one_iff]
    exact neg_nonpos.mpr hz.2
  have hQr : ∀ w ∈ P '' K, ContDiffAt ℝ 1 Q w := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball z hz.1).2
  exact ⟨R, hr, fun z hz => (hball z hz).1, hcap, hQr,
    oqG K hK P Q hP.continuous hcap hQr (fun z hz => (hball z hz.1).1)⟩
theorem fJG :
    ∃ R : ℝ, 0 < R ∧ ∀ (p : ℂ), ‖p‖ = 1 →
      (∀ z ∈ closedBall (0 : aW) R,
        bfr p (aoX p z) = z) ∧
      let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
      MapsTo (aoX p) K n7 ∧
        (∀ w ∈ aoX p '' K, ContDiffAt ℝ 1 (bfr p) w) ∧
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
          (volume.restrict K).map (aoX p) ≤ C • volume.restrict n7 := by
  obtain ⟨R, hR, jtB, _hcap1, eMt, _C1, _hC1, _hmap1⟩ :=
    oqj (p := (1 : ℂ)) norm_one
  refine ⟨R, hR, ?_⟩
  intro p hp
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let T : aW → aW := fun w => e (e.symm w / p)
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  have hT : ContDiff ℝ 1 T :=
    e.contDiff.comp ((contDiff_id.div_const p).comp e.symm.contDiff)
  have hTP (z : aW) :
      T (aoX p z) = aoX 1 z := by
    change orthonormalBasisOneI.repr
      (orthonormalBasisOneI.repr.symm
        (orthonormalBasisOneI.repr (p * exp (I * orthonormalBasisOneI.repr.symm z))) / p) =
      orthonormalBasisOneI.repr (1 * exp (I * orthonormalBasisOneI.repr.symm z))
    rw [LinearIsometryEquiv.symm_apply_apply, one_mul]
    congr 1
    field_simp
  have hQ : bfr p = bfr 1 ∘ T := by
    funext w
    change orthonormalBasisOneI.repr (-I * log (orthonormalBasisOneI.repr.symm w / p)) =
      orthonormalBasisOneI.repr (-I * log (orthonormalBasisOneI.repr.symm
        (orthonormalBasisOneI.repr (orthonormalBasisOneI.repr.symm w / p)) / 1))
    rw [LinearIsometryEquiv.symm_apply_apply, div_one]
  have hleft (z : aW) (hz : z ∈ closedBall (0 : aW) R) :
      bfr p (aoX p z) = z := by
    rw [hQ, Function.comp_apply, hTP]
    exact jtB z hz
  let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  have hK : IsCompact K := (isCompact_closedBall (0 : aW) R).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hcap : MapsTo (aoX p) K n7 := by
    intro z hz
    rw [n7, mem_closedBall_zero_iff, d6d hp, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hz.2
  have hreg : ∀ w ∈ aoX p '' K, ContDiffAt ℝ 1 (bfr p) w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hQ]
    apply ContDiffAt.comp _ _ hT.contDiffAt
    rw [hTP]
    exact eMt _ (mem_image_of_mem _ hz)
  exact ⟨hleft, hcap, hreg,
    oqG K hK _ _ (bWn p).continuous
      hcap hreg (fun z hz => hleft z hz.1)⟩
private theorem t5f (K : Set aW) (hK : Qn K)
    (φ : aW → aW) (hφ : Qg ℝ 1 φ)
    (T : Lp ℝ 2 (volume.restrict n7) →L[ℝ] Lp ℝ 2 (volume.restrict K))
    (hT : ∀ u, T u =ᵐ[volume.restrict K] fun z => u (φ z)) :
    ∃ D : Fin 2 → (Fin 2 → Lp ℝ 2 (volume.restrict n7)) →L[ℝ]
        Lp ℝ 2 (volume.restrict K),
      ∀ i d, D i d =ᵐ[volume.restrict K] fun z =>
        ∑ j : Fin 2, (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j * d j (φ z) := by
  let a (i j : Fin 2) (z : aW) :=
    (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j
  have ha (i j : Fin 2) : Qf (a i j) :=
    (EuclideanSpace.proj j).continuous.comp
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hex (i j : Fin 2) : ∃ C : ℝ, ∀ z ∈ K, ‖a i j z‖ ≤ C :=
    hK.exists_bound_of_continuousOn (ha i j).continuousOn
  choose C hC using hex
  let A (i j : Fin 2) (z : aW) := a i j z • ContinuousLinearMap.id ℝ ℝ
  have hA (i j : Fin 2) : AEStronglyMeasurable (A i j) (volume.restrict K) :=
    ((ha i j).smul continuous_const).aestronglyMeasurable
  have hb (i j : Fin 2) : ∀ᵐ z ∂volume.restrict K, ‖A i j z‖ ≤ C i j := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    simpa only [A, norm_smul, ContinuousLinearMap.norm_id, mul_one] using hC i j z hz
  let L (i j : Fin 2) := Lp.bs1 (A i j) (hA i j) (C i j) (hb i j)
  let D (i : Fin 2) : (Fin 2 → Lp ℝ 2 (volume.restrict n7)) →L[ℝ]
      Lp ℝ 2 (volume.restrict K) :=
    ((L i 0).comp T).comp (ContinuousLinearMap.proj 0) +
      ((L i 1).comp T).comp (ContinuousLinearMap.proj 1)
  refine ⟨D, ?_⟩
  intro i d
  filter_upwards [Lp.coeFn_add (L i 0 (T (d 0))) (L i 1 (T (d 1))),
    Lp.c9F (A i 0) (hA i 0) (C i 0) (hb i 0) (T (d 0)),
    Lp.c9F (A i 1) (hA i 1) (C i 1) (hb i 1) (T (d 1)),
    hT (d 0), hT (d 1)] with z hz h0 h1 ht0 ht1
  change (L i 0 (T (d 0)) + L i 1 (T (d 1)) : Lp ℝ 2 _) z = _
  rw [hz]
  change L i 0 (T (d 0)) z + L i 1 (T (d 1)) z = _
  rw [h0, h1]
  simp only [A, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, ht0, ht1, Fin.sum_univ_two, a]
private theorem t5g (f : aW → ℝ) (hf : Qg ℝ 1 f)
    (φ : aW → aW) (hφ : Qg ℝ 1 φ) (z : aW) (i : Fin 2) :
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
theorem t2b :
    ∃ R : ℝ, 0 < R ∧ ∀ (p : ℂ), ‖p‖ = 1 →
      ∀ (u : Lp ℝ 2 (volume.restrict n7))
        (d : Fin 2 → Lp ℝ 2 (volume.restrict n7))
        (b : Lp ℝ 2 aER),
      bvq u d (a5q b) →
      let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
      let P := aoX p
      ∃ (f : ℕ → aW → ℝ)
        (A : ℕ → Lp ℝ 2 (volume.restrict K))
        (B : ℕ → Fin 2 → Lp ℝ 2 (volume.restrict K))
        (C : ℕ → Lp ℝ 2 aER)
        (U : Lp ℝ 2 (volume.restrict K))
        (D : Fin 2 → Lp ℝ 2 (volume.restrict K)),
        (∀ n, ContDiff ℝ ∞ (f n)) ∧
        (∀ n, A n =ᵐ[volume.restrict K] fun z => f n (P z)) ∧
        (∀ n i, B n i =ᵐ[volume.restrict K]
          fun z => fderiv ℝ (f n ∘ P) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) ∧
        (∀ n, C n =ᵐ[aER] f n) ∧
        U =ᵐ[volume.restrict K] (fun z => u (P z)) ∧
        (∀ i, D i =ᵐ[volume.restrict K] fun z =>
          ∑ j : Fin 2, (fderiv ℝ P z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j * d j (P z)) ∧
        Tendsto A atTop (𝓝 U) ∧ (∀ i, Tendsto (fun n => B n i) atTop (𝓝 (D i))) ∧
        Tendsto C atTop (𝓝 b) := by
  obtain ⟨R, hR, apj⟩ := fJG
  refine ⟨R, hR, ?_⟩
  intro p hp u d b htrace
  obtain ⟨_hleft, _hcap, _hreg, C, hC, hdom⟩ := apj p hp
  let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  have hK : IsCompact K := (isCompact_closedBall (0 : aW) R).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  let P := aoX p
  have hP := bWn p
  let T : Lp ℝ 2 (volume.restrict n7) →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
    bg2.b98 P hP.continuous.measurable.aemeasurable hC hdom
  have hT (v : Lp ℝ 2 (volume.restrict n7)) :
      T v =ᵐ[volume.restrict K] fun z => v (P z) :=
    bg2.c9E _ _ _ _ v
  have hpull {f g : aW → ℝ} (hfg : f =ᵐ[volume.restrict n7] g) :
      (fun z => f (P z)) =ᵐ[volume.restrict K] fun z => g (P z) :=
    ae_of_ae_map hP.continuous.measurable.aemeasurable
      (ae_mono hdom (Measure.ae_smul_measure hfg C))
  obtain ⟨Q, hQ⟩ := t5f K hK P (hP.of_le (by simp)) T hT
  obtain ⟨f, A, B, t5h, hf, hA, hB, t5i, a0q, a7x, fdT⟩ :=
    js2 htrace
  refine ⟨f, fun n => T (A n), fun n i => Q i (B n), t5h,
    T u, fun i => Q i d, hf, ?_, ?_, t5i, hT u, fun i => hQ i d,
      (T.continuous.tendsto u).comp a0q, ?_, fdT⟩
  · intro n
    exact (hT (A n)).trans (hpull (hA n))
  · intro n i
    filter_upwards [hQ i (B n), hpull (hB n 0), hpull (hB n 1)] with z hz h0 h1
    rw [hz, t5g (f n) ((hf n).of_le (by simp)) P (hP.of_le (by simp)) z i]
    simp only [Fin.sum_univ_two, h0, h1]
  · intro i
    exact ((Q i).continuous.tendsto d).comp (tendsto_pi_nhds.mpr a7x)
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
open bOV bIl bFo
  fJD fJC
private theorem t5B
    (u : ahl 2) (d : Fin 2 → ahl 2) (c : ℝ) (θ : 𝓢(aW, ℝ))
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single i 1))) :
    ∃ (w : ahl 2) (dw : Fin 2 → ahl 2),
      (∀ᵐ z ∂volume, w z = u z - c * θ z) ∧
      (∀ i, ∀ᵐ z ∂volume,
        dw i z = d i z - c * fderiv ℝ θ z (EuclideanSpace.single i 1)) ∧
      (∀ i (φ : 𝓢(aW, ℝ)),
        ⟪dw i, φ.toLp 2 volume⟫_ℝ =
          -(∫ z, w z * fderiv ℝ φ z (EuclideanSpace.single i 1))) ∧
      ‖w‖ ≤ ‖u‖ + |c| * ‖θ.toLp 2 volume‖ ∧
      (∀ i, ‖dw i‖ ≤ ‖d i‖ + |c| *
        ‖(∂_{EuclideanSpace.single i (1 : ℝ)} θ).toLp 2 volume‖) := by
  let w := u - c • θ.toLp 2 volume
  let dw := fun i : Fin 2 => d i - c • (∂_{EuclideanSpace.single i (1 : ℝ)} θ).toLp 2 volume
  have t5C (i : Fin 2) : a2R (θ.toLp 2 volume)
      ((∂_{EuclideanSpace.single i (1 : ℝ)} θ).toLp 2 volume)
      (EuclideanSpace.single i 1) := by
    intro φ
    rw [bLz, bLz]
    have hleft : (∫ z, (∂_{EuclideanSpace.single i (1 : ℝ)} θ).toLp 2 volume z * φ z) =
        ∫ z, fderiv ℝ θ z (EuclideanSpace.single i 1) * φ z := by
      apply integral_congr_ae
      filter_upwards [(∂_{EuclideanSpace.single i (1 : ℝ)} θ).coeFn_toLp 2 volume]
        with z hz
      rw [hz]
      rfl
    have hright : (∫ z, θ.toLp 2 volume z * (∂_{EuclideanSpace.single i (1 : ℝ)} φ) z) =
        ∫ z, θ z * fderiv ℝ φ z (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [θ.coeFn_toLp 2 volume] with z hz
      rw [hz]
      rfl
    rw [hleft, hright]
    have hh := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left θ φ
      (EuclideanSpace.single i (1 : ℝ)) (μ := volume)
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hh
    linarith only [hh]
  refine ⟨w, dw, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub u (c • θ.toLp 2 volume),
      Lp.coeFn_smul c (θ.toLp 2 volume), θ.coeFn_toLp 2 volume] with z hz hs hθ
    rw [hz, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, hθ]
  · intro i
    filter_upwards [Lp.coeFn_sub (d i)
      (c • (∂_{EuclideanSpace.single i (1 : ℝ)} θ).toLp 2 volume),
      Lp.coeFn_smul c ((∂_{EuclideanSpace.single i (1 : ℝ)} θ).toLp 2 volume),
      (∂_{EuclideanSpace.single i (1 : ℝ)} θ).coeFn_toLp 2 volume]
      with z hz hs hθ
    rw [hz, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, hθ]
    rfl
  · intro i φ
    have hh : a2R w (dw i) (EuclideanSpace.single i 1) := by
      intro ψ
      have huψ := k5o u (d i)
        (EuclideanSpace.single i 1) (hw i) ψ
      have hθψ := t5C i ψ
      simp only [w, dw, inner_sub_left, real_inner_smul_left]
      rw [huψ, hθψ]
      ring
    simpa only [bLz, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hh φ
  · exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
  · intro i
    exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
private theorem t5E
    (d dw : Fin 2 → ahl 2) (f : aW → ℝ) {U : Set aW}
    (hU : IsOpen U) (hd : ∀ i, d i =ᵐ[volume.restrict U] dw i)
    (heq : ∀ φ : 𝓢(aW, ℝ), Qs φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f z * φ z)) :
    ∀ φ : 𝓢(aW, ℝ), Qs φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪dw i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f z * φ z) := by
  intro φ hc hs
  rw [← heq φ hc hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [bLz, bLz]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mp (hd i)] with z hz
  by_cases hzU : z ∈ U
  · rw [hz hzU]
  · have hzero : (∂_{EuclideanSpace.single i (1 : ℝ)} φ) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hzU (hs
        (SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single i 1) φ h)))
    rw [hzero, mul_zero, mul_zero]
private theorem t5F {N : ℕ} {b ρ : ℝ}
    (hb : 1 < b) (hρ : 0 < ρ) :
    ∃ K ≥ 0, ∀ (d : Fin N → Fin 2 → ahl 2) (x : aW)
      (U : Set aW), Qu U → closedBall x ρ ⊆ U →
      IntegrableOn (fun z => ‖z - x‖ ^ (-b) *
        (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)) U →
      Integrable (fun z => ‖z - x‖ ^ (-b) *
        (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)) ∧
      (∫ z, ‖z - x‖ ^ (-b) * (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)) ≤
        (∫ z in U, ‖z - x‖ ^ (-b) * (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)) +
        (∑ j : Fin N, ∑ i : Fin 2, (K + ‖d j i‖ ^ 2)) := by
  obtain ⟨K, hK, htail⟩ := t3q hb hρ
  refine ⟨K, hK, ?_⟩
  intro d x U hU hball hlocal
  let T := (closedBall x ρ)ᶜ
  let G := fun z => ‖z - x‖ ^ (-b) * (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)
  have hti : IntegrableOn G T := by
    simp_rw [G, Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun i _ => (htail x (d j i)).1
  have htc : Uᶜ ⊆ T := compl_subset_compl.mpr hball
  have ahv : Integrable G := by
    have hi := integrableOn_union.mpr ⟨hlocal, hti.mono_set htc⟩
    simpa only [union_compl_self, integrableOn_univ] using hi
  refine ⟨ahv, ?_⟩
  rw [← integral_add_compl hU ahv]
  apply add_le_add le_rfl
  calc
    (∫ z in Uᶜ, G z) ≤ ∫ z in T, G z :=
      setIntegral_mono_set hti (ae_of_all _ fun z => by dsimp only [G]; positivity)
        htc.eventuallyLE
    _ = ∑ j : Fin N, ∑ i : Fin 2,
        ∫ z in T, ‖z - x‖ ^ (-b) * |d j i z| := by
      simp_rw [G, Finset.mul_sum]
      rw [integral_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun i _ => (htail x (d j i)).1]
      apply Finset.sum_congr rfl
      intro j _
      exact integral_finsetSum _ fun i _ => (htail x (d j i)).1
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => (htail x (d j i)).2
set_option maxHeartbeats 1600000 in
theorem t5G {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f : Fin N → aW → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set aW} (hU : IsOpen U)
    (aaj : ∀ j i (φ : 𝓢(aW, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(aW, ℝ)), Qs φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    (θ : 𝓢(aW, ℝ)) (hθ : ∀ z ∈ U, θ z = 1 ∧ fderiv ℝ θ z = 0)
    {B C H α β ρ : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hρ : 0 < ρ) (hb : 1 < α + 1 - β)
    (hbound : ∀ j, ∀ᵐ z ∂volume, ‖u j z‖ ≤ B)
    (χ : 𝓢(aW, ℝ)) (hc : Qs χ) (hs : tsupport χ ⊆ U)
    (hχ : ∀ z, |χ z| ≤ 1) :
    ∃ K ≥ 0, ∀ (x : aW) (c : Fin N → ℝ),
      (∀ j, |c j| ≤ C) → closedBall x ρ ⊆ U →
      (∀ᵐ z ∂volume, z ∈ U →
        |∑ j : Fin N, f j z * (u j z - c j)| ≤
          (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) / 2) →
      (∀ j, ∀ᵐ z ∂volume, z ∈ U → |u j z - c j| ≤ H * ‖z - x‖ ^ β) →
      (∀ z, ‖z - x‖ < ρ → ∀ i : Fin 2,
        fderiv ℝ χ z (EuclideanSpace.single i 1) = 0) →
      IntegrableOn (fun z => ‖z - x‖ ^ (-(α + 1 - β)) *
        (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)) U →
      Integrable (fun z => χ z ^ 2 * ‖z - x‖ ^ (-α) *
        (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) ∧
      (∫ z, χ z ^ 2 * ‖z - x‖ ^ (-α) *
        (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) ≤
        K + 4 * α * H * ∫ z in U, ‖z - x‖ ^ (-(α + 1 - β)) *
          (∑ j : Fin N, ∑ i : Fin 2, |d j i z|) := by
  classical
  obtain ⟨K0, hK0, ahv⟩ := t5F (N := N) hb hρ
  let W := fun j : Fin N => ‖u j‖ + C * ‖θ.toLp 2 volume‖
  let D := fun j i => ‖d j i‖ + C *
    ‖(∂_{EuclideanSpace.single i (1 : ℝ)} θ).toLp 2 volume‖
  let S := ∑ j : Fin N, ∑ i : Fin 2,
    (‖axn (∂_{EuclideanSpace.single i (1 : ℝ)} χ)‖ * W j) ^ 2
  let T := ∑ j : Fin N, ∑ i : Fin 2, (K0 + D j i ^ 2)
  let K := 16 * ρ ^ (-α) * S + 4 * α * H * T
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg hK0 (sq_nonneg _)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro x c hcC hball cQ aru hflat hJ
  choose w dw hwv hdv hwg hwn hdn using
    fun j => t5B (u j) (d j) (c j) θ (aaj j)
  have hwU : ∀ᵐ z ∂volume, z ∈ U → ∀ j, w j z = u j z - c j := by
    filter_upwards [ae_all_iff.mpr hwv] with z hz hzU j
    rw [hz j, (hθ z hzU).1, mul_one]
  have hdU : ∀ᵐ z ∂volume, z ∈ U → ∀ j i, dw j i z = d j i z := by
    filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hdv j))] with z hz hzU j i
    rw [hz j i, (hθ z hzU).2, zero_apply, mul_zero, sub_zero]
  have czL (j : Fin N) (i : Fin 2) : d j i =ᵐ[volume.restrict U] dw j i := by
    apply (ae_restrict_iff' hU.measurableSet).mpr
    filter_upwards [hdU] with z hz hzU
    exact (hz hzU j i).symm
  have a8M (j : Fin N) : ∀ᵐ z ∂volume,
      ‖w j z‖ ≤ B + C * SchwartzMap.seminorm ℝ 0 0 θ := by
    filter_upwards [hwv j, hbound j] with z hz hu
    rw [hz]
    calc
      ‖u j z - c j * θ z‖ ≤ ‖u j z‖ + |c j| * ‖θ z‖ := by
        simpa only [norm_mul, Real.norm_eq_abs] using norm_sub_le (u j z) (c j * θ z)
      _ ≤ _ := add_le_add hu (mul_le_mul (hcC j) (θ.norm_le_seminorm ℝ z)
        (norm_nonneg _) hC)
  have biW : ∀ᵐ z ∂volume, z ∈ U →
      |∑ j : Fin N, f j z * w j z| ≤
        (∑ j : Fin N, ∑ i : Fin 2, (dw j i z) ^ 2) / 2 := by
    filter_upwards [hwU, hdU, cQ] with z hwz hdz hsz hzU
    simpa only [hwz hzU, hdz hzU] using hsz hzU
  have t5H (j : Fin N) : ∀ᵐ z ∂volume, z ∈ U →
      |w j z| ≤ H * ‖z - x‖ ^ β := by
    filter_upwards [hwU, aru j] with z hwz hz hzU
    simpa only [hwz hzU j] using hz hzU
  have dPC : IntegrableOn (fun z => ‖z - x‖ ^ (-(α + 1 - β)) *
      (∑ j : Fin N, ∑ i : Fin 2, |dw j i z|)) U := by
    apply hJ.congr
    filter_upwards [ae_restrict_mem hU.measurableSet, hdU.filter_mono ae_restrict_le]
      with z hzU hdz
    simp only [hdz hzU]
  obtain ⟨t5I, c7I⟩ := ahv dw x U hU.measurableSet hball dPC
  have dmh : (∫ z in U, ‖z - x‖ ^ (-(α + 1 - β)) *
      (∑ j : Fin N, ∑ i : Fin 2, |dw j i z|)) =
        ∫ z in U, ‖z - x‖ ^ (-(α + 1 - β)) *
          (∑ j : Fin N, ∑ i : Fin 2, |d j i z|) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet, hdU.filter_mono ae_restrict_le]
      with z hzU hdz
    simp only [hdz hzU]
  have dMr (j : Fin N) : ‖w j‖ ≤ W j :=
    (hwn j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcC j) (norm_nonneg _)))
  have hdnorm (j : Fin N) (i : Fin 2) : ‖dw j i‖ ≤ D j i :=
    (hdn j i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcC j) (norm_nonneg _)))
  have t5J : (∫ z, ‖z - x‖ ^ (-(α + 1 - β)) *
      (∑ j : Fin N, ∑ i : Fin 2, |dw j i z|)) ≤
        (∫ z in U, ‖z - x‖ ^ (-(α + 1 - β)) *
          (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)) + T := by
    rw [dmh] at c7I
    exact c7I.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => add_le_add le_rfl
        (pow_le_pow_left₀ (norm_nonneg _) (hdnorm j i) 2)))
  have cYx : (∑ j : Fin N, ∑ i : Fin 2,
      ‖axn (∂_{EuclideanSpace.single i (1 : ℝ)} χ) (w j)‖ ^ 2) ≤ S := by
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((axn _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (dMr j) (norm_nonneg _))
  obtain ⟨hEi, hEb⟩ := t2Z w dw f hf hU hwg
    (fun j => t5E (d j) (dw j) (f j) hU (czL j) (heq j))
    a8M biW x hH hα hρ t5H χ hc hs hχ hflat t5I
  have cO9 : (fun z => χ z ^ 2 * ‖z - x‖ ^ (-α) *
      (∑ j : Fin N, ∑ i : Fin 2, (dw j i z) ^ 2)) =ᵐ[volume]
        (fun z => χ z ^ 2 * ‖z - x‖ ^ (-α) *
          (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) := by
    filter_upwards [hdU] with z hz
    by_cases hzU : z ∈ U
    · simp only [hz hzU]
    · have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzU (hs h))
      simp only [hzero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
  refine ⟨hEi.congr cO9, ?_⟩
  rw [← integral_congr_ae cO9]
  refine hEb.trans ?_
  have hprod := add_le_add
    (mul_le_mul_of_nonneg_left cYx (by positivity : 0 ≤ 16 * ρ ^ (-α)))
    (mul_le_mul_of_nonneg_left t5J (by positivity : 0 ≤ 4 * α * H))
  exact hprod.trans_eq (by dsimp only [K]; ring)
end PoincareMT.avb
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.aLT
def csx {N : ℕ} (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (X : aW → Qa ℝ (Fin N))
    (A : Fin 2 → aW → Qa ℝ (Fin N)) (z : aW) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, g.inner (X z) (A i z) (A i z)
set_option maxHeartbeats 1800000 in
theorem tXa {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {N : ℕ} {e : M → Qa ℝ (Fin N)} (he : Function.Injective e)
    {U : Set aW} (g : RiemannianMetric 3 M) (F : atO e U)
    (hmin : czI g F) (x : aW) {R : ℝ} (hR : 0 < R)
    (hDU : closedBall x (2 * R) ⊆ U)
    (X : atO (fun y : Qa ℝ (Fin 3) => y) (ball x (8 * R)))
    (ψ : Qa ℝ (Fin 3) → M)
    (B : Qa ℝ (Fin 3) → Qa ℝ (Fin N))
    (hB : Qg ℝ 1 B) (CB : NNReal) (hCB : ∀ y, ‖fderiv ℝ B y‖ ≤ (CB : ℝ))
    (a : Qa ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε)
    (hX : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)))
    (hBψ : ∀ y ∈ ball a ε, e (ψ y) = B y)
    (hvalue : (fun z => B (X.value z)) =ᵐ[volume.restrict (ball x (8 * R))]
      fun z => e (F.value z))
    (aaL : ∀ i, (fun z => fderiv ℝ B (X.value z) (X.derivative i z))
      =ᵐ[volume.restrict (ball x (8 * R))] F.derivative i)
    (gE : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (d7 : ∀ y ∈ ball a ε, ∀ v w : Qa ℝ (Fin 3),
      aTv g e (ψ y) (fderiv ℝ B y v) (fderiv ℝ B y w) = gE.inner y v w)
    (V : Qa ℝ (Fin 3) → Qa ℝ (Fin 3))
    (hV : Qg ℝ 1 V) (CV : NNReal) (hCV : ∀ y, ‖fderiv ℝ V y‖ ≤ (CV : ℝ))
    (φ : 𝓢(aW, ℝ)) (hc : Qs φ) (hs : tsupport φ ⊆ ball x R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      (∫ z in closedBall x (2 * R), csx gE X.value X.derivative z) ≤
        ∫ z in closedBall x (2 * R), csx gE
          (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z := by
  obtain ⟨δ0, hδ0, hcomp⟩ := tWC F x hR hDU X ψ B hB CB hCB
    a hε hX hBψ hvalue aaL V hV CV hCV φ hc hs
  obtain ⟨δ1, hδ1, w7⟩ := k3m X.value V hV.continuous φ hc a hε hX
  have h28 : closedBall x (2 * R) ⊆ ball x (8 * R) := closedBall_subset_ball (by linarith)
  have h5s (z : aW) (hz : z ∈ ball x (8 * R)) : X.value z ∈ ball a ε :=
    ball_subset_ball (by linarith) (hX hz)
  have hold : (∫ z in closedBall x (2 * R), axJ g e F.value F.derivative z) =
      ∫ z in closedBall x (2 * R), csx gE X.value X.derivative z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h28 hvalue,
      ae_all_iff.mpr (fun i => ae_restrict_of_ae_restrict_of_subset h28 (aaL i)),
      ae_restrict_mem measurableSet_closedBall] with z hv hd hz
    have hq : F.value z = ψ (X.value z) :=
      he (hv.symm.trans (hBψ _ (h5s z (h28 hz))).symm)
    simp only [axJ, csx, hq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← hd i]
    exact d7 _ (h5s z (h28 hz)) _ _
  refine ⟨min δ0 δ1, lt_min hδ0 hδ1, ?_⟩
  intro t ht
  obtain ⟨H, hin, hout⟩ := hcomp t (lt_of_lt_of_le ht (min_le_left _ _))
  have hext : H.value =ᵐ[volume.restrict (closedBall x (2 * R))ᶜ] F.value :=
    (ae_restrict_mem measurableSet_closedBall.compl).mono (fun z hz => (hout z hz).1)
  have hm := hmin x (2 * R) (by positivity) hDU H
    (ae_restrict_of_ae_restrict_of_subset (sdiff_subset_compl U (closedBall x (2 * R))) hext)
  have hnew : (∫ z in closedBall x (2 * R), axJ g e H.value H.derivative z) =
      ∫ z in closedBall x (2 * R), csx gE
        (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro z hz
    simp only [axJ, csx, (hin z hz).1, (hin z hz).2]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact d7 _ (w7 t (lt_of_lt_of_le ht (min_le_right _ _)) (h28 hz)) _ _
  rwa [hold, hnew] at hm
end PoincareMT.aLT
end
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.awE
set_option maxHeartbeats 1600000 in
theorem tWZ {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {N : ℕ} (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qm (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qn (univ : Set M))
    {γ : q9 → M} (hγ : Qf γ) (F : awE e γ)
    (a b c : q9) (hmin : F.eqo g a b c) :
    czI g F.bb7 := by
  classical
  intro x R hR hRU G hmatch
  let Z := closedBall x R
  have hZ : Qn Z := isCompact_closedBall x R
  have hZD : Z ⊆ n7 := hRU.trans ball_subset_closedBall
  have alh (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N) :
      (∫ z in Z, (G.derivative i z j - F.derivative i z j) * test z +
        (e (G.value z) j - e (F.value z) j) *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 :=
    aLT.oou isOpen_ball F.bb7 G x hR.le hRU hmatch test i j
  obtain ⟨H, apA, lU, abY, aKL⟩ :=
    F.k30 he.continuous hγ hZ hZD G.value G.derivative
      (G.bmw Z hZ hRU) (fun i => G.a0B i Z hZ hRU)
      F.parameter F.cZG (fun test i j => by
        rw [alh test i j]
        simp only [sub_self, zero_mul, integral_zero])
  have tYy : H.Normalized a b c := by
    simpa only [Normalized, apA] using hmin.1
  have mK := hmin.2 H tYy
  let original := axJ g e F.value (fun i z => F.derivative i z)
  let replacement := axJ g e G.value G.derivative
  let global := axJ g e H.value (fun i z => H.derivative i z)
  have bzV : IntegrableOn original n7 := F.boa g he hinj hemb compact
  have bOM : IntegrableOn replacement Z := G.boa g he hinj hemb compact Z hZ hRU
  have aqP : global =ᵐ[volume.restrict n7] Z.piecewise replacement original := by
    filter_upwards [ae_all_iff.mpr aKL] with z hz
    by_cases hm : z ∈ Z
    · have hD (i : Fin 2) : H.derivative i z = G.derivative i z := by
        simpa only [piecewise_eq_of_mem Z _ _ hm] using hz i
      simp only [global, replacement, axJ, lU z hm, hD,
        piecewise_eq_of_mem Z _ _ hm]
    · have hD (i : Fin 2) : H.derivative i z = F.derivative i z := by
        simpa only [piecewise_eq_of_notMem Z _ _ hm] using hz i
      simp only [global, original, axJ, abY z hm, hD,
        piecewise_eq_of_notMem Z _ _ hm]
  have hsplit : (∫ z in n7, global z) =
      (∫ z in Z, replacement z) + (∫ z in n7, original z) - ∫ z in Z, original z := by
    rw [integral_congr_ae aqP]
    have hh := integral_piecewise (μ := volume.restrict n7) hZ.measurableSet
      (bOM.restrict (t := n7)) (bzV.integrableOn (s := Zᶜ))
    rw [Measure.restrict_restrict_of_subset hZD, Measure.restrict_restrict hZ.measurableSet.compl,
      inter_comm Zᶜ n7, ← Set.sdiff_eq n7 Z,
      setIntegral_sdiff hZ.measurableSet bzV hZD] at hh
    rw [hh]
    ring
  change (∫ z in n7, original z) ≤ ∫ z in n7, global z at mK
  rw [hsplit] at mK
  change (∫ z in Z, original z) ≤ ∫ z in Z, replacement z
  linarith only [mK]
end PoincareMT.awE
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT.aLT
variable {N : ℕ}
def caf (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (k : Fin N) (x : Qa ℝ (Fin N)) : Qa ℝ (Fin N) :=
  (g.jd x).inverse (EuclideanSpace.proj k)
theorem ool (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (k : Fin N) : Qg ℝ ∞ (caf g k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hi : (g.jd x).IsInvertible := g.akx x
  exact (hi.contDiffAt_map_inverse.comp x (g.afL x)).clm_apply
    contDiffAt_const
theorem k3V (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (k : Fin N) (x a : Qa ℝ (Fin N)) :
    g.inner x (caf g k x) a = a k := by
  exact congrArg (fun L => L a)
    ((g.akx x).self_apply_inverse (EuclideanSpace.proj k))
private theorem tX7
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (k : Fin N) (x a u : Qa ℝ (Fin N)) :
    fderiv ℝ g.jd x u (caf g k x) a +
      g.inner x (fderiv ℝ (caf g k) x u) a = 0 := by
  have hG := (g.afL x).differentiableAt (by simp)
  have hV := (ool g k).differentiable (by simp) x
  have hd := ((hG.hasFDerivAt.clm_apply hV.hasFDerivAt).clm_apply (hasFDerivAt_const a x)).fderiv
  have heq : (fun y => g.jd y (caf g k y) a) = fun _ => a k := by
    funext y
    exact k3V g k y a
  rw [heq, fderiv_const_apply] at hd
  have h := congrArg (fun L => L u) hd
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    add_apply, ContinuousLinearMap.comp_apply, zero_apply] at h
  change 0 = g.inner x (fderiv ℝ (caf g k) x u) a +
    fderiv ℝ g.jd x u (caf g k x) a at h
  linarith only [h]
theorem tX8
    {g : RiemannianMetric N (Qa ℝ (Fin N))} (D : aO g)
    (k : Fin N) (x a : Qa ℝ (Fin N)) (α β : ℝ) :
    (1 / 2 : ℝ) * fderiv ℝ g.jd x (α • caf g k x) a a +
      g.inner x (α • fderiv ℝ (caf g k) x a + β • caf g k x) a =
        β * a k - α * (ak2.ajw D x a a) k := by
  have hder := tX7 g k x a a
  have lV := ak2.fC2 D x a (caf g k x) a
  have hswap := ak2.fC2 D x (caf g k x) a a
  rw [k3V] at lV
  rw [g.symm x a, ak2.e85 D x (caf g k x) a] at hswap
  have hbase : g.inner x (fderiv ℝ (caf g k) x a) a +
      (1 / 2 : ℝ) * fderiv ℝ g.jd x (caf g k x) a a =
        -(ak2.ajw D x a a) k := by
    linarith only [hder, lV, hswap]
  simp only [map_smul, smul_apply, map_add, add_apply, smul_eq_mul, k3V]
  linear_combination α * hbase
end PoincareMT.aLT
end
end
section
set_option maxSynthPendingDepth 5
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT.aLT
private theorem cOT {E F : Type*} [Qq E] [Qv ℝ E]
    [Qq F] [Qv ℝ F] {μ : Measure aW}
    {A : aW → E →L[ℝ] F} {v : aW → E}
    (hA : AEStronglyMeasurable A μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun z => A z (v z)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk hv)
private theorem tYz {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (x w a b : Qa ℝ (Fin N)) (t : ℝ) :
    Qj (fun s : ℝ => (1 / 2 : ℝ) *
      g.inner (x + s • w) (a + s • b) (a + s • b))
      ((1 / 2 : ℝ) * fderiv ℝ g.jd (x + t • w) w
        (a + t • b) (a + t • b) + g.inner (x + t • w) b (a + t • b)) t := by
  have hx : Qj (fun s : ℝ => x + s • w) w t := by
    simpa +instances only [Pi.add_apply, id_eq, zero_add, one_smul] using!
      (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const w)
  have ha : Qj (fun s : ℝ => a + s • b) b t := by
    simpa +instances only [Pi.add_apply, id_eq, zero_add, one_smul] using!
      (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const b)
  have hG := ((g.afL (x + t • w)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hx
  convert! (((hG.clm_apply ha).clm_apply ha).const_mul (1 / 2 : ℝ)) using 1
  simp only [add_apply]
  change (1 / 2 : ℝ) * fderiv ℝ g.jd (x + t • w) w
      (a + t • b) (a + t • b) + g.inner (x + t • w) b (a + t • b) =
    (1 / 2 : ℝ) * (fderiv ℝ g.jd (x + t • w) w
      (a + t • b) (a + t • b) + g.inner (x + t • w) b (a + t • b) +
      g.inner (x + t • w) (a + t • b) b)
  rw [g.symm (x + t • w) (a + t • b) b]
  ring
private theorem tYA {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (y w a b : Qa ℝ (Fin N)) {C D L t : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hG : ‖g.jd y‖ ≤ C)
    (hDG : ‖fderiv ℝ g.jd y‖ ≤ D)
    (hw : ‖w‖ ≤ L) (ht : |t| ≤ 1) :
    ‖(1 / 2 : ℝ) * fderiv ℝ g.jd y w (a + t • b) (a + t • b) +
      g.inner y b (a + t • b)‖ ≤ (D * L + 2 * C) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hp : ‖a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have ae0C : ‖fderiv ℝ g.jd y w‖ ≤ D * L :=
    ((fderiv ℝ g.jd y).le_opNorm w).trans
      (mul_le_mul hDG hw (norm_nonneg _) hD)
  have fO : ‖fderiv ℝ g.jd y w (a + t • b) (a + t • b)‖ ≤
      D * L * (‖a‖ + ‖b‖) ^ 2 := by
    refine ((fderiv ℝ g.jd y w).le_opNorm₂ _ _).trans ?_
    calc
      _ ≤ (D * L) * (‖a‖ + ‖b‖) * (‖a‖ + ‖b‖) := by gcongr
      _ = _ := by ring
  have kJ : ‖g.inner y b (a + t • b)‖ ≤ C * ‖b‖ * (‖a‖ + ‖b‖) := by
    exact (g.jd y |>.le_opNorm₂ b (a + t • b)).trans (by gcongr)
  have hn := (norm_add_le ((1 / 2 : ℝ) *
    fderiv ℝ g.jd y w (a + t • b) (a + t • b))
    (g.inner y b (a + t • b))).trans (add_le_add
      (by simpa only [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        using mul_le_mul_of_nonneg_left fO (by norm_num : (0 : ℝ) ≤ 1 / 2)) kJ)
  have hs : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hb : ‖b‖ * (‖a‖ + ‖b‖) ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  nlinarith only [hn, mul_le_mul_of_nonneg_left hs (mul_nonneg hD hL),
    mul_le_mul_of_nonneg_left hb hC]
set_option maxHeartbeats 1800000 in
theorem tYB {N : ℕ} {μ : Measure aW}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (X W A Z : aW → Qa ℝ (Fin N))
    (hX : AEStronglyMeasurable X μ) (hW : AEStronglyMeasurable W μ)
    (hA : MemLp A 2 μ) (hZ : MemLp Z 2 μ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hWb : ∀ᵐ z ∂μ, ‖W z‖ ≤ L)
    (K : Set (Qa ℝ (Fin N))) (hK : Qn K)
    (hcap : ∀ᵐ z ∂μ, ∀ t : ℝ, |t| < r → X z + t • W z ∈ K) :
    Integrable (fun z => (1 / 2 : ℝ) * fderiv ℝ g.jd (X z) (W z)
      (A z) (A z) + g.inner (X z) (Z z) (A z)) μ ∧
      Qj (fun t : ℝ => ∫ z, (1 / 2 : ℝ) *
        g.inner (X z + t • W z) (A z + t • Z z) (A z + t • Z z) ∂μ)
        (∫ z, (1 / 2 : ℝ) * fderiv ℝ g.jd (X z) (W z)
          (A z) (A z) + g.inner (X z) (Z z) (A z) ∂μ) 0 := by
  have hG : Qg ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
    (f := g.jd) hG.continuous.continuousOn
  obtain ⟨D0, hD0⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ g.jd)
    (hG.continuous_fderiv (by simp)).continuousOn
  let C := max C0 0
  let D := max D0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hD : 0 ≤ D := le_max_right _ _
  let F := fun (t : ℝ) (z : aW) => (1 / 2 : ℝ) *
    g.jd (X z + t • W z) (A z + t • Z z) (A z + t • Z z)
  let F' := fun (t : ℝ) (z : aW) => (1 / 2 : ℝ) * fderiv ℝ g.jd
    (X z + t • W z) (W z) (A z + t • Z z) (A z + t • Z z) +
      g.jd (X z + t • W z) (Z z) (A z + t • Z z)
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    have hY := hX.add (hW.const_smul t)
    have hP := hA.1.add (hZ.1.const_smul t)
    exact (cOT (cOT
      (hG.continuous.comp_aestronglyMeasurable hY) hP) hP).const_mul (1 / 2 : ℝ)
  have hm' : AEStronglyMeasurable (F' 0) μ := by
    have fO := cOT (cOT (cOT
      ((hG.continuous_fderiv (by simp)).comp_aestronglyMeasurable hX) hW) hA.1) hA.1
    have kJ := cOT (cOT
      (hG.continuous.comp_aestronglyMeasurable hX) hZ.1) hA.1
    simpa +instances only [F', zero_smul, add_zero, Pi.add_apply] using!
      (fO.const_mul (1 / 2 : ℝ)).add kJ
  have c7T := (memLp_two_iff_integrable_sq_norm hA.1).mp hA
  have tYC := (memLp_two_iff_integrable_sq_norm hZ.1).mp hZ
  have hF0 : Integrable (F 0) μ := by
    apply (c7T.const_mul ((1 / 2 : ℝ) * C)).mono' (hm 0)
    filter_upwards [hcap] with z hz
    have hzK : X z ∈ K := by simpa using hz 0 (by simpa using hr)
    have hbound : ‖g.jd (X z)‖ ≤ C :=
      (hC0 (X z) hzK).trans (le_max_left _ _)
    have hn := (g.jd (X z)).le_opNorm₂ (A z) (A z)
    calc
      ‖F 0 z‖ = (1 / 2 : ℝ) * ‖g.jd (X z) (A z) (A z)‖ := by
        simp [F, norm_mul]
      _ ≤ (1 / 2 : ℝ) * (C * ‖A z‖ * ‖A z‖) :=
        mul_le_mul_of_nonneg_left (hn.trans (by gcongr)) (by norm_num)
      _ = _ := by ring
  let S : Set ℝ := {t | |t| < min r 1}
  have hS : S ∈ 𝓝 (0 : ℝ) := by
    apply (isOpen_lt continuous_abs continuous_const).mem_nhds
    change |(0 : ℝ)| < min r 1
    simpa only [abs_zero] using lt_min hr zero_lt_one
  obtain ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun z => (D * L + 2 * C) * (‖A z‖ ^ 2 + ‖Z z‖ ^ 2))
    hS (Eventually.of_forall hm) hF0 hm'
    (by
      filter_upwards [hcap, hWb] with z hz hw
      intro t ht
      have hzK := hz t (lt_of_lt_of_le ht (min_le_left _ _))
      exact tYA g _ _ _ _ hC hD hL
        ((hC0 _ hzK).trans (le_max_left _ _)) ((hD0 _ hzK).trans (le_max_left _ _))
        hw (le_trans ht.le (min_le_right _ _)))
    ((c7T.add tYC).const_mul (D * L + 2 * C))
    (ae_of_all _ fun z t _ => tYz g (X z) (W z) (A z) (Z z) t)
  simp only [F', zero_smul, add_zero] at hi hd
  simpa +instances only [F, RiemannianMetric.jd] using! And.intro hi hd
end PoincareMT.aLT
end
section
open Set Metric Filter MeasureTheory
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
theorem tXr {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (hU : IsOpen U) (x : aW)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (hRU : closedBall x R ⊆ U) (j : Fin N) :
    ∀ᵐ r ∂volume.restrict (Icc ε R),
      MemLp (fun t => -r * Real.sin t * F.derivative 0 (ad2 x (r, t)) j +
        r * Real.cos t * F.derivative 1 (ad2 x (r, t)) j) 2
          (volume.restrict (Icc (-Real.pi) Real.pi)) ∧
      ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v (-Real.pi) Real.pi ∧
        (v =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
          fun t => e (F.value (ad2 x (r, t))) j) ∧
        v (-Real.pi) = v Real.pi ∧
        ∀ s ∈ Icc (-Real.pi) Real.pi, ∀ t ∈ Icc (-Real.pi) Real.pi,
          v t - v s = ∫ θ in s..t,
            -r * Real.sin θ * F.derivative 0 (ad2 x (r, θ)) j +
              r * Real.cos θ * F.derivative 1 (ad2 x (r, θ)) j := by
  obtain ⟨θ, hc, hs, hθ⟩ := eqh hU x hR hRU
  obtain ⟨u, d, hu, hd, aaj⟩ := F.fJi j θ hc hs
  have hAC := tXs u d aaj x R hε
  filter_upwards [hAC, h5o hu x R hε,
    h5o (hd 0) x R hε, h5o (hd 1) x R hε,
    ae_restrict_mem measurableSet_Icc] with r hr hur hd0 hd1 hrange
  have agL (t : ℝ) : ad2 x (r, t) ∈ closedBall x R := by
    change dist (ad2 x (r, t)) x ≤ R
    rw [dist_eq_norm]
    simp only [ad2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hε.le.trans hrange.1), Proofs.lT.amC, mul_one]
    exact hrange.2
  have hu' : (fun t => u (ad2 x (r, t))) =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => e (F.value (ad2 x (r, t))) j := by
    filter_upwards [hur] with t ht
    rw [ht, (hθ _ (agL t)).2.1, one_mul]
  have hd' :
      (fun t => -r * Real.sin t * d 0 (ad2 x (r, t)) +
        r * Real.cos t * d 1 (ad2 x (r, t))) =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => -r * Real.sin t * F.derivative 0 (ad2 x (r, t)) j +
        r * Real.cos t * F.derivative 1 (ad2 x (r, t)) j := by
    filter_upwards [hd0, hd1] with t h0 h1
    rw [h0, h1, (hθ _ (agL t)).2.1, (hθ _ (agL t)).2.2]
    simp only [one_mul, zero_apply, zero_mul, add_zero]
  obtain ⟨hm, v, hv, hvu, hvp, hvi⟩ := hr
  refine ⟨hm.ae_eq hd', v, hv, hvu.trans hu', hvp, ?_⟩
  intro s hs t ht
  rw [hvi s hs t ht]
  apply intervalIntegral.integral_congr_ae_restrict
  exact ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hd'
end PoincareMT.atO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff Convolution SchwartzMap InnerProductSpace
namespace PoincareMT.aqW
private theorem tXW (L : aW →L[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hL : ∀ i : Fin 2, |L (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ A) :
    ‖L‖ ≤ 2 * A := by
  apply L.opNorm_le_bound (by positivity)
  intro z
  have azW : (∑ i : Fin 2, z i • EuclideanSpace.basisFun (Fin 2) ℝ i) = z :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr z
  have heq : L z = z 0 * L (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      z 1 * L (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    have h := congrArg L azW
    simpa only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul] using h.symm
  have ht (i : Fin 2) : |z i * L (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ ‖z‖ * A := by
    rw [abs_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i)
      (hL i) (abs_nonneg _) (norm_nonneg _)
  rw [heq, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (by nlinarith only [ht 0, ht 1])
theorem tXX
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    (x0 : aW) {Λ β R : ℝ} (hΛ : 0 ≤ Λ) (hβ : 0 < β) (hR : 0 < R)
    (hE : ∀ x ∈ closedBall x0 R, ∀ r ∈ Ioc 0 R,
      (∫ z in closedBall x r, ∑ i : Fin 2, (d i z) ^ 2) ≤ Λ * r ^ (2 * β)) :
    ∃ (v : aW → ℝ) (H : ℝ), 0 < H ∧ Qi v (closedBall x0 (R / 2)) ∧
      (v =ᵐ[volume.restrict (closedBall x0 (R / 2))] u) ∧
      ∀ x ∈ closedBall x0 (R / 2), ∀ y ∈ closedBall x0 (R / 2),
        |v y - v x| ≤ H * dist y x ^ β := by
  obtain ⟨v, K, hK, hv, hlim, zL⟩ :=
    tXe u d hw hΛ hβ hR hE
  obtain ⟨C, hC, hD⟩ := onI (β := β) hΛ
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
  have cQ : closedBall x0 (R / 2) ⊆ closedBall x0 R :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨v, 2 * K + 2 * C, by positivity, hv.mono cQ, ?_, ?_⟩
  · exact ae_restrict_of_ae_restrict_of_subset cQ
      (tXY hu isClosed_closedBall.measurableSet hlim)
  · intro x hx y hy
    by_cases heq : y = x
    · simp only [heq, sub_self, abs_zero, dist_self, Real.zero_rpow hβ.ne', mul_zero, le_refl]
    have hr : 0 < dist y x := dist_pos.mpr heq
    have hrR : dist y x ≤ R := by
      calc
        dist y x ≤ dist y x0 + dist x0 x := dist_triangle _ _ _
        _ ≤ R := by
          rw [dist_comm x0 x]
          have hx' : dist x x0 ≤ R / 2 := hx
          have hy' : dist y x0 ≤ R / 2 := hy
          linarith
    let r := dist y x
    have hreg : Qg ℝ ∞ (a7L u r) :=
      (h5v hr).contDiff_convolution_right
        (ContinuousLinearMap.mul ℝ ℝ) hu (eqf r)
    have hnorm (z : aW) (hz : z ∈ closedBall x0 R) :
        ‖fderiv ℝ (a7L u r) z‖ ≤ 2 * (C * r ^ (β - 1)) := by
      apply tXW _ (mul_nonneg hC.le (Real.rpow_nonneg hr.le _))
      exact (hD u d hw z r hr (hE z hz r ⟨hr, hrR⟩)).1
    have hm := (convex_closedBall x0 R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hreg.differentiable (by simp)) z) hnorm (cQ hx) (cQ hy)
    have oD : |a7L u r y - a7L u r x| ≤ 2 * C * r ^ β := by
      have hid : 2 * (C * r ^ (β - 1)) * ‖y - x‖ = 2 * C * r ^ β := by
        rw [Real.rpow_sub_one hr.ne', ← dist_eq_norm]
        change 2 * (C * (r ^ β / r)) * r = _
        field_simp [show r ≠ 0 from hr.ne']
      simpa only [Real.norm_eq_abs, hid] using hm
    have hleft : |v y - a7L u r y| ≤ K * r ^ β := by
      rw [abs_sub_comm]
      exact zL y (cQ hy) r ⟨hr, hrR⟩
    have hright := zL x (cQ hx) r ⟨hr, hrR⟩
    have adp := dist_triangle4 (v y) (a7L u r y) (a7L u r x) (v x)
    simp only [Real.dist_eq] at adp
    change |v y - v x| ≤ (2 * K + 2 * C) * r ^ β
    nlinarith only [adp, hleft, oD, hright]
end PoincareMT.aqW
end
section
open Set Metric MeasureTheory Filter
open scoped Topology SchwartzMap LineDeriv InnerProductSpace ContDiff ENNReal
namespace PoincareMT.aqW
open bOV b99 bFo
private theorem oov {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {u : ℕ → Lp ℝ 2 mu} {u0 : Lp ℝ 2 mu} (hu : Tendsto u atTop (𝓝 u0))
    {v : X → ℝ} (hv : MemLp v 2 mu) :
    Tendsto (fun n => ∫ z, u n z * v z ∂mu) atTop (𝓝 (∫ z, u0 z * v z ∂mu)) := by
  have heq (w : Lp ℝ 2 mu) : ⟪w, hv.toLp v⟫_ℝ = ∫ z, w z * v z ∂mu := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with z hz
    simp only [hz, Real.inner_apply]
  simpa only [heq] using hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hv.toLp v))
private theorem tYJ {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {u : ℕ → Lp ℝ 2 mu} {u0 : Lp ℝ 2 mu} (hu : Tendsto u atTop (𝓝 u0))
    {v : X → ℝ} (hv : MemLp v 2 mu) (S : Set X) :
    Tendsto (fun n => ∫ z in S, u n z * v z ∂mu) atTop
      (𝓝 (∫ z in S, u0 z * v z ∂mu)) := by
  let A := LpToLpRestrictCLM X ℝ ℝ mu 2 S
  have heq (w : Lp ℝ 2 mu) :
      (∫ z in S, A w z * v z ∂mu) = ∫ z in S, w z * v z ∂mu := by
    apply integral_congr_ae
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S w] with z hz
    rw [hz]
  simpa only [Function.comp_apply, heq] using
    oov ((A.continuous.tendsto u0).comp hu) (hv.restrict S)
theorem tW3 (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (aaj : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    (x : aW) {ε : ℝ} (R : ℝ) (hε : 0 < ε) :
    ∀ᵐ r ∂volume.restrict (Icc ε R),
      MemLp (fun θ => u (ad2 x (r, θ))) 2
        (volume.restrict (Icc (-Real.pi) Real.pi)) ∧
      ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
        (∫ z in closedBall x r, d i z * test z +
          u z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          r * ∫ θ in (-Real.pi)..Real.pi,
            u (ad2 x (r, θ)) * test (ad2 x (r, θ)) *
              Proofs.lT.lO θ i := by
  let mu := volume.restrict (Icc ε R)
  let nu := volume.restrict (Icc (-Real.pi) Real.pi)
  let T := eqe (E := ℝ) x R hε
  have hT (w : Lp ℝ 2 (volume : Measure aW)) :
      T w =ᵐ[mu.prod nu] fun p => w (ad2 x p) := gs2 x R hε w
  have hcomp {f g : aW → ℝ} (hfg : f =ᵐ[volume] g) :
      (fun p => f (ad2 x p)) =ᵐ[mu.prod nu] fun p => g (ad2 x p) :=
    ae_of_ae_map (csr x).measurable.aemeasurable
      (ae_mono (eL8 x hε)
        (Measure.ae_smul_measure hfg (ENNReal.ofReal ε)⁻¹))
  let eta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have jh (n : ℕ) : 0 < eta n := by dsimp only [eta]; positivity
  have aqQ : Tendsto eta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) := aW5 (jh n) u
  have hconv (w : Lp ℝ 2 (volume : Measure aW)) :=
    dzU eta jh aqQ w
  have hfu (n : ℕ) : T (bCt (jh n) u) =ᵐ[mu.prod nu]
      fun p => f n (ad2 x p) :=
    (hT _).trans (hcomp (c9H (jh n) u))
  obtain ⟨σ, hσ, sO⟩ := eL9
    ((T.continuous.tendsto u).comp (hconv u))
  have adD : ∀ᵐ r ∂mu, ∀ n,
      (fun θ => T (bCt (jh n) u) (r, θ)) =ᵐ[nu]
        fun θ => f n (ad2 x (r, θ)) :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (hfu n))
  filter_upwards [sO, adD, Measure.ae_ae_of_ae_prod (hT u),
    ae_restrict_mem measurableSet_Icc] with r hr ha hu0 hrange
  obtain ⟨hbn, hb0, eMd⟩ := hr
  have hbu : MemLp (fun θ => u (ad2 x (r, θ))) 2 nu := hb0.ae_eq hu0
  refine ⟨hbu, ?_⟩
  intro test i
  let b := EuclideanSpace.basisFun (Fin 2) ℝ i
  let k (θ : ℝ) := test (ad2 x (r, θ)) * Proofs.lT.lO θ i
  have hk : Qf k :=
    (test.continuous.comp (continuous_const.add
      (Proofs.lT.aDi.continuous.const_smul r))).mul
      (contDiff_euclidean.mp Proofs.lT.aDi i).continuous
  have tYK : MemLp k 2 nu :=
    (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mpr
      ((hk.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  let Bn (n : ℕ) := (hbn n).toLp
    (fun θ => T (bCt (jh (σ n)) u) (r, θ))
  let B0 := hb0.toLp (fun θ => T u (r, θ))
  have tYL (n : ℕ) : Bn n =ᵐ[nu] fun θ => f (σ n) (ad2 x (r, θ)) :=
    (hbn n).coeFn_toLp.trans (ha (σ n))
  have tYM : B0 =ᵐ[nu] fun θ => u (ad2 x (r, θ)) :=
    hb0.coeFn_toLp.trans hu0
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have ahM (w : Lp ℝ 2 nu) (v : ℝ → ℝ) (hv : w =ᵐ[nu] v) :
      (∫ θ, w θ * k θ ∂nu) = ∫ θ in (-Real.pi)..Real.pi,
        v θ * test (ad2 x (r, θ)) * Proofs.lT.lO θ i := by
    rw [intervalIntegral.integral_of_le hπ,
      setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    apply integral_congr_ae
    filter_upwards [hv] with θ hθ
    rw [hθ]
    exact (mul_assoc _ _ _).symm
  have fq : Tendsto (fun n => r * ∫ θ in (-Real.pi)..Real.pi,
      f (σ n) (ad2 x (r, θ)) * test (ad2 x (r, θ)) *
        Proofs.lT.lO θ i) atTop
      (𝓝 (r * ∫ θ in (-Real.pi)..Real.pi,
        u (ad2 x (r, θ)) * test (ad2 x (r, θ)) *
          Proofs.lT.lO θ i)) := by
    have h := (oov eMd tYK).const_mul r
    change Tendsto (fun n => r * ∫ θ, Bn n θ * k θ ∂nu) atTop
      (𝓝 (r * ∫ θ, B0 θ * k θ ∂nu)) at h
    simpa only [ahM _ _ (tYL _), ahM _ _ tYM] using h
  have hpair (w : Lp ℝ 2 (volume : Measure aW)) (φ : 𝓢(aW, ℝ)) :
      Tendsto (fun n => ∫ z in closedBall x r, aW5 (jh (σ n)) w z * φ z)
        atTop (𝓝 (∫ z in closedBall x r, w z * φ z)) := by
    have h := tYJ ((hconv w).comp hσ.tendsto_atTop)
      (φ.memLp 2 volume) (closedBall x r)
    apply h.congr
    intro n
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (c9H (jh (σ n)) w)] with z hz
    change bCt (jh (σ n)) w z * φ z = _
    rw [hz]
  have hleft := (hpair (d i) test).add (hpair u (∂_{b} test))
  have hsum (n : ℕ) :
      (∫ z in closedBall x r, aW5 (jh (σ n)) (d i) z * test z) +
        (∫ z in closedBall x r, aW5 (jh (σ n)) u z * (∂_{b} test) z) =
        r * ∫ θ in (-Real.pi)..Real.pi,
          f (σ n) (ad2 x (r, θ)) * test (ad2 x (r, θ)) *
            Proofs.lT.lO θ i := by
    have hm (w : Lp ℝ 2 (volume : Measure aW)) :
        MemLp (aW5 (jh (σ n)) w) 2 volume :=
      (Lp.memLp (bCt (jh (σ n)) w)).ae_eq (c9H (jh (σ n)) w)
    have h1 : IntegrableOn (fun z => aW5 (jh (σ n)) (d i) z * test z)
        (closedBall x r) := ((hm (d i)).integrable_mul (test.memLp 2 volume)).integrableOn
    have h2 : IntegrableOn (fun z => aW5 (jh (σ n)) u z * (∂_{b} test) z)
        (closedBall x r) := ((hm u).integrable_mul ((∂_{b} test).memLp 2 volume)).integrableOn
    rw [← integral_add h1 h2]
    have hg := tWJ (f (σ n))
      ((eqm (jh (σ n)) u).of_le (by simp)) test i x
      (hε.trans_le hrange.1)
    simpa only [f, b, fJn (jh (σ n)) u (d i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (aaj i),
      SchwartzMap.lineDerivOp_apply_eq_fderiv] using hg
  have heq := tendsto_nhds_unique hleft (fq.congr (fun n => (hsum n).symm))
  have h1 : IntegrableOn (fun z => d i z * test z) (closedBall x r) :=
    ((Lp.memLp (d i)).integrable_mul (test.memLp 2 volume)).integrableOn
  have h2 : IntegrableOn (fun z => u z * (∂_{b} test) z) (closedBall x r) :=
    ((Lp.memLp u).integrable_mul ((∂_{b} test).memLp 2 volume)).integrableOn
  rw [← integral_add h1 h2] at heq
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using heq
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qe (𝓡 3) ∞ M]
structure aAy (g : RiemannianMetric 3 M) (connection : aO g)
    (γ : yW (M := M)) where
  disk : aok g γ
  k20 : disk.area = als g γ
  clj : Ql (𝓡 2) (𝓡 3) ∞ disk.map (Metric.ball (0 : aW) 1)
  dmb : ∀ z ∈ Metric.ball (0 : aW) 1, ∃ c : ℝ,
    xZ g disk.map z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  harmonic : ∀ z ∈ Metric.ball (0 : aW) 1,
    b91 connection disk.map z = 0
  cQf : Ql (𝓡 2) (𝓡 3) 1 disk.map n7
  jrR : {z : aW | z ∈ n7 ∧
    mfderivWithin (𝓡 2) (𝓡 3) disk.map n7 z = 0}.Finite
end PoincareMT
end
section
noncomputable section
open Set MeasureTheory Filter Metric Complex
open scoped Topology ContDiff ENNReal
namespace PoincareMT
theorem oo8 (φ ψ : aW → aW)
    (hφ : ∀ z ∈ n7, ContDiffAt ℝ 1 φ z)
    (hψ : ∀ z ∈ n7, ContDiffAt ℝ 1 ψ z)
    (clq : MapsTo φ n7 n7)
    (cQi : MapsTo ψ n7 n7)
    (hleft : ∀ z ∈ n7, ψ (φ z) = z)
    (hright : ∀ z ∈ n7, φ (ψ z) = z) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (volume.restrict n7).map φ ≤ C • volume.restrict n7 := by
  have hs : Qu n7 := isClosed_closedBall.measurableSet
  have hmeas : AEMeasurable φ (volume.restrict n7) :=
    (show ContinuousOn φ n7 from
      fun z hz => (hφ z hz).continuousAt.continuousWithinAt).aemeasurable hs
  have hJ : Qi (fun z => |(fderiv ℝ ψ z).det|) n7 := by
    intro z hz
    exact ((ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hψ z hz).continuousAt_fderiv one_ne_zero)).abs).continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : aW) 1).bddAbove_image hJ
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, Measure.le_iff.mpr ?_⟩
  intro A hA
  have heq : φ ⁻¹' A ∩ n7 = ψ '' (A ∩ n7) := by
    ext z
    constructor
    · rintro ⟨hzA, hz⟩
      exact ⟨φ z, ⟨hzA, clq hz⟩, hleft z hz⟩
    · rintro ⟨w, ⟨hwA, hw⟩, rfl⟩
      exact ⟨by change φ (ψ w) ∈ A; rwa [hright w hw], cQi hw⟩
  rw [Measure.map_apply_of_aemeasurable hmeas hA, Measure.restrict_apply' hs, heq,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  calc
    _ ≤ ∫⁻ z in A ∩ n7, ENNReal.ofReal |(fderiv ℝ ψ z).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume (hA.inter hs)
        (fun z hz => ((hψ z hz.2).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    _ ≤ ∫⁻ _z in A ∩ n7, ENNReal.ofReal K := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hA.inter hs)] with z hz
      exact ENNReal.ofReal_le_ofReal (hK ⟨z, hz.2, rfl⟩)
    _ = _ := by simp
private theorem t1f : LipschitzWith 1 Proofs.lT.lO := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (Proofs.lT.b4w t).differentiableAt)
  intro t
  rw [(Proofs.lT.b4w t).deriv]
  change ‖Proofs.lT.aoc t‖₊ ≤ 1
  apply NNReal.coe_le_coe.mp
  change ‖Proofs.lT.aoc t‖ ≤ (1 : ℝ)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Proofs.lT.aoc, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]
private theorem t1g {s t : ℝ} (hst : |s - t| ≤ Real.pi) :
    dist s t ≤ Real.pi * dist (Proofs.lT.lO s) (Proofs.lT.lO t) := by
  have heq : ‖Proofs.lT.lO s - Proofs.lT.lO t‖ ^ 2 =
      2 - 2 * Real.cos (s - t) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Proofs.lT.lO, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq hst)
    (sq_nonneg Real.pi)
  have hp := Real.pi_pos
  have hpne := ne_of_gt hp
  field_simp at hc
  rw [Real.dist_eq, dist_eq_norm]
  have hn := norm_nonneg (Proofs.lT.lO s - Proofs.lT.lO t)
  have ha := abs_nonneg (s - t)
  have hasq := sq_abs (s - t)
  apply (sq_le_sq₀ ha (mul_nonneg hp.le hn)).mp
  have heq' := congrArg (fun x : ℝ => Real.pi ^ 2 * x) heq
  nlinarith
private theorem opj (a b : ℝ) (hab : b - a ≤ Real.pi)
    (A : Set aW) :
    volume (Proofs.lT.lO ⁻¹' A ∩ Icc a b) ≤
      ENNReal.ofReal Real.pi * (μH[1] : Measure aW) A := by
  let S := Icc a b
  let T : Set S := {t | Proofs.lT.lO t ∈ A}
  have hanti : AntilipschitzWith ⟨Real.pi, Real.pi_pos.le⟩
      (fun t : S => Proofs.lT.lO t) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro s t
    exact t1g (abs_le.mpr
      ⟨by linarith [s.property.1, t.property.2],
        by linarith [s.property.2, t.property.1]⟩)
  have himage : ((↑) : S → ℝ) '' T = Proofs.lT.lO ⁻¹' A ∩ Icc a b := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hs, s.property⟩
    · rintro ⟨htA, ht⟩
      exact ⟨⟨t, ht⟩, htA, rfl⟩
  have hiso := (isometry_subtype_coe (s := S)).hausdorffMeasure_image
    (d := 1) (Or.inl zero_le_one) T
  have hh := hanti.le_hausdorffMeasure_image (d := 1) zero_le_one T
  rw [← hiso, himage, hausdorffMeasure_real] at hh
  simp only [ENNReal.rpow_one] at hh
  rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply measure_mono
  rintro _ ⟨t, ht, rfl⟩
  exact ht
private theorem opk {z : aW} (hz : ‖z‖ = 1) :
    Proofs.lT.lO (Complex.arg (orthonormalBasisOneI.repr.symm z)) = z := by
  let w := orthonormalBasisOneI.repr.symm z
  have hw : ‖w‖ = 1 := (orthonormalBasisOneI.repr.symm.norm_map z).trans hz
  have c8v : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  change Proofs.lT.lO (Complex.arg w) = z
  ext i
  fin_cases i
  · change Real.cos (Complex.arg w) = z 0
    rw [Complex.cos_arg c8v, hw, div_one]
    simp [w, orthonormalBasisOneI_repr_symm_apply]
  · change Real.sin (Complex.arg w) = z 1
    rw [Complex.sin_arg, hw, div_one]
    simp [w, orthonormalBasisOneI_repr_symm_apply]
private theorem t1h (A : Set aW) (hA : Qu A) :
    (μH[1] : Measure aW) (A ∩ {z | ‖z‖ = 1}) ≤ aER A := by
  let S := Proofs.lT.lO ⁻¹' A ∩ Icc (-Real.pi) Real.pi
  have himage : Proofs.lT.lO '' S = A ∩ {z : aW | ‖z‖ = 1} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht.1, Proofs.lT.amC t⟩
    · rintro ⟨hzA, hz⟩
      refine ⟨Complex.arg (orthonormalBasisOneI.repr.symm z), ?_, opk hz⟩
      exact ⟨by change Proofs.lT.lO _ ∈ A; rwa [opk hz],
        (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hh := t1f.hausdorffMeasure_image_le (d := 1) zero_le_one S
  rw [himage, hausdorffMeasure_real] at hh
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hh
  unfold aER
  rw [Measure.map_apply Proofs.lT.aDi.continuous.measurable hA,
    Measure.restrict_apply' measurableSet_Icc]
  exact hh
private theorem t1i (A : Set aW) (hA : Qu A) :
    aER A ≤
      ENNReal.ofReal (2 * Real.pi) * (μH[1] : Measure aW) (A ∩ {z | ‖z‖ = 1}) := by
  let B := A ∩ {z : aW | ‖z‖ = 1}
  have h5N : Proofs.lT.lO ⁻¹' A = Proofs.lT.lO ⁻¹' B := by
    ext t
    simp only [mem_preimage, B, mem_inter_iff, mem_ofPred_eq, Proofs.lT.amC,
      and_true]
  have hsplit : Proofs.lT.lO ⁻¹' B ∩ Icc (-Real.pi) Real.pi =
      (Proofs.lT.lO ⁻¹' B ∩ Icc (-Real.pi) 0) ∪
        (Proofs.lT.lO ⁻¹' B ∩ Icc 0 Real.pi) := by
    ext t
    simp only [mem_inter_iff, mem_union, mem_Icc]
    constructor
    · rintro ⟨ht, hl, hr⟩
      rcases le_total t 0 with h | h
      · exact Or.inl ⟨ht, hl, h⟩
      · exact Or.inr ⟨ht, h, hr⟩
    · rintro (⟨ht, hl, hr⟩ | ⟨ht, hl, hr⟩)
      · exact ⟨ht, hl, hr.trans Real.pi_pos.le⟩
      · exact ⟨ht, (neg_nonpos.mpr Real.pi_pos.le).trans hl, hr⟩
  unfold aER
  rw [Measure.map_apply Proofs.lT.aDi.continuous.measurable hA,
    Measure.restrict_apply' measurableSet_Icc, h5N, hsplit]
  calc
    _ ≤ volume (Proofs.lT.lO ⁻¹' B ∩ Icc (-Real.pi) 0) +
        volume (Proofs.lT.lO ⁻¹' B ∩ Icc 0 Real.pi) := measure_union_le _ _
    _ ≤ ENNReal.ofReal Real.pi * (μH[1] : Measure aW) B +
        ENNReal.ofReal Real.pi * (μH[1] : Measure aW) B :=
      add_le_add (opj _ _ (by linarith) B)
        (opj _ _ (by linarith) B)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
theorem k4h (φ ψ : aW → aW)
    (hφ : Qf φ) (hψ : ∀ z ∈ n7, ContDiffAt ℝ 1 ψ z)
    (cHq : ∀ z, ‖z‖ = 1 → ‖φ z‖ = 1)
    (c9J : ∀ z, ‖z‖ = 1 → ‖ψ z‖ = 1)
    (hleft : ∀ z ∈ n7, ψ (φ z) = z)
    (hright : ∀ z ∈ n7, φ (ψ z) = z) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ aER.map φ ≤ C • aER := by
  have t1j : ContDiffOn ℝ 1 ψ n7 := fun z hz => (hψ z hz).contDiffWithinAt
  obtain ⟨K, hK⟩ := t1j.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 1)
    (isCompact_closedBall 0 1)
  refine ⟨ENNReal.ofReal (2 * Real.pi) * K, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.coe_ne_top, Measure.le_iff.mpr ?_⟩
  intro A hA
  have heq : φ ⁻¹' A ∩ {z | ‖z‖ = 1} = ψ '' (A ∩ {z | ‖z‖ = 1}) := by
    ext z
    constructor
    · rintro ⟨hzA, hz⟩
      exact ⟨φ z, ⟨hzA, cHq z hz⟩, hleft z (mem_closedBall_zero_iff.mpr hz.le)⟩
    · rintro ⟨w, ⟨hwA, hw⟩, rfl⟩
      refine ⟨?_, c9J w hw⟩
      change φ (ψ w) ∈ A
      rwa [hright w (mem_closedBall_zero_iff.mpr hw.le)]
  have hsub : A ∩ {z : aW | ‖z‖ = 1} ⊆ n7 :=
    fun z hz => mem_closedBall_zero_iff.mpr hz.2.le
  have hH := (hK.mono hsub).hausdorffMeasure_image_le (d := 1) zero_le_one
  simp only [ENNReal.rpow_one] at hH
  rw [Measure.map_apply hφ.measurable hA, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
        (μH[1] : Measure aW) (φ ⁻¹' A ∩ {z | ‖z‖ = 1}) :=
      t1i _ (hφ.measurable hA)
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
        (K * (μH[1] : Measure aW) (A ∩ {z | ‖z‖ = 1})) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left hH bot_le
    _ ≤ ENNReal.ofReal (2 * Real.pi) * (K * aER A) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (t1h A hA) bot_le) bot_le
    _ = _ := (mul_assoc _ _ _).symm
end PoincareMT
end
end
section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff InnerProductSpace ENNReal intervalIntegral
namespace PoincareMT
open aqW bIl
private theorem tZv (f : aW → ℝ) (hf : Qg ℝ 1 f)
    (x : aW) (r t : ℝ) :
    deriv (fun s => f (ad2 x (r, s))) t =
      -r * Real.sin t * fderiv ℝ f (ad2 x (r, t))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      r * Real.cos t * fderiv ℝ f (ad2 x (r, t))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  have h := (hf.differentiable one_ne_zero (ad2 x (r, t))).hasFDerivAt.comp_hasDerivAt t
    (((Proofs.lT.b4w t).const_smul r).const_add x)
  have hv : r • Proofs.lT.aoc t =
      (-r * Real.sin t) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.cos t) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [Proofs.lT.aoc, EuclideanSpace.basisFun_apply]
  change HasDerivAt (fun s => f (ad2 x (r, s))) _ t at h
  rw [h.deriv, hv, map_add, map_smul, map_smul]
  rfl
set_option maxHeartbeats 1600000 in
theorem tZw
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 aER}
    (htrace : bvq u d (a5q b))
    {ε R : ℝ} (hε : 0 < ε) (hR : R ≤ 1) :
    ∀ᵐ r ∂volume.restrict (Icc ε R), ∃ v : ℝ → ℝ,
      AbsolutelyContinuousOnInterval v (-aUq r) (aUq r) ∧
      (v =ᵐ[volume.restrict (Icc (-aUq r) (aUq r))]
        fun t => u (ad2 (-EuclideanSpace.basisFun (Fin 2) ℝ 0) (r, t))) ∧
      MemLp (fun t =>
        -r * Real.sin t * d 0 (ad2 (-EuclideanSpace.basisFun (Fin 2) ℝ 0) (r, t)) +
        r * Real.cos t * d 1 (ad2 (-EuclideanSpace.basisFun (Fin 2) ℝ 0) (r, t)))
        2 (volume.restrict (Icc (-aUq r) (aUq r))) ∧
      (∀ s ∈ Icc (-aUq r) (aUq r),
        ∀ t ∈ Icc (-aUq r) (aUq r),
        v t - v s = ∫ a in s..t,
          -r * Real.sin a * d 0
            (ad2 (-EuclideanSpace.basisFun (Fin 2) ℝ 0) (r, a)) +
          r * Real.cos a * d 1
            (ad2 (-EuclideanSpace.basisFun (Fin 2) ℝ 0) (r, a))) ∧
      v (-aUq r) = b (Proofs.lT.lO (-(2 * aUq r))) ∧
      v (aUq r) = b (Proofs.lT.lO (2 * aUq r)) := by
  classical
  obtain ⟨f, A, B, C, hf, hA, hB, hC, a0q, a7x, fdT⟩ :=
    js2 htrace
  let x : aW := -EuclideanSpace.basisFun (Fin 2) ℝ 0
  let mu := volume.restrict (Icc ε R)
  let nu := volume.restrict (Icc (-Real.pi) Real.pi)
  let Z : Lp ℝ 2 (volume.restrict n7) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure aW) := dyN measurableSet_closedBall
  let T := eqe (E := ℝ) x R hε
  let D := k3t x R hε
  let U (n : ℕ) := T (Z (A n))
  let V (n : ℕ) := D (fun i => Z (B n i))
  let U0 := T (Z u)
  let V0 := D (fun i => Z (d i))
  let J (w : Fin 2 → aW → ℝ) (p : ℝ × ℝ) :=
    -p.1 * Real.sin p.2 * w 0 (ad2 x p) +
      p.1 * Real.cos p.2 * w 1 (ad2 x p)
  have hcomp {g h : aW → ℝ} (heq : g =ᵐ[volume] h) :
      (fun p => g (ad2 x p)) =ᵐ[mu.prod nu] fun p => h (ad2 x p) :=
    ae_of_ae_map (csr x).measurable.aemeasurable
      (ae_mono (eL8 x hε)
        (Measure.ae_smul_measure heq (ENNReal.ofReal ε)⁻¹))
  have hZ (w : Lp ℝ 2 (volume.restrict n7)) :
      Z w =ᵐ[volume] n7.indicator (w : aW → ℝ) :=
    js3 measurableSet_closedBall w
  have hZA (n : ℕ) : Z (A n) =ᵐ[volume] n7.indicator (f n) :=
    (hZ (A n)).trans ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_closedBall).mp (hA n))
  have hZB (n : ℕ) (i : Fin 2) : Z (B n i) =ᵐ[volume]
      n7.indicator
        (fun z => fderiv ℝ (f n) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    (hZ (B n i)).trans
      ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_closedBall).mp (hB n i))
  have hU (n : ℕ) : U n =ᵐ[mu.prod nu]
      fun p => n7.indicator (f n) (ad2 x p) :=
    (gs2 x R hε (Z (A n))).trans (hcomp (hZA n))
  have hU0 : U0 =ᵐ[mu.prod nu]
      fun p => n7.indicator (u : aW → ℝ) (ad2 x p) :=
    (gs2 x R hε (Z u)).trans (hcomp (hZ u))
  have hV (n : ℕ) : V n =ᵐ[mu.prod nu] fun p =>
      if ad2 x p ∈ n7 then deriv (fun t => f n (ad2 x (p.1, t))) p.2
        else 0 := by
    filter_upwards [k3u x R hε (fun i => Z (B n i)),
      hcomp (hZB n 0), hcomp (hZB n 1)] with p hp h0 h1
    rw [hp, h0, h1]
    by_cases hi : ad2 x p ∈ n7
    · rw [if_pos hi, indicator_of_mem hi, indicator_of_mem hi,
        tZv (f n) ((hf n).of_le (by simp))]
    · simp only [if_neg hi, indicator_of_notMem hi, mul_zero, add_zero]
  have hV0 : V0 =ᵐ[mu.prod nu] fun p =>
      if ad2 x p ∈ n7 then J (fun i => (d i : aW → ℝ)) p else 0 := by
    filter_upwards [k3u x R hε (fun i => Z (d i)),
      hcomp (hZ (d 0)), hcomp (hZ (d 1))] with p hp h0 h1
    rw [hp, h0, h1]
    by_cases hi : ad2 x p ∈ n7
    · simp only [if_pos hi, indicator_of_mem hi, J]
    · simp only [if_neg hi, indicator_of_notMem hi, mul_zero, add_zero]
  have js4 : Tendsto U atTop (𝓝 U0) :=
    (T.continuous.tendsto (Z u)).comp ((Z.continuous.tendsto u).comp a0q)
  have bE9 : Tendsto V atTop (𝓝 V0) :=
    (D.continuous.tendsto (fun i => Z (d i))).comp
      (tendsto_pi_nhds.mpr fun i => (Z.continuous.tendsto (d i)).comp (a7x i))
  let P := js5 hε hR (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  let N := js5 hε hR (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  have hP (n : ℕ) : P (C n) =ᵐ[mu]
      fun r => f n (Proofs.lT.lO (2 * aUq r)) := by
    simpa only [one_mul] using k37 hε hR
      (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (C n) (f n) (hC n)
  have hP0 : P b =ᵐ[mu]
      fun r => b (Proofs.lT.lO (2 * aUq r)) := by
    simpa only [one_mul] using js6 hε hR
      (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) b
  have hN (n : ℕ) : N (C n) =ᵐ[mu]
      fun r => f n (Proofs.lT.lO (-(2 * aUq r))) := by
    simpa only [neg_one_mul] using k37 hε hR
      (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (C n) (f n) (hC n)
  have hN0 : N b =ᵐ[mu]
      fun r => b (Proofs.lT.lO (-(2 * aUq r))) := by
    simpa only [neg_one_mul] using js6 hε hR
      (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) b
  obtain ⟨κ, hκ, tZx⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((P.continuous.tendsto b).comp fdT)).exists_seq_tendsto_ae
  obtain ⟨ell, hell, h5D⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((N.continuous.tendsto b).comp fdT).comp hκ.tendsto_atTop)).exists_seq_tendsto_ae
  have hkl := hκ.comp hell
  obtain ⟨σ, hσ, k38⟩ := eL9 (js4.comp hkl.tendsto_atTop)
  obtain ⟨τ, hτ, k39⟩ :=
    eL9 (bE9.comp ((hkl.comp hσ).tendsto_atTop))
  have hUa : ∀ᵐ r ∂mu, ∀ n, ∀ᵐ t ∂nu,
      U n (r, t) = n7.indicator (f n) (ad2 x (r, t)) :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (hU n))
  have hVa : ∀ᵐ r ∂mu, ∀ n, ∀ᵐ t ∂nu,
      V n (r, t) = if ad2 x (r, t) ∈ n7
        then deriv (fun a => f n (ad2 x (r, a))) t else 0 :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (hV n))
  filter_upwards [k38, k39, hUa, hVa, Measure.ae_ae_of_ae_prod hU0,
    Measure.ae_ae_of_ae_prod hV0, tZx, h5D, ae_all_iff.mpr hP,
    ae_all_iff.mpr hN, hP0, hN0, ae_restrict_mem measurableSet_Icc]
    with r hUr hVr tZy tZz tZA tZB hPr hNr tZC tZD tZE tZF hr
  have hrpos : 0 < r := hε.trans_le hr.1
  have hr1 : r ≤ 1 := hr.2.trans hR
  let c := aUq r
  have hcpos : 0 < c := Real.arccos_pos.mpr (by linarith)
  have hsub : Icc (-c) c ⊆ Icc (-Real.pi) Real.pi := by
    intro t ht
    have k4a := Real.arccos_le_pi (r / 2)
    exact ⟨by dsimp only [c, aUq] at ht; linarith [ht.1],
      by dsimp only [c, aUq] at ht; linarith [ht.2]⟩
  let rho := volume.restrict (Icc (-c) c)
  have hle : rho ≤ nu := Measure.restrict_mono hsub le_rfl
  let L : Lp ℝ 2 nu →L[ℝ] Lp ℝ 2 rho :=
    Lp.LpToLpOfMeasureLeSMul (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa only [one_smul] using hle)
  have hL (w : Lp ℝ 2 nu) : L w =ᵐ[rho] w :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ w
  obtain ⟨hUn, b5p, dzT⟩ := hUr
  obtain ⟨hVn, bWj, k4b⟩ := hVr
  let inds (n : ℕ) := κ (ell (σ (τ n)))
  let uN (n : ℕ) := L ((hUn (τ n)).toLp (fun t => U (inds n) (r, t)))
  let dN (n : ℕ) := L ((hVn n).toLp (fun t => V (inds n) (r, t)))
  let uZ := L (b5p.toLp (fun t => U0 (r, t)))
  let dZ := L (bWj.toLp (fun t => V0 (r, t)))
  have lU (t : ℝ) (ht : t ∈ Icc (-c) c) : ad2 x (r, t) ∈ n7 :=
    ooQ hrpos hr1 ht
  have huN (n : ℕ) : uN n =ᵐ[rho] fun t => f (inds n) (ad2 x (r, t)) := by
    filter_upwards [hL _, ae_mono hle ((hUn (τ n)).coeFn_toLp.trans (tZy (inds n))),
      ae_restrict_mem measurableSet_Icc] with t ht he hi
    rw [ht]
    exact he.trans (indicator_of_mem (lU t hi) _)
  have hdN (n : ℕ) : dN n =ᵐ[rho] deriv (fun t => f (inds n) (ad2 x (r, t))) := by
    filter_upwards [hL _, ae_mono hle ((hVn n).coeFn_toLp.trans (tZz (inds n))),
      ae_restrict_mem measurableSet_Icc] with t ht he hi
    rw [ht]
    exact he.trans (if_pos (lU t hi))
  have huZ : uZ =ᵐ[rho] fun t => u (ad2 x (r, t)) := by
    filter_upwards [hL _, ae_mono hle (b5p.coeFn_toLp.trans tZA),
      ae_restrict_mem measurableSet_Icc] with t ht he hi
    rw [ht, he, indicator_of_mem (lU t hi)]
  have hdZ : dZ =ᵐ[rho] fun t => J (fun i => (d i : aW → ℝ)) (r, t) := by
    filter_upwards [hL _, ae_mono hle (bWj.coeFn_toLp.trans tZB),
      ae_restrict_mem measurableSet_Icc] with t ht he hi
    rw [ht, he, if_pos (lU t hi)]
  have h5E (n : ℕ) : Qg ℝ 1 (fun t => f (inds n) (ad2 x (r, t))) := by
    have hc : Qg ℝ 1 (fun t => ad2 x (r, t)) :=
      contDiff_const.add ((Proofs.lT.aDi.of_le (by simp)).const_smul r)
    exact ((hf (inds n)).of_le (by simp)).comp hc
  obtain ⟨v, fJp, eMa, hvint, cGt⟩ := ooR
    (show -c < c by linarith) (fun n t => f (inds n) (ad2 x (r, t))) h5E
      uN dN uZ dZ huN hdN
      ((L.continuous.tendsto _).comp (dzT.comp hτ.tendsto_atTop))
      ((L.continuous.tendsto _).comp k4b)
  refine ⟨v, fJp, eMa.trans huZ, (Lp.memLp dZ).ae_eq hdZ, ?_, ?_, ?_⟩
  · intro s hs t ht
    rw [hvint s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_restrict_of_ae_restrict_of_subset
      ((uIoc_subset_uIcc).trans (uIcc_subset_Icc hs ht)) hdZ
  · have he := ooS hrpos hr1 (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
    simp only [neg_one_mul] at he
    have ht := cGt (-c) ⟨le_rfl, by linarith⟩
    have he' : ad2 x (r, -c) = Proofs.lT.lO (-(2 * c)) := he
    rw [he'] at ht
    have eMd := hNr.comp ((hσ.comp hτ).tendsto_atTop)
    rw [tZF] at eMd
    apply tendsto_nhds_unique ht
    exact eMd.congr (fun n => tZD (inds n))
  · have he := ooS hrpos hr1 (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
    simp only [one_mul] at he
    have ht := cGt c ⟨by linarith, le_rfl⟩
    have he' : ad2 x (r, c) = Proofs.lT.lO (2 * c) := he
    rw [he'] at ht
    have eMd := hPr.comp ((hell.comp (hσ.comp hτ)).tendsto_atTop)
    rw [tZE] at eMd
    apply tendsto_nhds_unique ht
    exact eMd.congr (fun n => tZC (inds n))
end PoincareMT
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace PoincareMT
def c9L (θ : ℝ) :
    Lp ℝ 2 (volume.restrict n7) →ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict n7) :=
  Lp.compMeasurePreservingₗᵢ ℝ (bAc θ) (h5K θ)
def fJt (θ : ℝ) : Lp ℝ 2 aER →ₗᵢ[ℝ]
    Lp ℝ 2 aER :=
  Lp.compMeasurePreservingₗᵢ ℝ (bAc θ)
    (h5H θ)
private theorem ope (θ : ℝ) :
    bAc θ (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      Real.cos θ • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.sin θ • EuclideanSpace.basisFun (Fin 2) ℝ 1 ∧
    bAc θ (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      -Real.sin θ • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.cos θ • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  have h0 : EuclideanSpace.basisFun (Fin 2) ℝ 0 = Proofs.lT.lO 0 := by
    ext i
    fin_cases i <;> simp [Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  have h1 : EuclideanSpace.basisFun (Fin 2) ℝ 1 = Proofs.lT.lO (Real.pi / 2) := by
    ext i
    fin_cases i <;> simp [Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  constructor
  · rw [h0, gth]
    ext i
    fin_cases i <;> simp [Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  · rw [h1, gth]
    ext i
    fin_cases i <;> simp [Proofs.lT.lO, EuclideanSpace.basisFun_apply,
      Real.cos_add, Real.sin_add]
private theorem t0S (θ : ℝ) (f : aW → ℝ) (hf : Qg ℝ 1 f)
    (z : aW) (i : Fin 2) :
    fderiv ℝ (f ∘ bAc θ) z (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      (![Real.cos θ * fderiv ℝ f (bAc θ z)
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        Real.sin θ * fderiv ℝ f (bAc θ z)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1),
        -Real.sin θ * fderiv ℝ f (bAc θ z)
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        Real.cos θ * fderiv ℝ f (bAc θ z)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)] : Fin 2 → ℝ) i := by
  have h := ((hf.differentiable one_ne_zero (bAc θ z)).hasFDerivAt).comp z
    (bAc θ).toContinuousLinearEquiv.hasFDerivAt
  rw [h.fderiv]
  fin_cases i
  · change fderiv ℝ f (bAc θ z)
        (bAc θ (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      Real.cos θ * fderiv ℝ f (bAc θ z) (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        Real.sin θ * fderiv ℝ f (bAc θ z) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    rw [(ope θ).1, map_add, map_smul, map_smul]
    rfl
  · change fderiv ℝ f (bAc θ z)
        (bAc θ (EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      -Real.sin θ * fderiv ℝ f (bAc θ z) (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        Real.cos θ * fderiv ℝ f (bAc θ z) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    rw [(ope θ).2, map_add, map_smul, map_smul]
    rfl
theorem t0d (θ : ℝ)
    (d : Fin 2 → Lp ℝ 2 (volume.restrict n7)) :
    ‖Real.cos θ • c9L θ (d 0) +
      Real.sin θ • c9L θ (d 1)‖ ^ 2 +
    ‖-Real.sin θ • c9L θ (d 0) +
      Real.cos θ • c9L θ (d 1)‖ ^ 2 = ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
    real_inner_smul_left, real_inner_smul_right, LinearIsometry.norm_map]
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith [congrArg (fun a => a * ‖d 0‖ ^ 2) h,
    congrArg (fun a => a * ‖d 1‖ ^ 2) h]
private theorem t0T (f : aW → ℝ) (hf : Qg ℝ 1 f)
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
theorem t0f (θ : ℝ)
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 aER}
    (htrace : bvq u d (a5q b)) :
    bvq (c9L θ u)
      ![Real.cos θ • c9L θ (d 0) + Real.sin θ • c9L θ (d 1),
        -Real.sin θ • c9L θ (d 0) + Real.cos θ • c9L θ (d 1)]
      (a5q (fJt θ b)) := by
  obtain ⟨f, A, B, C, hf, hA, hB, hC, a0q, a7x, fdT⟩ :=
    js2 htrace
  let Q := bAc θ
  let T := c9L θ
  let S := fJt θ
  let D (w : Fin 2 → Lp ℝ 2 (volume.restrict n7)) :=
    ![Real.cos θ • T (w 0) + Real.sin θ • T (w 1),
      -Real.sin θ • T (w 0) + Real.cos θ • T (w 1)]
  let V (w : Fin 2 → aW → ℝ) (z : aW) :=
    ![Real.cos θ * w 0 (Q z) + Real.sin θ * w 1 (Q z),
      -Real.sin θ * w 0 (Q z) + Real.cos θ * w 1 (Q z)]
  have hT (w : Lp ℝ 2 (volume.restrict n7)) :
      T w =ᵐ[volume.restrict n7] fun z => w (Q z) :=
    Lp.coeFn_compMeasurePreserving w (h5K θ)
  have hS (w : Lp ℝ 2 aER) :
      S w =ᵐ[aER] fun z => w (Q z) :=
    Lp.coeFn_compMeasurePreserving w (h5H θ)
  have hD (w : Fin 2 → Lp ℝ 2 (volume.restrict n7)) (i : Fin 2) :
      D w i =ᵐ[volume.restrict n7] fun z => V (fun k => (w k : aW → ℝ)) z i := by
    fin_cases i
    · filter_upwards [Lp.coeFn_add (Real.cos θ • T (w 0)) (Real.sin θ • T (w 1)),
        Lp.coeFn_smul (Real.cos θ) (T (w 0)), Lp.coeFn_smul (Real.sin θ) (T (w 1)),
        hT (w 0), hT (w 1)] with z hz h0 h1 ht0 ht1
      change (Real.cos θ • T (w 0) + Real.sin θ • T (w 1) : Lp ℝ 2 _) z = _
      rw [hz, Pi.add_apply, h0, h1, Pi.smul_apply, Pi.smul_apply, ht0, ht1]
      rfl
    · filter_upwards [Lp.coeFn_add (-Real.sin θ • T (w 0)) (Real.cos θ • T (w 1)),
        Lp.coeFn_smul (-Real.sin θ) (T (w 0)), Lp.coeFn_smul (Real.cos θ) (T (w 1)),
        hT (w 0), hT (w 1)] with z hz h0 h1 ht0 ht1
      change (-Real.sin θ • T (w 0) + Real.cos θ • T (w 1) : Lp ℝ 2 _) z = _
      rw [hz, Pi.add_apply, h0, h1, Pi.smul_apply, Pi.smul_apply, ht0, ht1]
      rfl
  have hTA (n : ℕ) : T (A n) =ᵐ[volume.restrict n7] f n ∘ Q :=
    (hT (A n)).trans ((h5K θ).quasiMeasurePreserving.ae (hA n))
  have hTB (n : ℕ) (i : Fin 2) : D (B n) i =ᵐ[volume.restrict n7]
      fun z => fderiv ℝ (f n ∘ Q) z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    filter_upwards [hD (B n) i,
      (h5K θ).quasiMeasurePreserving.ae (hB n 0),
      (h5K θ).quasiMeasurePreserving.ae (hB n 1)]
      with z hz h0 h1
    rw [hz]
    dsimp only [V]
    rw [h0, h1, t0S θ (f n) ((hf n).of_le (by simp)) z i]
  have hSC (n : ℕ) : S (C n) =ᵐ[aER] f n ∘ Q :=
    (hS (C n)).trans
      ((h5H θ).quasiMeasurePreserving.ae (hC n))
  have hPC (n : ℕ) : a5q (S (C n)) =ᵐ[
      volume.restrict (Icc (-Real.pi) Real.pi)]
        fun t => f n (Q (Proofs.lT.lO t)) :=
    (d6a (S (C n))).trans
      (ae_of_ae_map Proofs.lT.aDi.continuous.measurable.aemeasurable (hSC n))
  have hfQ (n : ℕ) : Qg ℝ 1 (f n ∘ Q) :=
    ((hf n).of_le (by simp)).comp Q.toContinuousLinearEquiv.contDiff
  have eMh (n : ℕ) : bvq (T (A n)) (D (B n))
      (a5q (S (C n))) :=
    t0T (f n ∘ Q) (hfQ n) (T (A n)) (D (B n))
      (a5q (S (C n))) (hTA n) (hTB n) (hPC n)
  have js9 (i : Fin 2) : Tendsto (fun n => T (B n i)) atTop (𝓝 (T (d i))) :=
    (T.continuous.tendsto (d i)).comp (a7x i)
  have ck4 (i : Fin 2) : Tendsto (fun n => D (B n) i) atTop (𝓝 (D d i)) := by
    fin_cases i
    · exact ((js9 0).const_smul (Real.cos θ)).add ((js9 1).const_smul (Real.sin θ))
    · exact ((js9 0).const_smul (-Real.sin θ)).add ((js9 1).const_smul (Real.cos θ))
  exact h5C eMh ((T.continuous.tendsto u).comp a0q)
    (fun i v => (ck4 i).inner tendsto_const_nhds)
    ((a5q.continuous.tendsto (S b)).comp
      ((S.continuous.tendsto b).comp fdT))
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric
open scoped Topology
namespace PoincareMT
private theorem t0U (p : q9) {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ δ > 0, ∀ x y : q9, ρ ≤ dist x p → ρ ≤ dist y p → dist x y < δ →
      |bOT p x - bOT p y| < η := by
  let K : Set q9 := {x | ρ ≤ dist x p}
  have hK : Qn K :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hf : Qi (bOT p) K := by
    intro x hx
    have hxp : x ≠ p := by
      intro he
      have := hx
      simp only [K, mem_ofPred_eq, he, dist_self] at this
      exact (not_le_of_gt hρ) this
    exact ((js8 hxp).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) η hη
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  simpa only [Real.dist_eq] using hd x hx y hy hxy
private theorem t0V (q : Fin 3 → q9)
    (hq : Function.Injective q) :
    ∃ ρ > 0, ∀ i j : Fin 3, i ≠ j → 4 * ρ ≤ dist (q i) (q j) := by
  let d := min (dist (q 0) (q 1)) (min (dist (q 0) (q 2)) (dist (q 1) (q 2)))
  have akF : 0 < d := lt_min
    (dist_pos.mpr (hq.ne (by decide)))
    (lt_min (dist_pos.mpr (hq.ne (by decide))) (dist_pos.mpr (hq.ne (by decide))))
  have h01 : d ≤ dist (q 0) (q 1) := min_le_left _ _
  have h02 : d ≤ dist (q 0) (q 2) := (min_le_right _ _).trans (min_le_left _ _)
  have h12 : d ≤ dist (q 1) (q 2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d / 4, by positivity, ?_⟩
  intro i j hij
  have he : 4 * (d / 4) = d := by ring
  rw [he]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · exact h01.trans_eq (dist_comm _ _)
  · exact (hij rfl).elim
  · exact h12
  · exact h02.trans_eq (dist_comm _ _)
  · exact h12.trans_eq (dist_comm _ _)
  · exact (hij rfl).elim
private theorem t0W (p : Fin 3 → q9)
    (hp : ∀ i j : Fin 3, i ≠ j → 1 ≤ dist (p i) (p j))
    (s : ℝ → q9) {a b : ℝ}
    (hdiam : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (s x) (s y) < 1) :
    ∃ i j : Fin 3, i ≠ j ∧ (∀ t ∈ Icc a b, s t ≠ p i) ∧
      (∀ t ∈ Icc a b, s t ≠ p j) := by
  let O (i : Fin 3) := ∀ t ∈ Icc a b, s t ≠ p i
  have hex {i j : Fin 3} (hij : i ≠ j) (hi : ¬O i) : O j := by
    dsimp only [O] at hi ⊢
    push Not at hi
    obtain ⟨x, hx, he⟩ := hi
    intro y hy hey
    have hd := hdiam x hx y hy
    rw [he, hey] at hd
    exact (not_lt_of_ge (hp i j hij)) hd
  by_cases h0 : O 0
  · by_cases h1 : O 1
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨0, 2, by decide, h0, hex (by decide : (1 : Fin 3) ≠ 2) h1⟩
  · exact ⟨1, 2, by decide, hex (by decide : (0 : Fin 3) ≠ 1) h0,
      hex (by decide : (0 : Fin 3) ≠ 2) h0⟩
theorem t0m (q : Fin 3 → q9)
    (hq : Function.Injective q) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (β : C(q9, q9)), czF β →
      ∀ (p : Fin 3 → q9),
      (∀ i j : Fin 3, i ≠ j → 1 ≤ dist (p i) (p j)) →
      (∀ i, β (p i) = q i) →
      ∀ (s : ℝ → q9) (a b : ℝ), a ≤ b →
      Qi s (Icc a b) → InjOn s (Icc a b) →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (s x) (s y) < 1) →
      dist (β (s a)) (β (s b)) < δ →
      ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, dist (β (s t)) (β (s u)) < η := by
  obtain ⟨ρ, hρ, hsep⟩ := t0V q hq
  choose d akF hd using fun i => t0U (q i) hρ hη
  let δ := min ρ (min (d 0) (min (d 1) (d 2)))
  have hδpos : 0 < δ := lt_min hρ (lt_min (akF 0) (lt_min (akF 1) (akF 2)))
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδd (i : Fin 3) : δ ≤ d i := by
    fin_cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδpos, ?_⟩
  intro β hβ p hp hmap s a b hab hs hsi hdiam j6 t ht u hu
  obtain ⟨i, j, hij, hi, hj⟩ := t0W p hp s hdiam
  have acH : 2 * ρ ≤ dist (β (s a)) (q i) ∨ 2 * ρ ≤ dist (β (s a)) (q j) := by
    by_contra! h
    have htri := dist_triangle (q i) (β (s a)) (q j)
    rw [dist_comm (q i) (β (s a))] at htri
    have ae0D := hsep i j hij
    linarith
  obtain ⟨k, hk, hka⟩ : ∃ k : Fin 3,
      (∀ x ∈ Icc a b, s x ≠ p k) ∧ 2 * ρ ≤ dist (β (s a)) (q k) := by
    rcases acH with h | h
    · exact ⟨i, hi, h⟩
    · exact ⟨j, hj, h⟩
  have hkb : ρ ≤ dist (β (s b)) (q k) := by
    have htri := dist_triangle (β (s a)) (β (s b)) (q k)
    have hh := j6.trans_le hδρ
    linarith
  have fJx : ρ ≤ dist (β (s a)) (q k) := by linarith
  have hane : β (s a) ≠ β (p k) := by
    rw [hmap k]
    exact dist_pos.mp (hρ.trans_le fJx)
  have hbne : β (s b) ≠ β (p k) := by
    rw [hmap k]
    exact dist_pos.mp (hρ.trans_le hkb)
  calc
    _ ≤ |bOT (β (p k)) (β (s a)) -
        bOT (β (p k)) (β (s b))| :=
      olr β hβ s hab hs hsi (p k) hk hane hbne ht hu
    _ < η := by
      rw [hmap k]
      exact hd k (β (s a)) (β (s b)) fJx hkb (j6.trans_le (hδd k))
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qe (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)} {G : bbY F}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
noncomputable def d53 (C : bmm G Gamma zeta) : ℝ :=
  2 * C.dyY * Real.exp (|aAS G.K0 G.K1 G.K2 + G.K2| * (b - a))
theorem tVW (C : bmm G Gamma zeta) :
    0 < d53 C := by
  unfold d53
  exact mul_pos (mul_pos (by norm_num) C.hOy) (Real.exp_pos _)
theorem tVX (C : bmm G Gamma zeta)
    {circumference : ℝ} (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    aDk (G.product circumference h).flow (C.solutions circumference h |>.curve z) t ≤
      d53 C := by
  have hcoef : cr1 (F.metric a) Gamma + 1 +
      (C.approximation.count : ℝ) * Real.pi ≤ 2 * C.dyY := by
    linarith [C.joQ, C.kWn]
  have hexp : (aAS G.K0 G.K1 G.K2 + G.K2) * (t - a) ≤
      |aAS G.K0 G.K1 G.K2 + G.K2| * (b - a) :=
    mul_le_mul (le_abs_self _) (sub_le_sub_right ht.2 a)
      (sub_nonneg.mpr ht.1) (abs_nonneg _)
  have uj := oY.length_nonneg (G.product circumference h).flow
    (C.solutions circumference h |>.curve z) t
  calc
    _ ≤ aDk (G.product circumference h).flow
        (C.solutions circumference h |>.curve z) t +
        aik (G.product circumference h).flow (C.solutions circumference h |>.curve z) t :=
      le_add_of_nonneg_right uj
    _ ≤ _ := C.odS circumference h hlt z t ht
    _ ≤ (2 * C.dyY) *
        Real.exp ((aAS G.K0 G.K1 G.K2 + G.K2) * (t - a)) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ ≤ d53 C :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (mul_nonneg (by norm_num) C.hOy.le)
theorem tVY
    (C : bmm G Gamma zeta)
    {circumference : ℝ} (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) {s t q : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b)
    (hq : q ∈ Set.Icc a b) :
    (gsZ ((G.product circumference h).flow.metric q)
      ((C.solutions circumference h).shrinking z) has hst htb).area ≤
      Real.exp ((2 * G.K2) * (b - a)) * d53 C * (t - s) := by
  let P := G.product circumference h
  let c := (C.solutions circumference h).curve z
  have hc := (C.solutions circumference h).shrinking z
  have hsub : Set.Icc s t ⊆ Set.Icc a b := fun _ hr =>
    ⟨has.le.trans hr.1, hr.2.trans htb.le⟩
  have hint : (∫ r in s..t, aDk P.flow c r) ≤
      d53 C * (t - s) := by
    calc
      _ ≤ ∫ _r in s..t, d53 C :=
        intervalIntegral.integral_mono_on hst
          (((oY.fcs P.flow c hc).mono hsub).intervalIntegrable_of_Icc hst)
          intervalIntegrable_const (fun r hr => tVX C h hlt z (hsub hr))
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have aeW := tVZ (G.cPJ circumference h)
    G.nonnegative.2.2 hc has hst htb hq
  exact aeW.trans ((mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le).trans_eq (by ring))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)} {circumference : ℝ}
theorem tCW (P : oY.ac5 F circumference)
    (t : ℝ) {N : ℕ} (polygon : aO2 (F.metric t) (F.connection t) N)
    (hN : 0 < N) : odM P t N polygon := by
  have p8 := kWz polygon hN
  have hsmooth := gqY polygon hN
  have hdiff := hsmooth.mdifferentiable (by simp)
  exact
    { tBr := p8
      tBs := hsmooth
      kWm := od3 F t polygon hN
      tBt := fun j _ hs =>
        od7 polygon hN j hs
      tBu := fun j _ hs => kWy polygon hN j hs
      tBv := u9.jo9 P p8
      tBw := u9.jo7 P le_rfl hsmooth
      tBx := u9.kWW P hdiff t
      tBy := fun x => u9.kWV P (hdiff x)
      tBz := u9.oen P _
      tBA := u9.oel P (hsmooth.of_le (by simp)) t
      tBB := oep P t polygon hN }
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T2Space M] [SecondCountableTopology M] {a b T : ℝ}
theorem jph (cZh : dOo.{u})
    (F : bY n M (Icc a b)) (hcompact : Qn (univ : Set M))
    (hlocal : b46 F) {K0 K1 K2 : ℝ}
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    (c : ℝ → ℝ → M) (hc : akG F c (Icc a T)) (hT : a < T) :
    dlE F c T K0 K1 K2 := by
  have hTb : T ≤ b := (hc.aIH ⟨hT.le, le_rfl⟩).2
  have lC (tau s : ℝ) (biQ : a < tau) (a0z : tau < s) (hsT : s ≤ T) :
      let Fs := bkh F tau s
        (Icc_subset_Icc biQ.le (hsT.trans hTb)) a0z
      ∃ (phi : ℝ → ℝ) (d : ℝ → ℝ → M),
        Qg ℝ 2 phi ∧ (∀ y, 0 < deriv phi y) ∧
        (∀ y, phi (y + c9) = phi y + c9) ∧
        aeE Fs d ∧ epu Fs d K0 K1 K2 ∧
        ∀ r ∈ Icc tau s, ∀ y, c y r = d (phi y) r := by
    obtain ⟨phi, d, jw, _, hpos, hshift, hd, _, hcd⟩ :=
      hlocal.eK2 T hT hTb (Icc a T) (Or.inl rfl) c hc tau s
        biQ a0z hsT (Icc_subset_Icc biQ.le hsT)
    refine ⟨phi, d, jw, hpos, hshift, ?_, ?_, hcd⟩
    · exact bLl hd tau s Subset.rfl a0z
    · exact tBg cZh hcompact hK0 hK1 hK2 af6
        hd tau s Subset.rfl a0z
  apply tPu F c hc hT hK0 hK1 hK2
  · intro epsilon hepsilon t ht x
    obtain ⟨tau, biQ, bdG⟩ := exists_between ht.1
    obtain ⟨s, hts, hsT⟩ := exists_between ht.2
    obtain ⟨phi, d, jw, hpos, _, hd, hE, hcd⟩ :=
      lC tau s biQ (bdG.trans hts) hsT.le
    exact tPv _ hd (jw.differentiable (by norm_num))
      hpos hcd hE hepsilon ⟨bdG, hts⟩
  · intro epsilon hepsilon t ht x
    obtain ⟨tau, biQ, bdG⟩ := exists_between ht.1
    obtain ⟨s, hts, hsT⟩ := exists_between ht.2
    obtain ⟨phi, d, jw, hpos, _, hd, hE, hcd⟩ :=
      lC tau s biQ (bdG.trans hts) hsT.le
    exact tPw _ hd (jw.differentiable (by norm_num))
      hpos hcd hE hepsilon ⟨bdG, hts⟩
  · intro t ht
    obtain ⟨tau, biQ, bdG⟩ := exists_between ht.1
    obtain ⟨s, hts, hsT⟩ := exists_between ht.2
    obtain ⟨phi, d, jw, hpos, hshift, hd, hE, hcd⟩ :=
      lC tau s biQ (bdG.trans hts) hsT.le
    exact tPx
      (bkh F tau s (Icc_subset_Icc biQ.le (hsT.le.trans hTb))
        (bdG.trans hts)) hd (jw.of_le (by norm_num)) hpos hshift hcd hE ⟨bdG, hts⟩
  · intro t ht
    obtain ⟨tau, biQ, bdG⟩ := exists_between ht.1
    obtain ⟨s, hts, hsT⟩ := exists_between ht.2
    obtain ⟨phi, d, jw, hpos, hshift, hd, hE, hcd⟩ :=
      lC tau s biQ (bdG.trans hts) hsT.le
    exact tPy _ hd (jw.of_le (by norm_num))
      hpos hshift hcd hE ⟨bdG, hts⟩
  · intro s t hs ht hst
    obtain ⟨tau, biQ, a0z⟩ := exists_between hs.1
    obtain ⟨phi, d, jw, hpos, hshift, hd, hE, hcd⟩ :=
      lC tau t biQ (a0z.trans_le hst) ht.2.le
    exact tPz _ hd (jw.of_le (by norm_num))
      hpos hshift hcd hE ⟨a0z.le, hst⟩ ⟨(a0z.trans_le hst).le, le_rfl⟩ hst
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b T : ℝ} (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
  (hc : akG F c (Icc a T))
include hc
theorem ojt {t : ℝ} (ht : t ∈ Icc a T) :
    Function.Periodic (oc F c t) c9 := by
  have hv := grO
    ((hc.wA_regular t ht).mdifferentiable (by norm_num)) (hc.periodic t ht)
  intro x
  have hvx : jV (fun y => c y t) (x + c9) =
      jV (fun y => c y t) x := hv x
  have hcx : c (x + c9) t = c x t := hc.periodic t ht x
  change (F.metric t).cV (c (x + c9) t)
      (jV (fun y => c y t) (x + c9)) =
    (F.metric t).cV (c x t) (jV (fun y => c y t) x)
  erw [hvx, hcx]
theorem jq3 (hlocal : b46 F)
    {t : ℝ} (ht : t ∈ Ioo a T) :
    Qg ℝ 1 (oc F c t) ∧ Qg ℝ 2 (abB F c t) ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        Qg ℝ 2 (ati F c epsilon t) := by
  have hT : a < T := ht.1.trans ht.2
  have hTb : T ≤ b := (hc.aIH ⟨hT.le, le_rfl⟩).2
  obtain ⟨tau, biQ, bdG⟩ := exists_between ht.1
  obtain ⟨s, hts, hsT⟩ := exists_between ht.2
  have a0z := bdG.trans hts
  have hsub : Icc tau s ⊆ Icc a b := Icc_subset_Icc biQ.le (hsT.le.trans hTb)
  let Fs := bkh F tau s hsub a0z
  obtain ⟨phi, d, jw, _, hpos, _, hd, _, hcd⟩ :=
    hlocal.eK2 T hT hTb (Icc a T) (Or.inl rfl) c hc tau s
      biQ a0z hsT.le (Icc_subset_Icc biQ.le hsT.le)
  have hdM : aeE Fs d := bLl hd tau s Subset.rfl a0z
  have ht' : t ∈ Icc tau s := ⟨bdG.le, hts.le⟩
  exact ⟨tPG Fs hdM jw hpos ht' (hcd t ht'),
    okN Fs hdM jw hpos ⟨bdG, hts⟩ (hcd t ht'),
    fun _ hepsilon => tPH Fs hdM jw hpos
      ⟨bdG, hts⟩ (hcd t ht') hepsilon⟩
theorem k0C (hlocal : b46 F)
    (hT : a < T) {t : ℝ} (ht : t ∈ Icc a T) :
    Function.Periodic (abB F c t) c9 := by
  have hTb : T ≤ b := (hc.aIH ⟨hT.le, le_rfl⟩).2
  have hinterior (r : ℝ) (hr : r ∈ Ioo a T) :
      Function.Periodic (abB F c r) c9 := by
    obtain ⟨tau, biQ, h4a⟩ := exists_between hr.1
    obtain ⟨s, hrs, hsT⟩ := exists_between hr.2
    have a0z := h4a.trans hrs
    have hsub : Icc tau s ⊆ Icc a b := Icc_subset_Icc biQ.le (hsT.le.trans hTb)
    let Fs := bkh F tau s hsub a0z
    obtain ⟨phi, d, jw, _, hpos, hshift, hd, _, hcd⟩ :=
      hlocal.eK2 T hT hTb (Icc a T) (Or.inl rfl) c hc tau s
        biQ a0z hsT.le (Icc_subset_Icc biQ.le hsT.le)
    have hdM : aeE Fs d := bLl hd tau s Subset.rfl a0z
    have hr' : r ∈ Icc tau s := ⟨h4a.le, hrs.le⟩
    have heq (x : ℝ) := k1F Fs hdM
      (jw.differentiable (by norm_num)) hpos hr' (hcd r hr') (x := x)
    intro x
    change abB Fs c r (x + c9) = abB Fs c r x
    rw [heq, heq, hshift, oY.fcY Fs d hdM ⟨h4a, hrs⟩]
  have hcont (x : ℝ) : Qi (fun s => abB F c s x) (Icc a T) :=
    (h1Y F c hc hT).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨mem_univ _, hs⟩)
  intro x
  have heq : EqOn (fun s => abB F c s (x + c9))
      (fun s => abB F c s x) (Ioo a T) :=
    fun s hs => hinterior s hs x
  exact heq.of_subset_closure (hcont (x + c9)) (hcont x)
    Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht
theorem tM7 (hlocal : b46 F)
    (hT : a < T) (epsilon : ℝ) {t : ℝ} (ht : t ∈ Icc a T) :
    Function.Periodic (ati F c epsilon t) c9 := by
  intro x
  simp only [ati, k0C F c hc hlocal hT ht x]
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
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
set_option maxHeartbeats 800000 in
theorem ojP [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (m j : Nat)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let J := fun i y => abb F c i t y
    let K : Nat → (y : ℝ) → TangentSpace (𝓡 n) (c y t) := fun i =>
      match i with
      | 0 => afv F c t
      | r + 1 => J r
    let A := fun y => ajm F c t y + abB F c t y
    let Q := adf D (fun s => c x s)
      (fun s => abb F c m s x) t - J (m + 2) x
    let E :=
      bfm F c D.wX
        (cfB m) t (J j) x +
      bfm F c D.v9
        (cfC m) t (J j) x
    (F.metric t).inner (c x t) Q (J j x) =
      ∑ r ∈ Finset.range (m + 2),
        ((m + 2).choose (r + 1) : ℝ) *
          ((ab4 F c t)^[r]) A x *
          (F.metric t).inner (c x t) (K (m + 1 - r) x) (J j x) + E := by
  classical
  let D := F.connection t
  let J : Nat → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun i z => abb F c i z.2 z.1
  let K : Nat → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := fun i z =>
    match i with
    | 0 => afv F c z.2 z.1
    | r + 1 => J r z
  let A := fun y => ajm F c t y + abB F c t y
  let Ar := fun r => ((ab4 F c t)^[r]) A
  let v := oc F c t
  let T : Nat → (y : ℝ) → TangentSpace (𝓡 n) (c y t) := fun i y =>
    adf D (fun s => c y s)
      (fun s => J i (y, s)) t
  let Q : Nat → (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
    fun i y => T i y - J (i + 2) (y, t)
  let P := fun i j y => (F.metric t).inner (c y t) (K i (y, t)) (J j (y, t))
  let E := fun i j y =>
    bfm F c D.wX
      (cfB i) t (fun z => J j (z, t)) y +
    bfm F c D.v9
      (cfC i) t (fun z => J j (z, t)) y
  let Ed := fun i j y =>
    bfm F c D.wX
      (b9T (cfB i))
      t (fun z => J j (z, t)) y +
    bfm F c D.v9
      (b9T (cfC i))
      t (fun z => J j (z, t)) y
  let row := fun i j y => ∑ r ∈ Finset.range (i + 2),
    ((i + 2).choose (r + 1) : ℝ) * Ar r y * P (i + 1 - r) j y
  have hv (y : ℝ) : v y ≠ 0 :=
    (aDl F c hc (Ioo_subset_Icc_self ht) y).ne'
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hJ (i : Nat) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, J i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := u9.bsO F c hc i
  have hK (i : Nat) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, K i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    cases i with
    | zero => exact czy F c hc
    | succ i => exact hJ i
  have fIi (i : Nat) (y : ℝ) :
      arh F c t (fun z => K i (z, t)) y = K (i + 1) (y, t) := by
    cases i <;> rfl
  have hs (y : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun z : ℝ => (z, t)) y :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have aak (y : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun z => c z t) y :=
    ((hc.aoa.contMDiffAt (hopen.mem_nhds ⟨mem_univ y, ht⟩)).mdifferentiableAt
      (by simp)).comp y (hs y)
  have hJs (i : Nat) (y : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun z => (⟨c z t, J i (z, t)⟩ : TangentBundle (𝓡 n) M)) y :=
    (((hJ i).contMDiffAt (hopen.mem_nhds ⟨mem_univ y, ht⟩)).mdifferentiableAt
      (by simp)).comp y (hs y)
  have hKs (i : Nat) (y : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun z => (⟨c z t, K i (z, t)⟩ : TangentBundle (𝓡 n) M)) y :=
    (((hK i).contMDiffAt (hopen.mem_nhds ⟨mem_univ y, ht⟩)).mdifferentiableAt
      (by simp)).comp y (hs y)
  have hpair (Y Z : (y : ℝ) → TangentSpace (𝓡 n) (c y t)) (y : ℝ)
      (hY : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun z => (⟨c z t, Y z⟩ : TangentBundle (𝓡 n) M)) y)
      (hZ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun z => (⟨c z t, Z z⟩ : TangentBundle (𝓡 n) M)) y) :
      HasDerivAt (fun z => (F.metric t).inner (c z t) (Y z) (Z z))
        (v y * ((F.metric t).inner (c y t) (arh F c t Y y) (Z y) +
          (F.metric t).inner (c y t) (Y y) (arh F c t Z y))) y := by
    apply (bSs D (aak y) hY hZ).congr_deriv
    simp only [arh, map_smul, smul_apply, smul_eq_mul]
    change _ + _ = v y * ((v y)⁻¹ * _ + (v y)⁻¹ * _)
    dsimp only [D]
    field_simp [hv y]
  have hP (i j : Nat) (y : ℝ) : HasDerivAt (P i j)
      (v y * (P (i + 1) j y + P i (j + 1) y)) y := by
    have h := hpair (fun z => K i (z, t)) (fun z => J j (z, t)) y (hKs i y) (hJs j y)
    rw [fIi] at h
    exact h
  have hQ (i j : Nat) (y : ℝ) :
      HasDerivAt (fun z => (F.metric t).inner (c z t) (Q i z) (J j (z, t)))
        (v y * ((F.metric t).inner (c y t) (arh F c t (Q i) y)
          (J j (y, t)) + (F.metric t).inner (c y t) (Q i y) (J (j + 1) (y, t)))) y := by
    have k0O := h2J D c (J i)
      hopen hc.aoa (hJ i)
    have hTs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun z => (⟨c z t, T i z⟩ : TangentBundle (𝓡 n) M)) y :=
      ((k0O.contMDiffAt (hopen.mem_nhds ⟨mem_univ y, ht⟩)).mdifferentiableAt
        (by simp)).comp y (hs y)
    have hQs : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun z => (⟨c z t, Q i z⟩ : TangentBundle (𝓡 n) M)) y := by
      have gsp := hJs (i + 2) y
      rw [mdifferentiableAt_totalSpace] at hTs gsp ⊢
      refine ⟨hTs.1, ?_⟩
      let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (c y t)
      have iJ : ∀ᶠ z in 𝓝 y, c z t ∈ e.baseSet :=
        hTs.1.continuousAt (e.open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' (c y t)))
      apply (hTs.2.sub gsp.2).congr_of_eventuallyEq
      filter_upwards [iJ] with z hz
      change (e ⟨c z t, T i z - J (i + 2) (z, t)⟩).2 =
        (e ⟨c z t, T i z⟩).2 - (e ⟨c z t, J (i + 2) (z, t)⟩).2
      simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hz] using
        (e.continuousLinearMapAt ℝ (c z t)).map_sub (T i z) (J (i + 2) (z, t))
    exact hpair (Q i) (fun z => J j (z, t)) y hQs (hJs j y)
  have ojQ (r : Nat) : Ar (r + 1) = fun y => (v y)⁻¹ * deriv (Ar r) y := by
    funext y
    simp only [Ar, Function.iterate_succ_apply', ab4, v]
  have hAr (r : Nat) : ContDiff ℝ ∞ (Ar r) := by
    have hA : ContDiff ℝ ∞ A :=
      (czi F c hc).comp_contDiff
        (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
    have tNA : ContDiff ℝ ∞ v :=
      (bqj F c hc).comp_contDiff
        (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
    induction r with
    | zero => exact hA
    | succ r ih =>
      rw [ojQ]
      exact (tNA.inv hv).mul (contDiff_infty_iff_deriv.mp ih).2
  have tNB (r : Nat) (y : ℝ) : HasDerivAt (Ar r) (v y * Ar (r + 1) y) y := by
    apply (((hAr r).differentiable (by simp)) y).hasDerivAt.congr_deriv
    rw [ojQ]
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (hv y), one_mul]
  have hED (i j : Nat) (y : ℝ) :
      HasDerivAt (E i j) (v y * (Ed i j y + E i (j + 1) y)) y := by
    have hR := (k0Z F c hc D.wX
      (M04.isSmoothCovariantTensor_riemannEvaluation D)
      (cfB i) (J j) (hJ j) ht y).1
    have m5 := (k0Z F c hc D.v9
      (M04.isSmoothCovariantTensor_ricciEvaluation D)
      (cfC i) (J j) (hJ j) ht y).1
    have h3o : arh F c t (fun z => J j (z, t)) =
        (fun z => J (j + 1) (z, t)) := rfl
    rw [h3o] at hR m5
    apply (hR.add m5).congr_deriv
    change v y * (_ + _) + v y * (_ + _) = v y * ((_ + _) + (_ + _))
    ring
  have hRm (r j : Nat) (y : ℝ) :
      bmu F c D.wX
        ⟨0, 2, ![1, 0, 0, r]⟩ t (fun z => J j (z, t)) y =
      D.jW (c y t) (J 0 (y, t)) (K 0 (y, t))
        (J j (y, t)) (K r (y, t)) := by
    change D.wX (c y t)
      (fun i : Fin 4 => if i = 2 then J j (y, t) else K (![1, 0, 0, r] i) (y, t)) = _
    simp [aO.wX, K]
  have k00 (p q j : Nat) (y : ℝ) :
      bmu F c D.v9
        ⟨1, 2, ![p, q, 0]⟩ t (fun z => J j (z, t)) y =
      D.j7 D.v9 (c y t)
        ![K p (y, t), K q (y, t), J j (y, t)] := by
    change D.j7 D.v9 (c y t)
      (fun i : Fin 3 => if i = 2 then J j (y, t) else K (![p, q, 0] i) (y, t)) = _
    congr 1
    funext i
    fin_cases i <;> simp
  have ojR (p q j : Nat) (y : ℝ) :
      bmu F c D.v9
        ⟨1, 0, ![0, p, q]⟩ t (fun z => J j (z, t)) y =
      D.j7 D.v9 (c y t)
        ![J j (y, t), K p (y, t), K q (y, t)] := by
    change D.j7 D.v9 (c y t)
      (fun i : Fin 3 => if i = 0 then J j (y, t) else K (![0, p, q] i) (y, t)) = _
    congr 1
    funext i
    fin_cases i <;> simp
  have bqq (j : Nat) (y : ℝ) : E 0 j y =
      D.jW (c y t) (J 0 (y, t)) (K 0 (y, t)) (J j (y, t)) (K 0 (y, t)) -
      2 * D.j7 D.v9 (c y t)
        ![K 0 (y, t), K 0 (y, t), J j (y, t)] +
      D.j7 D.v9 (c y t)
        ![J j (y, t), K 0 (y, t), K 0 (y, t)] := by
    simp only [E, cfB, cfC,
      bfm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul, add_zero]
    rw [hRm, k00, ojR]
    ring
  have tNC (i j : Nat) (y : ℝ) : E (i + 1) j y = Ed i j y +
      D.jW (c y t) (J 0 (y, t)) (K 0 (y, t)) (J j (y, t)) (J i (y, t)) -
      D.j7 D.v9 (c y t)
        ![K 0 (y, t), J i (y, t), J j (y, t)] -
      D.j7 D.v9 (c y t)
        ![J i (y, t), K 0 (y, t), J j (y, t)] +
      D.j7 D.v9 (c y t)
        ![J j (y, t), K 0 (y, t), J i (y, t)] := by
    simp only [E, cfB, cfC,
      bfm, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, add_zero]
    rw [hRm, k00, k00, ojR]
    dsimp only [Ed, bfm, K]
    ring
  have hrow (i : Nat) (U V : Nat → ℝ) :
      (∑ r ∈ Finset.range (i + 2), ((i + 2).choose (r + 1) : ℝ) *
        (U (r + 1) * V (i + 1 - r) + U r * V (i + 2 - r))) +
          U 0 * V (i + 2) =
      ∑ r ∈ Finset.range (i + 3), ((i + 3).choose (r + 1) : ℝ) * U r * V (i + 2 - r) := by
    have hshift :
        (∑ r ∈ Finset.range (i + 2), ((i + 2).choose (r + 1) : ℝ) *
          U (r + 1) * V (i + 1 - r)) + U 0 * V (i + 2) =
        ∑ r ∈ Finset.range (i + 3), ((i + 2).choose r : ℝ) * U r * V (i + 2 - r) := by
      conv_rhs => rw [show i + 3 = (i + 2) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [show i + 2 - (r + 1) = i + 1 - r by omega]
    have hext :
        (∑ r ∈ Finset.range (i + 2), ((i + 2).choose (r + 1) : ℝ) * U r * V (i + 2 - r)) =
        ∑ r ∈ Finset.range (i + 3), ((i + 2).choose (r + 1) : ℝ) * U r * V (i + 2 - r) := by
      conv_rhs => rw [show i + 3 = (i + 2) + 1 by omega, Finset.sum_range_succ]
      simp only [Nat.choose_eq_zero_of_lt (by omega : i + 2 < i + 2 + 1),
        Nat.cast_zero, zero_mul, add_zero]
    calc
      _ = ((∑ r ∈ Finset.range (i + 2), ((i + 2).choose (r + 1) : ℝ) *
          U (r + 1) * V (i + 1 - r)) + U 0 * V (i + 2)) +
          ∑ r ∈ Finset.range (i + 2), ((i + 2).choose (r + 1) : ℝ) * U r * V (i + 2 - r) := by
        simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
        ring
      _ = _ := by
        rw [hshift, hext, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        rw [show i + 3 = (i + 2) + 1 by omega,
          Nat.choose_succ_succ' (i + 2) r, Nat.cast_add]
        ring
  have tND (i : Nat) (y : ℝ) :
      ((match i with
        | 0 => afv F c t
        | r + 1 => fun z => abb F c r t z) y) = K i (y, t) := by
    cases i <;> rfl
  dsimp only
  simp only [tND]
  change (F.metric t).inner (c x t) (Q m x) (J j (x, t)) = row m j x + E m j x
  induction m generalizing j x with
  | zero =>
    have hbase := grx F c hc ht x (J j (x, t))
    change (F.metric t).inner (c x t) (T 0 x) (J j (x, t)) =
      (F.metric t).inner (c x t) (J 2 (x, t)) (J j (x, t)) +
      2 * A x * P 1 j x + Ar 1 x * P 0 j x +
      D.jW (c x t) (J 0 (x, t)) (K 0 (x, t)) (J j (x, t)) (K 0 (x, t)) -
      2 * D.j7 D.v9 (c x t)
        ![K 0 (x, t), K 0 (x, t), J j (x, t)] +
      D.j7 D.v9 (c x t)
        ![J j (x, t), K 0 (x, t), K 0 (x, t)] at hbase
    rw [bqq]
    simp only [Q, Nat.zero_add, map_sub, sub_apply]
    rw [hbase]
    norm_num [row, Finset.sum_range_succ, Ar, Function.iterate_zero_apply]
    ring
  | succ m ih =>
    let L : ℝ := (F.metric t).inner (c x t) (arh F c t (Q m) x) (J j (x, t))
    let R : ℝ := ∑ r ∈ Finset.range (m + 2), ((m + 2).choose (r + 1) : ℝ) *
      (Ar (r + 1) x * P (m + 1 - r) j x + Ar r x * P (m + 2 - r) j x)
    have tNE : HasDerivAt (row m j) (v x * (R + row m (j + 1) x)) x := by
      have hsum := HasDerivAt.fun_sum (u := Finset.range (m + 2)) (fun r _ =>
        ((tNB r x).mul (hP (m + 1 - r) j x)).const_mul
          ((m + 2).choose (r + 1) : ℝ))
      have tNF : row m j = fun y => ∑ r ∈ Finset.range (m + 2),
          ((m + 2).choose (r + 1) : ℝ) * (Ar r y * P (m + 1 - r) j y) := by
        funext y
        dsimp only [row]
        apply Finset.sum_congr rfl
        intro r _
        exact mul_assoc _ _ _
      simp only [Pi.mul_apply] at hsum
      rw [← tNF] at hsum
      apply hsum.congr_deriv
      change (∑ r ∈ Finset.range (m + 2), ((m + 2).choose (r + 1) : ℝ) *
        ((v x * Ar (r + 1) x) * P (m + 1 - r) j x +
          Ar r x * (v x * (P (m + 1 - r + 1) j x + P (m + 1 - r) (j + 1) x)))) = _
      dsimp only [R, row]
      conv_rhs => rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hrange := Finset.mem_range.mp hr
      rw [show m + 1 - r + 1 = m + 2 - r by omega]
      ring
    have hright : HasDerivAt (fun y => row m j y + E m j y)
        (v x * (R + row m (j + 1) x + Ed m j x + E m (j + 1) x)) x := by
      apply (tNE.add (hED m j x)).congr_deriv
      ring
    have hfun : (fun y => (F.metric t).inner (c y t) (Q m y) (J j (y, t))) =
        (fun y => row m j y + E m j y) := funext (ih j)
    have hleft := hQ m j x
    rw [hfun] at hleft
    have hder := hleft.unique hright
    change v x * (L + (F.metric t).inner (c x t) (Q m x) (J (j + 1) (x, t))) =
      v x * (R + row m (j + 1) x + Ed m j x + E m (j + 1) x) at hder
    have hcancel := mul_left_cancel₀ (hv x) hder
    rw [ih (j + 1) x] at hcancel
    have hL : L = R + Ed m j x := by linarith only [hcancel]
    have hnext := tNr F c hc m ht x (J j (x, t))
    change (F.metric t).inner (c x t) (Q (m + 1) x) (J j (x, t)) =
      L + A x * P (m + 2) j x +
      D.jW (c x t) (J 0 (x, t)) (K 0 (x, t)) (J j (x, t)) (J m (x, t)) -
      D.j7 D.v9 (c x t)
        ![K 0 (x, t), J m (x, t), J j (x, t)] -
      D.j7 D.v9 (c x t)
        ![J m (x, t), K 0 (x, t), J j (x, t)] +
      D.j7 D.v9 (c x t)
        ![J j (x, t), K 0 (x, t), J m (x, t)] at hnext
    have ojS := hrow m (fun r => Ar r x) (fun i => P i j x)
    change R + A x * P (m + 2) j x = row (m + 1) j x at ojS
    rw [hnext, hL, tNC]
    linarith only [ojS]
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
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ojG [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (j : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let R := D.wX
    let T := D.j7 D.v9
    let U := D.j7 T
    let J := D.j7 R
    let S := afv F c t x
    let H := abb F c 0 t x
    let B := abb F c 1 t x
    let Z := abb F c j t x
    let A := fun y => ajm F c t y + abB F c t y
    let E := J (c x t) ![S, H, S, Z, S] + R (c x t) ![B, S, Z, S] +
      2 * R (c x t) ![H, S, Z, H] - 2 * U (c x t) ![S, S, S, Z] +
      U (c x t) ![S, Z, S, S] - 3 * T (c x t) ![H, S, Z] -
      3 * T (c x t) ![S, H, Z] + 3 * T (c x t) ![Z, S, H]
    (F.metric t).inner (c x t)
        (adf D (fun s => c x s)
          (fun s => abb F c 1 s x) t) Z =
      (F.metric t).inner (c x t) (abb F c 3 t x) Z +
        3 * A x * (F.metric t).inner (c x t) B Z +
        3 * ab4 F c t A x * (F.metric t).inner (c x t) H Z +
        am2 F c t A x * (F.metric t).inner (c x t) S Z + E := by
  let D := F.connection t
  let R := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let J := D.j7 R
  let S : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => afv F c z.2 z.1
  let H : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 0 z.2 z.1
  let B : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 1 z.2 z.1
  let C : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 2 z.2 z.1
  let Z : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c j z.2 z.1
  let W : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c (j + 1) z.2 z.1
  let Y : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := fun z =>
    adf D (fun s => c z.1 s) (fun s => H (z.1, s)) z.2
  let A : ℝ → ℝ := fun y => ajm F c t y + abB F c t y
  let As := ab4 F c t A
  let N : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (H (y, t)) (Z (y, t))
  let P : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (S (y, t)) (Z (y, t))
  let CP : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (C (y, t)) (Z (y, t))
  let L : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (Y (y, t)) (Z (y, t))
  let beta := (F.metric t).inner (c x t) (B (x, t)) (Z (x, t))
  let oF := (F.metric t).inner (c x t) (C (x, t)) (W (x, t))
  let EZ : ℝ → ℝ := fun y => R (c y t) ![H (y, t), S (y, t), Z (y, t), S (y, t)] -
    2 * T (c y t) ![S (y, t), S (y, t), Z (y, t)] +
    T (c y t) ![Z (y, t), S (y, t), S (y, t)]
  let EW := R (c x t) ![H (x, t), S (x, t), W (x, t), S (x, t)] -
    2 * T (c x t) ![S (x, t), S (x, t), W (x, t)] +
    T (c x t) ![W (x, t), S (x, t), S (x, t)]
  let E0s := J (c x t) ![S (x, t), H (x, t), S (x, t), Z (x, t), S (x, t)] +
    R (c x t) ![B (x, t), S (x, t), Z (x, t), S (x, t)] +
    R (c x t) ![H (x, t), S (x, t), Z (x, t), H (x, t)] -
    2 * U (c x t) ![S (x, t), S (x, t), S (x, t), Z (x, t)] +
    U (c x t) ![S (x, t), Z (x, t), S (x, t), S (x, t)] -
    2 * T (c x t) ![H (x, t), S (x, t), Z (x, t)] -
    2 * T (c x t) ![S (x, t), H (x, t), Z (x, t)] +
    2 * T (c x t) ![Z (x, t), S (x, t), H (x, t)]
  let E := J (c x t) ![S (x, t), H (x, t), S (x, t), Z (x, t), S (x, t)] +
    R (c x t) ![B (x, t), S (x, t), Z (x, t), S (x, t)] +
    2 * R (c x t) ![H (x, t), S (x, t), Z (x, t), H (x, t)] -
    2 * U (c x t) ![S (x, t), S (x, t), S (x, t), Z (x, t)] +
    U (c x t) ![S (x, t), Z (x, t), S (x, t), S (x, t)] -
    3 * T (c x t) ![H (x, t), S (x, t), Z (x, t)] -
    3 * T (c x t) ![S (x, t), H (x, t), Z (x, t)] +
    3 * T (c x t) ![Z (x, t), S (x, t), H (x, t)]
  change (F.metric t).inner (c x t)
      (adf D (fun s => c x s)
        (fun s => abb F c 1 s x) t) (Z (x, t)) =
    (F.metric t).inner (c x t) (abb F c 3 t x) (Z (x, t)) +
      3 * A x * beta + 3 * As x * N x + am2 F c t A x * P x + E
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hS := czy F c hc
  have hH := u9.bsO F c hc 0
  have hC := u9.bsO F c hc 2
  have hZ := u9.bsO F c hc j
  have hY := h2J D c H hopen hc.aoa hH
  have hA : ContDiff ℝ ∞ A :=
    (czi F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hv : ContDiff ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hAs : ContDiff ℝ ∞ As :=
    (hv.inv (fun y => (aDl F c hc (Ioo_subset_Icc_self ht) y).ne')).mul
      (contDiff_infty_iff_deriv.mp hA).2
  have hN : ContDiff ℝ ∞ N :=
    (clf F c hc.aoa H Z hH hZ).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hP : ContDiff ℝ ∞ P :=
    (clf F c hc.aoa S Z hS hZ).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hCP : ContDiff ℝ ∞ CP :=
    (clf F c hc.aoa C Z hC hZ).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have aEL := tNv F c hc j ht x
  change DifferentiableAt ℝ EZ x ∧ ab4 F c t EZ x = EW + E0s at aEL
  have aro (y : ℝ) : L y = CP y + 2 * A y * N y + As y * P y + EZ y := by
    have h := grx F c hc ht y (Z (y, t))
    change L y = CP y + 2 * A y * N y + As y * P y +
      R (c y t) ![H (y, t), S (y, t), Z (y, t), S (y, t)] -
      2 * T (c y t) ![S (y, t), S (y, t), Z (y, t)] +
      T (c y t) ![Z (y, t), S (y, t), S (y, t)] at h
    dsimp only [EZ]
    linarith only [h]
  have gnB : (F.metric t).inner (c x t) (Y (x, t)) (W (x, t)) =
      oF + 2 * A x * (F.metric t).inner (c x t) (H (x, t)) (W (x, t)) +
        As x * (F.metric t).inner (c x t) (S (x, t)) (W (x, t)) + EW := by
    have h := grx F c hc ht x (W (x, t))
    change (F.metric t).inner (c x t) (Y (x, t)) (W (x, t)) =
      oF + 2 * A x * (F.metric t).inner (c x t) (H (x, t)) (W (x, t)) +
        As x * (F.metric t).inner (c x t) (S (x, t)) (W (x, t)) +
        R (c x t) ![H (x, t), S (x, t), W (x, t), S (x, t)] -
        2 * T (c x t) ![S (x, t), S (x, t), W (x, t)] +
        T (c x t) ![W (x, t), S (x, t), S (x, t)] at h
    dsimp only [EW]
    linarith only [h]
  have hRHS : ab4 F c t
      (fun y => CP y + 2 * A y * N y + As y * P y + EZ y) x =
      ab4 F c t CP x + 2 * As x * N x +
        2 * A x * ab4 F c t N x +
        am2 F c t A x * P x +
        As x * ab4 F c t P x + ab4 F c t EZ x := by
    have hd : HasDerivAt (fun y => CP y + 2 * A y * N y + As y * P y + EZ y)
        (deriv CP x + (2 * deriv A x * N x + 2 * A x * deriv N x) +
          (deriv As x * P x + As x * deriv P x) + deriv EZ x) x :=
      ((((hCP.differentiable (by simp) x).hasDerivAt.add
        (((hA.differentiable (by simp) x).hasDerivAt.const_mul 2).mul
          (hN.differentiable (by simp) x).hasDerivAt)).add
        ((hAs.differentiable (by simp) x).hasDerivAt.mul
          (hP.differentiable (by simp) x).hasDerivAt)).add aEL.1.hasDerivAt)
    rw [ab4, hd.deriv]
    dsimp only [As, am2, ab4]
    ring
  have h3F := cPY F c hc C Z hC hZ ht x
  change ab4 F c t CP x =
    (F.metric t).inner (c x t) (abb F c 3 t x) (Z (x, t)) + oF at h3F
  have h3G := cPY F c hc H Z hH hZ ht x
  change ab4 F c t N x =
    beta + (F.metric t).inner (c x t) (H (x, t)) (W (x, t)) at h3G
  have h3H := cPY F c hc S Z hS hZ ht x
  change ab4 F c t P x =
    N x + (F.metric t).inner (c x t) (S (x, t)) (W (x, t)) at h3H
  have fIK := cPY F c hc Y Z hY hZ ht x
  change ab4 F c t L x =
    (F.metric t).inner (c x t) (arh F c t (fun y => Y (y, t)) x)
      (Z (x, t)) + (F.metric t).inner (c x t) (Y (x, t)) (W (x, t)) at fIK
  rw [show L = (fun y => CP y + 2 * A y * N y + As y * P y + EZ y) from funext aro,
    hRHS, h3F, h3G, h3H, aEL.2] at fIK
  have ag1 : (F.metric t).inner (c x t)
      (arh F c t (fun y => Y (y, t)) x) (Z (x, t)) =
      (F.metric t).inner (c x t) (abb F c 3 t x) (Z (x, t)) +
        2 * A x * beta + 3 * As x * N x + am2 F c t A x * P x + E0s := by
    nlinarith only [fIK, gnB]
  have hcomm := h2N F c hc H hH ht x (Z (x, t))
  change (F.metric t).inner (c x t)
      (adf D (fun s => c x s)
        (fun s => abb F c 1 s x) t) (Z (x, t)) =
    (F.metric t).inner (c x t) (arh F c t (fun y => Y (y, t)) x)
      (Z (x, t)) + A x * beta +
      R (c x t) ![H (x, t), S (x, t), Z (x, t), H (x, t)] -
      T (c x t) ![S (x, t), H (x, t), Z (x, t)] -
      T (c x t) ![H (x, t), S (x, t), Z (x, t)] +
      T (c x t) ![Z (x, t), S (x, t), H (x, t)] at hcomm
  rw [ag1] at hcomm
  dsimp only [E0s, E] at hcomm ⊢
  rw [hcomm]
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem k0K [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K : ℝ} (_hK : 0 ≤ K)
    (af6 : awg F K K K)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (aZC : ∀ v : Fin 4 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).v9) (c x t) v| ≤ K) :
    let k := ah2 F c t x
    let q := abB F c t x
    let u := (F.metric t).cV (c x t) (abb F c 1 t x)
    |ab4 F c t (ajm F c t) x| ≤ K * (1 + 2 * k) ∧
      |am2 F c t (ajm F c t) x| ≤
        K * (1 + 5 * k + 2 * u + 2 * q) := by
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let T := D.j7 D.v9
  let U := D.j7 T
  let S := afv F c t x
  let H := abb F c 0 t x
  let B := abb F c 1 t x
  let k := ah2 F c t x
  let q := abB F c t x
  let u := g.cV p B
  have ht' := Ioo_subset_Icc_self ht
  have hS : g.cV p S = 1 := bxQ F c hc ht' x
  have hH : g.cV p H = k := rfl
  have hB : g.cV p B = u := rfl
  have hkq : k ^ 2 = q := bLo F c t x
  have m5 (V W : TangentSpace (𝓡 n) p) :
      |D.e4 p V W| ≤ K * g.cV p V * g.cV p W := by
    have h := bz6 g D.v9
      (M04.isSmoothCovariantTensor_ricciEvaluation D) p
      (fun v hv => af6.e4 t ht' p (v 0) (v 1) (hv 0) (hv 1)) ![V, W]
    simpa [aO.v9, Fin.prod_univ_succ, mul_assoc] using h
  have hT : vX T :=
    M04.aBA D
      (M04.isSmoothCovariantTensor_ricciEvaluation D)
  have cZr (v : Fin 3 → TangentSpace (𝓡 n) p) :
      |T p v| ≤ K * ∏ i, g.cV p (v i) :=
    bz6 g T hT p (af6.e4_derivative t ht' p) v
  have oj1 : |T p ![S, S, S]| ≤ K := by
    simpa [Fin.prod_univ_succ, hS] using cZr ![S, S, S]
  have jri : |T p ![H, S, S]| ≤ K * k := by
    simpa [Fin.prod_univ_succ, hH, hS] using cZr ![H, S, S]
  have oj2 : |T p ![S, H, S]| ≤ K * k := by
    simpa [Fin.prod_univ_succ, hH, hS] using cZr ![S, H, S]
  have oj3 : |U p ![S, S, S, S]| ≤ K := by
    have h := bz6 g U
      (M04.aBA D hT) p aZC
      ![S, S, S, S]
    simpa [Fin.prod_univ_succ, hS] using h
  have hHS : |D.e4 p H S| ≤ K * k := by
    simpa only [hH, hS, mul_one] using m5 H S
  have hBS : |D.e4 p B S| ≤ K * u := by
    simpa only [hB, hS, mul_one] using m5 B S
  have hHH : |D.e4 p H H| ≤ K * q := by
    simpa only [hH, mul_assoc, ← pow_two, hkq] using m5 H H
  have heq := kYg F c hc ht x
  change ab4 F c t (ajm F c t) x =
      T p ![S, S, S] + 2 * D.e4 p H S ∧
    am2 F c t (ajm F c t) x =
      U p ![S, S, S, S] + T p ![H, S, S] + 4 * T p ![S, H, S] +
        2 * D.e4 p B S + 2 * D.e4 p H H at heq
  change |ab4 F c t (ajm F c t) x| ≤ K * (1 + 2 * k) ∧
    |am2 F c t (ajm F c t) x| ≤
      K * (1 + 5 * k + 2 * u + 2 * q)
  rw [heq.1, heq.2]
  constructor
  · apply abs_le.mpr
    constructor
    · nlinarith only [(abs_le.mp oj1).1, (abs_le.mp hHS).1]
    · nlinarith only [(abs_le.mp oj1).2, (abs_le.mp hHS).2]
  · apply abs_le.mpr
    constructor
    · nlinarith only [(abs_le.mp oj3).1, (abs_le.mp jri).1,
        (abs_le.mp oj2).1, (abs_le.mp hBS).1, (abs_le.mp hHH).1]
    · nlinarith only [(abs_le.mp oj3).2, (abs_le.mp jri).2,
        (abs_le.mp oj2).2, (abs_le.mp hBS).2, (abs_le.mp hHH).2]
theorem ojW [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K : ℝ} (_hK : 0 ≤ K)
    (af6 : awg F K K K)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (bFf : ∀ v : Fin 5 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          (F.connection t).wX (c x t) v| ≤ K)
    (aZC : ∀ v : Fin 4 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).v9) (c x t) v| ≤ K) :
    let D := F.connection t
    let Rm := D.wX
    let T := D.j7 D.v9
    let U := D.j7 T
    let J := D.j7 Rm
    let S := afv F c t x
    let H := abb F c 0 t x
    let B := abb F c 1 t x
    let q := abB F c t x
    let k := ah2 F c t x
    let beta := aiN F c 1 t x
    let u := (F.metric t).cV (c x t) B
    |J (c x t) ![S, H, S, B, S] + Rm (c x t) ![B, S, B, S] +
      2 * Rm (c x t) ![H, S, B, H] - 2 * U (c x t) ![S, S, S, B] +
      U (c x t) ![S, B, S, S] - 3 * T (c x t) ![H, S, B] -
      3 * T (c x t) ![S, H, B] + 3 * T (c x t) ![B, S, H]| ≤
        K * beta + K * (2 * q + 10 * k + 3) * u := by
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let Rm := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let J := D.j7 Rm
  let S := afv F c t x
  let H := abb F c 0 t x
  let B := abb F c 1 t x
  let k := ah2 F c t x
  let q := abB F c t x
  let beta := aiN F c 1 t x
  let u := g.cV p B
  have ht' := Ioo_subset_Icc_self ht
  have hS : g.cV p S = 1 := bxQ F c hc ht' x
  have hH : g.cV p H = k := rfl
  have hB : g.cV p B = u := rfl
  have hkq : k ^ 2 = q := bLo F c t x
  have aam : 0 ≤ beta := (g.toRiemannianMetric.toCore p).re_inner_nonneg B
  have hu : u ^ 2 = beta := by
    change (Real.sqrt beta) ^ 2 = beta
    exact Real.sq_sqrt aam
  have hRm : vX Rm := M04.isSmoothCovariantTensor_riemannEvaluation D
  have hT : vX T :=
    M04.aBA D
      (M04.isSmoothCovariantTensor_ricciEvaluation D)
  have oj4 (v : Fin 4 → TangentSpace (𝓡 n) p) :
      |Rm p v| ≤ K * ∏ i, g.cV p (v i) :=
    bz6 g Rm hRm p (af6.cPK t ht' p) v
  have dPb (v : Fin 3 → TangentSpace (𝓡 n) p) :
      |T p v| ≤ K * ∏ i, g.cV p (v i) :=
    bz6 g T hT p (af6.e4_derivative t ht' p) v
  have oj5 (v : Fin 4 → TangentSpace (𝓡 n) p) :
      |U p v| ≤ K * ∏ i, g.cV p (v i) :=
    bz6 g U
      (M04.aBA D hT) p aZC v
  have hJ : |J p ![S, H, S, B, S]| ≤ K * k * u := by
    have h := bz6 g J
      (M04.aBA D hRm) p bFf
      ![S, H, S, B, S]
    simpa [Fin.prod_univ_succ, hS, hH, hB, mul_assoc] using h
  have oj6 : |Rm p ![B, S, B, S]| ≤ K * beta := by
    simpa [Fin.prod_univ_succ, hS, hB, ← pow_two, hu] using oj4 ![B, S, B, S]
  have oj7 : |Rm p ![H, S, B, H]| ≤ K * q * u := by
    have h := oj4 ![H, S, B, H]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one, hS, hH, hB, one_mul] at h
    calc
      _ ≤ K * (k * (u * k)) := h
      _ = K * q * u := by rw [← hkq]; ring
  have oj8 : |U p ![S, S, S, B]| ≤ K * u := by
    simpa [Fin.prod_univ_succ, hS, hB] using oj5 ![S, S, S, B]
  have oj9 : |U p ![S, B, S, S]| ≤ K * u := by
    simpa [Fin.prod_univ_succ, hS, hB] using oj5 ![S, B, S, S]
  have okb : |T p ![H, S, B]| ≤ K * k * u := by
    simpa [Fin.prod_univ_succ, hS, hH, hB, mul_assoc] using dPb ![H, S, B]
  have okc : |T p ![S, H, B]| ≤ K * k * u := by
    simpa [Fin.prod_univ_succ, hS, hH, hB, mul_assoc] using dPb ![S, H, B]
  have okd : |T p ![B, S, H]| ≤ K * k * u := by
    simpa [Fin.prod_univ_succ, hS, hH, hB, mul_assoc, mul_comm, mul_left_comm]
      using dPb ![B, S, H]
  change |J p ![S, H, S, B, S] + Rm p ![B, S, B, S] +
      2 * Rm p ![H, S, B, H] - 2 * U p ![S, S, S, B] +
      U p ![S, B, S, S] - 3 * T p ![H, S, B] -
      3 * T p ![S, H, B] + 3 * T p ![B, S, H]| ≤
    K * beta + K * (2 * q + 10 * k + 3) * u
  apply abs_le.mpr
  constructor
  · nlinarith only [(abs_le.mp hJ).1, (abs_le.mp oj6).1,
      (abs_le.mp oj7).1, (abs_le.mp oj8).2, (abs_le.mp oj9).1,
      (abs_le.mp okb).2, (abs_le.mp okc).2, (abs_le.mp okd).1]
  · nlinarith only [(abs_le.mp hJ).2, (abs_le.mp oj6).2,
      (abs_le.mp oj7).2, (abs_le.mp oj8).1, (abs_le.mp oj9).2,
      (abs_le.mp okb).1, (abs_le.mp okc).1, (abs_le.mp okd).2]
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
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tN7 [T2Space M]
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
    let A := fun y => ajm F c t y + abB F c t y
    let E := J (c x t) ![S, H, S, B, S] + R (c x t) ![B, S, B, S] +
      2 * R (c x t) ![H, S, B, H] - 2 * U (c x t) ![S, S, S, B] +
      U (c x t) ![S, B, S, S] - 3 * T (c x t) ![H, S, B] -
      3 * T (c x t) ![S, H, B] + 3 * T (c x t) ![B, S, H]
    (F.metric t).inner (c x t)
        (adf D (fun s => c x s)
          (fun s => abb F c 1 s x) t) B =
      (F.metric t).inner (c x t) (abb F c 3 t x) B +
        3 * A x * aiN F c 1 t x +
        3 * ab4 F c t A x * (F.metric t).inner (c x t) H B +
        am2 F c t A x * (F.metric t).inner (c x t) S B + E := by
  let D := F.connection t
  let R := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let J := D.j7 R
  let S : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => afv F c z.2 z.1
  let H : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 0 z.2 z.1
  let B : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 1 z.2 z.1
  let C : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 2 z.2 z.1
  let Y : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := fun z =>
    adf D (fun s => c z.1 s) (fun s => H (z.1, s)) z.2
  let A : ℝ → ℝ := fun y => ajm F c t y + abB F c t y
  let As := ab4 F c t A
  let N : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (H (y, t)) (B (y, t))
  let P : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (S (y, t)) (B (y, t))
  let CP : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (C (y, t)) (B (y, t))
  let L : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (Y (y, t)) (B (y, t))
  let beta := aiN F c 1 t x
  let oF := aiN F c 2 t x
  let EB : ℝ → ℝ := fun y => R (c y t) ![H (y, t), S (y, t), B (y, t), S (y, t)] -
    2 * T (c y t) ![S (y, t), S (y, t), B (y, t)] +
    T (c y t) ![B (y, t), S (y, t), S (y, t)]
  let EC := R (c x t) ![H (x, t), S (x, t), C (x, t), S (x, t)] -
    2 * T (c x t) ![S (x, t), S (x, t), C (x, t)] +
    T (c x t) ![C (x, t), S (x, t), S (x, t)]
  let E1 := J (c x t) ![S (x, t), H (x, t), S (x, t), B (x, t), S (x, t)] +
    R (c x t) ![B (x, t), S (x, t), B (x, t), S (x, t)] +
    R (c x t) ![H (x, t), S (x, t), B (x, t), H (x, t)] -
    2 * U (c x t) ![S (x, t), S (x, t), S (x, t), B (x, t)] +
    U (c x t) ![S (x, t), B (x, t), S (x, t), S (x, t)] -
    2 * T (c x t) ![H (x, t), S (x, t), B (x, t)] -
    2 * T (c x t) ![S (x, t), H (x, t), B (x, t)] +
    2 * T (c x t) ![B (x, t), S (x, t), H (x, t)]
  let E := J (c x t) ![S (x, t), H (x, t), S (x, t), B (x, t), S (x, t)] +
    R (c x t) ![B (x, t), S (x, t), B (x, t), S (x, t)] +
    2 * R (c x t) ![H (x, t), S (x, t), B (x, t), H (x, t)] -
    2 * U (c x t) ![S (x, t), S (x, t), S (x, t), B (x, t)] +
    U (c x t) ![S (x, t), B (x, t), S (x, t), S (x, t)] -
    3 * T (c x t) ![H (x, t), S (x, t), B (x, t)] -
    3 * T (c x t) ![S (x, t), H (x, t), B (x, t)] +
    3 * T (c x t) ![B (x, t), S (x, t), H (x, t)]
  change (F.metric t).inner (c x t)
      (adf D (fun s => c x s)
        (fun s => abb F c 1 s x) t) (B (x, t)) =
    (F.metric t).inner (c x t) (abb F c 3 t x) (B (x, t)) +
      3 * A x * beta + 3 * As x * N x + am2 F c t A x * P x + E
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hS := czy F c hc
  have hH := u9.bsO F c hc 0
  have hB := u9.bsO F c hc 1
  have hC := u9.bsO F c hc 2
  have hY := h2J D c H hopen hc.aoa hH
  have hA : ContDiff ℝ ∞ A :=
    (czi F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hv : ContDiff ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hAs : ContDiff ℝ ∞ As :=
    (hv.inv (fun y => (aDl F c hc (Ioo_subset_Icc_self ht) y).ne')).mul
      (contDiff_infty_iff_deriv.mp hA).2
  have hN : ContDiff ℝ ∞ N :=
    (clf F c hc.aoa H B hH hB).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hP : ContDiff ℝ ∞ P :=
    (clf F c hc.aoa S B hS hB).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hCP : ContDiff ℝ ∞ CP :=
    (clf F c hc.aoa C B hC hB).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have aEL := tNw F c hc ht x
  change DifferentiableAt ℝ EB x ∧ ab4 F c t EB x = EC + E1 at aEL
  have aro (y : ℝ) : L y = CP y + 2 * A y * N y + As y * P y + EB y := by
    have h := grx F c hc ht y (B (y, t))
    change L y = CP y + 2 * A y * N y + As y * P y +
      R (c y t) ![H (y, t), S (y, t), B (y, t), S (y, t)] -
      2 * T (c y t) ![S (y, t), S (y, t), B (y, t)] +
      T (c y t) ![B (y, t), S (y, t), S (y, t)] at h
    dsimp only [EB]
    linarith only [h]
  have tOb : (F.metric t).inner (c x t) (Y (x, t)) (C (x, t)) =
      oF + 2 * A x * (F.metric t).inner (c x t) (H (x, t)) (C (x, t)) +
        As x * (F.metric t).inner (c x t) (S (x, t)) (C (x, t)) + EC := by
    have h := grx F c hc ht x (C (x, t))
    change (F.metric t).inner (c x t) (Y (x, t)) (C (x, t)) =
      oF + 2 * A x * (F.metric t).inner (c x t) (H (x, t)) (C (x, t)) +
        As x * (F.metric t).inner (c x t) (S (x, t)) (C (x, t)) +
        R (c x t) ![H (x, t), S (x, t), C (x, t), S (x, t)] -
        2 * T (c x t) ![S (x, t), S (x, t), C (x, t)] +
        T (c x t) ![C (x, t), S (x, t), S (x, t)] at h
    dsimp only [EC]
    linarith only [h]
  have hRHS : ab4 F c t
      (fun y => CP y + 2 * A y * N y + As y * P y + EB y) x =
      ab4 F c t CP x + 2 * As x * N x +
        2 * A x * ab4 F c t N x +
        am2 F c t A x * P x +
        As x * ab4 F c t P x + ab4 F c t EB x := by
    have hd : HasDerivAt (fun y => CP y + 2 * A y * N y + As y * P y + EB y)
        (deriv CP x + (2 * deriv A x * N x + 2 * A x * deriv N x) +
          (deriv As x * P x + As x * deriv P x) + deriv EB x) x :=
      ((((hCP.differentiable (by simp) x).hasDerivAt.add
        (((hA.differentiable (by simp) x).hasDerivAt.const_mul 2).mul
          (hN.differentiable (by simp) x).hasDerivAt)).add
        ((hAs.differentiable (by simp) x).hasDerivAt.mul
          (hP.differentiable (by simp) x).hasDerivAt)).add aEL.1.hasDerivAt)
    rw [ab4, hd.deriv]
    dsimp only [As, am2, ab4]
    ring
  have h3F := cPY F c hc C B hC hB ht x
  change ab4 F c t CP x =
    (F.metric t).inner (c x t) (abb F c 3 t x) (B (x, t)) + oF at h3F
  have h3G := cPY F c hc H B hH hB ht x
  change ab4 F c t N x =
    beta + (F.metric t).inner (c x t) (H (x, t)) (C (x, t)) at h3G
  have h3H := cPY F c hc S B hS hB ht x
  change ab4 F c t P x =
    N x + (F.metric t).inner (c x t) (S (x, t)) (C (x, t)) at h3H
  have fIK := cPY F c hc Y B hY hB ht x
  change ab4 F c t L x =
    (F.metric t).inner (c x t) (arh F c t (fun y => Y (y, t)) x)
      (B (x, t)) + (F.metric t).inner (c x t) (Y (x, t)) (C (x, t)) at fIK
  rw [show L = (fun y => CP y + 2 * A y * N y + As y * P y + EB y) from funext aro,
    hRHS, h3F, h3G, h3H, aEL.2] at fIK
  have ag1 : (F.metric t).inner (c x t)
      (arh F c t (fun y => Y (y, t)) x) (B (x, t)) =
      (F.metric t).inner (c x t) (abb F c 3 t x) (B (x, t)) +
        2 * A x * beta + 3 * As x * N x + am2 F c t A x * P x + E1 := by
    nlinarith only [fIK, tOb]
  have hcomm := h2N F c hc H hH ht x (B (x, t))
  change (F.metric t).inner (c x t)
      (adf D (fun s => c x s)
        (fun s => abb F c 1 s x) t) (B (x, t)) =
    (F.metric t).inner (c x t) (arh F c t (fun y => Y (y, t)) x)
      (B (x, t)) + A x * beta +
      R (c x t) ![H (x, t), S (x, t), B (x, t), H (x, t)] -
      T (c x t) ![S (x, t), H (x, t), B (x, t)] -
      T (c x t) ![H (x, t), S (x, t), B (x, t)] +
      T (c x t) ![B (x, t), S (x, t), H (x, t)] at hcomm
  rw [ag1] at hcomm
  dsimp only [E1, E] at hcomm ⊢
  rw [hcomm]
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
noncomputable def bxU : Nat -> List (Int × aMr 2)
  | 0 => [(1, { order := 0, test := 0, jet := ![0, 0] })]
  | j + 1 =>
      b9T (bxU j) ++
        (bxU j).map (fun q => (q.1, q.2.cHd q.2.test))
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
noncomputable def bWg
    (F : bY n M (Icc a b)) (c : ℝ -> ℝ -> M)
    {k : Nat} (T : r6 n M k)
    (P : List (Int × aMr k)) (t x : ℝ) : ℝ :=
  let K : Nat -> Qh (𝓡 n) (c x t) := fun r =>
    match r with
    | 0 => afv F c t x
    | i + 1 => abb F c i t x
  (P.map (fun q => (q.1 : ℝ) *
    (F.connection t).aaC T q.2.order (c x t)
      (fun i => K (q.2.jet i)))).sum
theorem gsk (j : Nat) :
    (∀ q ∈ bxU j,
      q.2.order + ∑ i, q.2.jet i = j ∧ q.2.order ≤ j) ∧
    aLh (bxU (j + 1)) =
      ((bxU j).map (fun q => q.1.natAbs * (3 + q.2.order))).sum ∧
    aLh (bxU (j + 1)) ≤
      (j + 3) * aLh (bxU j) ∧
    aLh (bxU j) ≤ Nat.factorial (j + 2) := by
  classical
  have aFt (A : aMr 2) (i : Fin (2 + A.order)) :
      ∑ z, (A.cHd i).jet z = (∑ z, A.jet z) + 1 := by
    have hold := Finset.sum_erase_add Finset.univ A.jet (Finset.mem_univ i)
    have hnew := Finset.sum_erase_add Finset.univ
      (Function.update A.jet i (A.jet i + 1)) (Finset.mem_univ i)
    have heq : ∑ z ∈ Finset.univ.erase i, Function.update A.jet i (A.jet i + 1) z =
        ∑ z ∈ Finset.univ.erase i, A.jet z := by
      apply Finset.sum_congr rfl
      intro z hz
      exact Function.update_of_ne (Finset.mem_erase.mp hz).1 _ _
    rw [heq, Function.update_self] at hnew
    change (∑ z, Function.update A.jet i (A.jet i + 1) z) = _
    omega
  have ajQ (A : aMr 2) (B : aMr 2)
      (hB : B ∈ A.cZz) :
      B.order + ∑ i, B.jet i = (A.order + ∑ i, A.jet i) + 1 := by
    rcases List.mem_cons.mp hB with rfl | hB
    · change A.order + 1 +
        (∑ i : Fin ((2 + A.order) + 1), Fin.cons 0 A.jet i) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.zero_add]
      omega
    · obtain ⟨i, _hi, rfl⟩ := List.mem_map.mp hB
      rw [aFt]
      rfl
  have fIG (j : Nat) : ∀ q ∈ bxU j,
      q.2.order + ∑ i, q.2.jet i = j ∧ q.2.order ≤ j := by
    induction j with
    | zero =>
      intro q hq
      have hq := List.mem_singleton.mp hq
      subst q
      exact ⟨by decide, by decide⟩
    | succ j ih =>
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hq
        have h := ajQ r.2 A hA
        have horder := r.2.jqV.2 A hA
        have hi := ih r hr
        change A.order + (∑ i, A.jet i) = j + 1 ∧ A.order ≤ j + 1
        exact ⟨by omega, by omega⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        have hi := ih r hr
        have hs := aFt r.2 r.2.test
        constructor
        · change r.2.order + (∑ i, (r.2.cHd r.2.test).jet i) = j + 1
          rw [aFt]
          omega
        · exact hi.2.trans (Nat.le_succ j)
  have dlZ (z : Int) (P : List (aMr 2)) :
      aLh (P.map (fun A => (z, A))) = z.natAbs * P.length := by
    induction P with
    | nil => simp [aLh]
    | cons A P ih =>
      change z.natAbs + aLh (P.map (fun B => (z, B))) = _
      rw [ih, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  have al5 (P : List (Int × aMr 2)) :
      aLh (b9T P) =
        (P.map (fun q => q.1.natAbs * (2 + q.2.order))).sum := by
    induction P with
    | nil => rfl
    | cons q P ih =>
      change aLh
        (q.2.cZz.map (fun A => (q.1, A)) ++
          b9T P) = _
      rw [show ∀ L R : List (Int × aMr 2),
          aLh (L ++ R) =
            aLh L + aLh R by
        intro L R
        simp only [aLh, List.map_append, List.sum_append]]
      rw [dlZ, q.2.jqV.1, ih]
      rfl
  have hnext (j : Nat) :
      aLh (bxU (j + 1)) =
        ((bxU j).map (fun q => q.1.natAbs * (3 + q.2.order))).sum := by
    change aLh
      (b9T (bxU j) ++ _) = _
    simp only [aLh, List.map_append, List.sum_append,
      List.map_map, Function.comp_def]
    change aLh
      (b9T (bxU j)) +
        aLh (bxU j) = _
    rw [al5]
    generalize bxU j = P
    induction P with
    | nil => rfl
    | cons q P ih =>
      simp only [List.map_cons, List.sum_cons, aLh] at ih ⊢
      nlinarith only [ih]
  have hbound (j : Nat) :
      aLh (bxU (j + 1)) ≤
        (j + 3) * aLh (bxU j) := by
    rw [hnext]
    have hlist (P : List (Int × aMr 2))
        (hP : ∀ q ∈ P, q.2.order ≤ j) :
        (P.map (fun q => q.1.natAbs * (3 + q.2.order))).sum ≤
          (j + 3) * aLh P := by
      induction P with
      | nil => simp [aLh]
      | cons q P ih =>
        have hq := Nat.mul_le_mul_left q.1.natAbs
          (show 3 + q.2.order ≤ j + 3 by have := hP q List.mem_cons_self; omega)
        have hp := ih (fun r hr => hP r (List.mem_cons_of_mem q hr))
        change q.1.natAbs * (3 + q.2.order) +
            (P.map (fun r => r.1.natAbs * (3 + r.2.order))).sum ≤
          (j + 3) * (q.1.natAbs + aLh P)
        calc
          _ ≤ q.1.natAbs * (j + 3) + (j + 3) * aLh P :=
            Nat.add_le_add hq hp
          _ = _ := by ring
    exact hlist _ (fun q hq => (fIG j q hq).2)
  refine ⟨fIG j, hnext j, hbound j, ?_⟩
  induction j with
  | zero => norm_num [bxU, aLh]
  | succ j ih =>
    have h := (hbound j).trans (Nat.mul_le_mul_left (j + 3) ih)
    simpa only [Nat.add_assoc, Nat.factorial_succ] using h
theorem jq9 [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ -> ℝ -> M)
    (hc : aeE F c) (j : Nat)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let f := fun y => bWg F c D.v9
      (bxU j) t y
    ((ab4 F c t)^[j]) (ajm F c t) x = f x ∧
      HasDerivAt f (oc F c t x *
        bWg F c D.v9
          (bxU (j + 1)) t x) x := by
  classical
  let D := F.connection t
  let K : Nat -> (z : ℝ × ℝ) -> TangentSpace (𝓡 n) (c z.1 z.2) := fun i z =>
    match i with
    | 0 => afv F c z.2 z.1
    | r + 1 => abb F c r z.2 z.1
  let ev := fun (A : aMr 2) (y : ℝ) =>
    D.aaC D.v9 A.order (c y t)
      (fun i => K (A.jet i) (y, t))
  have hK (i : Nat) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, K i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    cases i with
    | zero => exact czy F c hc
    | succ i => exact u9.bsO F c hc i
  have fIi (i : Nat) (y : ℝ) :
      arh F c t (fun z => K i (z, t)) y = K (i + 1) (y, t) := by
    cases i <;> rfl
  have heval (A : aMr 2) (i : Nat)
      (hi : A.jet A.test = i) (y : ℝ) :
      bmu F c D.v9 A t (fun z => K i (z, t)) y =
        ev A y := by
    apply congrArg (D.aaC D.v9 A.order (c y t))
    funext z
    by_cases hz : z = A.test
    · subst z
      simp only [if_true, hi]
    · simp only [hz, if_false]
      rfl
  have k07 (A : aMr 2) (B : aMr 2)
      (hB : B ∈ A.cZz) : B.jet B.test = A.jet A.test := by
    rcases List.mem_cons.mp hB with rfl | hB
    · rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
      have hine : A.test ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hi)).1.symm
      exact Function.update_of_ne hine _ _
  have af3 (A : aMr 2) (y : ℝ) :
      bmu F c D.v9 A t
        (fun z => K (A.jet A.test + 1) (z, t)) y = ev (A.cHd A.test) y := by
    apply congrArg (D.aaC D.v9 A.order (c y t))
    funext z
    by_cases hz : z = A.test
    · subst z
      simp only [aMr.cHd, Function.update_self, if_true]
    · simp only [aMr.cHd, Function.update_of_ne hz, hz, if_false]
      rfl
  have hterm (A : aMr 2) (y : ℝ) :
      HasDerivAt (ev A)
        (oc F c t y *
          ((A.cZz.map (fun B => ev B y)).sum +
            ev (A.cHd A.test) y)) y := by
    have hd := (k0Z F c hc D.v9
      (M04.isSmoothCovariantTensor_ricciEvaluation D) [(1, A)]
      (K (A.jet A.test)) (hK _) ht y).1
    simp only [bfm, b9T,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.map_map, Function.comp_def,
      Int.cast_one, one_mul, add_zero] at hd
    have hfun : (fun z => bmu F c D.v9 A t
        (fun s => K (A.jet A.test) (s, t)) z) = ev A :=
      funext fun z => heval A _ rfl z
    rw [hfun] at hd
    apply hd.congr_deriv
    congr 1
    rw [show arh F c t (fun s => K (A.jet A.test) (s, t)) =
      (fun s => K (A.jet A.test + 1) (s, t)) from funext (fIi _), af3]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro B hB
    exact heval B _ (k07 A B hB) y
  have hder (P : List (Int × aMr 2)) (y : ℝ) :
      HasDerivAt (fun z => bWg F c D.v9 P t z)
        (oc F c t y *
          bWg F c D.v9
            (b9T P ++
              P.map (fun q => (q.1, q.2.cHd q.2.test))) t y) y := by
    have dlZ (z : Int) (Q : List (aMr 2)) :
        bWg F c D.v9
          (Q.map (fun A => (z, A))) t y = (z : ℝ) * (Q.map (fun A => ev A y)).sum := by
      induction Q with
      | nil => simp [bWg]
      | cons A Q ih =>
        change (z : ℝ) * ev A y + bWg F c D.v9
          (Q.map (fun B => (z, B))) t y = _
        rw [ih]
        simp only [List.map_cons, List.sum_cons, mul_add]
    have happend (P Q : List (Int × aMr 2)) :
        bWg F c D.v9 (P ++ Q) t y =
          bWg F c D.v9 P t y +
            bWg F c D.v9 Q t y := by
      simp only [bWg, List.map_append, List.sum_append]
    induction P with
    | nil => simpa [bWg, b9T] using
        hasDerivAt_const y (0 : ℝ)
    | cons q P ih =>
      have hd := ((hterm q.2 y).const_mul (q.1 : ℝ)).add ih
      apply hd.congr_deriv
      change _ = oc F c t y *
        bWg F c D.v9
          ((q.2.cZz.map (fun A => (q.1, A)) ++
              b9T P) ++
            (q.1, q.2.cHd q.2.test) :: P.map (fun r => (r.1, r.2.cHd r.2.test))) t y
      simp only [happend]
      rw [dlZ]
      change _ = oc F c t y *
        ((q.1 : ℝ) * (q.2.cZz.map (fun A => ev A y)).sum +
            bWg F c D.v9
              (b9T P) t y +
          ((q.1 : ℝ) * ev (q.2.cHd q.2.test) y +
            bWg F c D.v9
              (P.map (fun r => (r.1, r.2.cHd r.2.test))) t y))
      ring
  have hident (i : Nat) :
      ((ab4 F c t)^[i]) (ajm F c t) =
        fun y => bWg F c D.v9
          (bxU i) t y := by
    induction i with
    | zero =>
      funext y
      simp only [Function.iterate_zero_apply, bxU,
        bWg, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Int.cast_one, one_mul, add_zero,
        aO.aaC]
      rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      rw [ab4, (hder (bxU i) y).deriv]
      rw [← mul_assoc, inv_mul_cancel₀ (aDl F c hc (Ioo_subset_Icc_self ht) y).ne', one_mul]
      rfl
  exact ⟨congrFun (hident j) x, hder (bxU j) x⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff intervalIntegral Topology
universe u
namespace PoincareMT
open oY
variable {n : Nat} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa Real (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : Real}
theorem tPc
    (F : bY n M (Icc a b)) (c : Real → Real → M)
    (hc : aeE F c) {K E : Real}
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (af6 : awg F K K K)
    {P1 P2 : Real} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (psi : Real → Real) (aad : ContDiff Real 2 psi)
    (dl6 : ∀ z, 0 ≤ psi z ∧ psi z ≤ 1)
    (h3S : ∀ z, |z| ≤ 3 / 8 → psi z = 1)
    (b9W : tsupport psi ⊆ Ioo (-(9 / 20 : Real)) (9 / 20 : Real))
    (cZj : ∀ z, |deriv psi z| ≤ P1)
    (aZC : ∀ z, |deriv (deriv psi) z| ≤ P2)
    {s T r delta : Real} (hs : a ≤ s) (hsT : s < T) (hT : T ≤ b)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (aLS : T - s ≤ delta * r ^ 2)
    (fdu : r ≤ aik F c s)
    (h3X : ∀ t ∈ Icc s T,
      aik F c t ≤ E ∧ aDk F c t ≤ E)
    (biS : d43 F c s r delta)
    (bdD : ∀ t ∈ Ioo s T, ∀ x, abB F c t x ≤ 2 / (t - s))
    (gsA : K * Real.exp K * delta +
      2 * Real.sqrt 2 * E * Real.sqrt delta ≤ 1 / 20)
    (dOH : Real.exp (K * delta) ≤ 3 / 2) :
    let C1 := aAS K K K
    let D := (P2 + P1 * K * E + (C1 + K)) * E + C1 * E +
      2 * P1 * Real.sqrt 2 * E ^ 2
    ∀ t ∈ Icc s T,
      d43 F c t (r / 2) (2 * (delta + D * Real.sqrt delta)) := by
  let C1 := aAS K K K
  let A := (P2 + P1 * K * E + (C1 + K)) * E + C1 * E
  let B := 2 * P1 * Real.sqrt 2 * E ^ 2
  change ∀ t ∈ Icc s T, d43 F c t (r / 2)
    (2 * (delta + (A + B) * Real.sqrt delta))
  have hC1 : 0 ≤ C1 := by dsimp only [C1, aAS, aPK]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr.le, hr1]
  have hclosed (t : Real) (ht : t ∈ Icc s T) : t ∈ Icc a b :=
    ⟨hs.trans ht.1, ht.2.trans hT⟩
  have hsclosed : s ∈ Icc a b := hclosed s ⟨le_rfl, hsT.le⟩
  have aoM (t : Real) (ht : t ∈ Icc s T) : t - s ≤ delta * r ^ 2 :=
    (sub_le_sub_right ht.2 s).trans aLS
  have k1M (t : Real) (ht : t ∈ Icc s T) : t - s ≤ delta :=
    (aoM t ht).trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hr2 hd.le)
  have yT (t : Real) (ht : t ∈ Icc s T) :
      Real.sqrt (t - s) ≤ Real.sqrt delta * r := by
    have h := Real.sqrt_le_sqrt (aoM t ht)
    simpa only [Real.sqrt_mul hd.le, Real.sqrt_sq hr.le] using h
  have h3Y : delta ≤ Real.sqrt delta := by
    nlinarith only [Real.sq_sqrt hd.le, Real.sqrt_nonneg delta, hd.le, hd1,
      mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hv (t : Real) (ht : t ∈ Icc a b) : Continuous (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hk (t : Real) (ht : t ∈ Icc a b) : Continuous (ah2 F c t) :=
    (dl5 F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  have bdl {alpha beta : Real} (hab : alpha ≤ beta)
      (p8 : beta ≤ alpha + c9)
      (oC : akH F c s alpha beta ≤ r)
      (t : Real) (ht : t ∈ Icc s T) :
      akH F c s alpha beta ≤ akH F c t alpha beta + r / 20 := by
    have hL (tau : Real) (kB : tau ∈ Ioo s T) :
        akH F c tau alpha beta ≤ Real.exp K * r := by
      have h3Z := Ioo_subset_Icc_self kB
      have he : Real.exp (K * (tau - s)) ≤ Real.exp K :=
        Real.exp_le_exp.mpr (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            ((k1M tau h3Z).trans hd1) hK)
      calc
        _ ≤ akH F c s alpha beta * Real.exp (K * (tau - s)) :=
          jro F c hc af6 hab hsclosed (hclosed tau h3Z) kB.1.le
        _ ≤ r * Real.exp (K * (tau - s)) :=
          mul_le_mul_of_nonneg_right oC (Real.exp_pos _).le
        _ ≤ r * Real.exp K := mul_le_mul_of_nonneg_left he hr.le
        _ = Real.exp K * r := mul_comm _ _
    have aqn (tau : Real) (kB : tau ∈ Ioo s T) :
        aNF F c tau alpha beta ≤ E :=
      (k1L F c hc hab p8
        (hclosed tau (Ioo_subset_Icc_self kB))).trans
        (h3X tau (Ioo_subset_Icc_self kB)).2
    have z8 := okD F c hc af6 hK hab hs hT hsT hE hL aqn
      (fun tau kB x _ => bdD tau kB x) ht
    have hlin : K * (Real.exp K * r) * (t - s) ≤ K * (Real.exp K * r) * delta :=
      mul_le_mul_of_nonneg_left (k1M t ht) (by positivity)
    have hroot := mul_le_mul_of_nonneg_left (yT t ht)
      (show 0 ≤ 2 * Real.sqrt 2 * E by positivity)
    have ajC : K * (Real.exp K * r) * (t - s) +
        2 * Real.sqrt 2 * E * Real.sqrt (t - s) ≤ r / 20 := by
      calc
        _ ≤ K * (Real.exp K * r) * delta +
            2 * Real.sqrt 2 * E * (Real.sqrt delta * r) := add_le_add hlin hroot
        _ = (K * Real.exp K * delta + 2 * Real.sqrt 2 * E * Real.sqrt delta) * r := by ring
        _ ≤ (1 / 20 : Real) * r := mul_le_mul_of_nonneg_right gsA hr.le
        _ = r / 20 := by ring
    linarith only [z8, ajC]
  have hinner {alpha beta : Real} (hab : alpha ≤ beta)
      (p8 : beta ≤ alpha + c9)
      (oC : akH F c s alpha beta ≤ r / 2)
      (t : Real) (ht : t ∈ Icc s T) :
      aNF F c t alpha beta ≤ delta + (A + B) * Real.sqrt delta := by
    obtain ⟨lo, x0, hi, hlo, hax, hxb, hhi, dl7, hleft, hright,
      oL, tPd, tPe⟩ :=
      okp F c hc hsclosed hr fdu hab p8 oC
    have o9 : lo ≤ hi := hlo.trans (hab.trans hhi)
    have k1N : lo ≤ x0 := hlo.trans hax
    have okF : x0 ≤ hi := hxb.trans hhi
    have tPf (tau : Real) (kB : tau ∈ Ioo s T) :
        (9 / 20 : Real) * r ≤ akH F c tau lo x0 := by
      have h := bdl k1N (hxb.trans (hhi.trans dl7))
        (by rw [hleft]; linarith only [hr]) tau (Ioo_subset_Icc_self kB)
      rw [hleft] at h
      linarith only [h]
    have tPg (tau : Real) (kB : tau ∈ Ioo s T) :
        (9 / 20 : Real) * r ≤ akH F c tau x0 hi := by
      have hp : hi ≤ x0 + c9 := dl7.trans (add_le_add k1N le_rfl)
      have h := bdl okF hp (by rw [hright]; linarith only [hr])
        tau (Ioo_subset_Icc_self kB)
      rw [hright] at h
      linarith only [h]
    let f : Real → Real → Real := fun tau x =>
      psi (akH F c tau x0 x / r) * ah2 F c tau x * oc F c tau x
    let I : Real → Real := fun tau => ∫ x in lo..hi, f tau x
    let D0 := (P2 / r ^ 2 + (P1 / r) * K * E + (C1 + K)) * E + C1 * E
    let D1 := (P1 / r) * Real.sqrt 2 * E ^ 2
    have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
    have hD1 : 0 ≤ D1 := by dsimp only [D1]; positivity
    have hfc (tau : Real) (kB : tau ∈ Icc a b) : Continuous (f tau) := by
      have oO : Continuous (fun x => akH F c tau x0 x) :=
        (k1g F c hc x0).comp_continuous
          (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, kB⟩)
      exact ((aad.continuous.comp (oO.div_const r)).mul (hk tau kB)).mul (hv tau kB)
    have hf0 (tau x : Real) : 0 ≤ f tau x :=
      mul_nonneg (mul_nonneg (dl6 _).1 (bIe F c tau x)) (aPJ F c tau x)
    have hstart : I s ≤ delta := by
      calc
        _ ≤ aNF F c s lo hi := by
          apply intervalIntegral.integral_mono_on o9 ((hfc s hsclosed).intervalIntegrable _ _)
            (((hk s hsclosed).mul (hv s hsclosed)).intervalIntegrable _ _)
          intro x _
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (bIe F c s x) (dl6 _).2)
            (aPJ F c s x)
        _ ≤ delta := biS lo hi o9 dl7 oL.le
    have bu5 : ∀ x ∈ Icc alpha beta, psi (akH F c t x0 x / r) = 1 :=
      tOy F c hc af6 hsclosed (hclosed t ht) ht.1 hr
        hax hxb (by rw [tPd]; linarith only [oC])
        (by rw [tPe]; linarith only [oC])
        ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (k1M t ht) hK)).trans dOH)
        psi h3S
    have ax8 : aNF F c t alpha beta ≤ I t := by
      calc
        _ = ∫ x in alpha..beta, f t x := by
          apply intervalIntegral.integral_congr
          intro x hx
          have hx' : x ∈ Icc alpha beta := (uIcc_of_le hab ▸ hx)
          dsimp only [f]
          rw [bu5 x hx', one_mul]
        _ ≤ I t := intervalIntegral.integral_mono_interval hlo hab hhi
          (Eventually.of_forall (hf0 t)) ((hfc t (hclosed t ht)).intervalIntegrable _ _)
    have z8 : I t ≤ I s + D0 * (t - s) + 2 * D1 * Real.sqrt (t - s) :=
      tNS F c hc hK hK hK af6 o9
        ⟨k1N, okF⟩ hr hP1 hP2 psi aad dl6 b9W cZj aZC
        hs hT hsT hE hE
        (fun tau kB => (okE F c hc o9 dl7
          (hclosed tau (Ioo_subset_Icc_self kB))).trans
          (h3X tau (Ioo_subset_Icc_self kB)).1)
        (fun tau kB => (k1L F c hc o9 dl7
          (hclosed tau (Ioo_subset_Icc_self kB))).trans
          (h3X tau (Ioo_subset_Icc_self kB)).2)
        (fun tau kB x _ => bdD tau kB x) tPf tPg ht
    have abK : D0 * r ^ 2 ≤ A := by
      have heq : D0 * r ^ 2 =
          (P2 + P1 * K * E * r + (C1 + K) * r ^ 2) * E + C1 * E * r ^ 2 := by
        dsimp only [D0]
        field_simp [hr.ne']
      rw [heq]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (add_le_add (add_le_add le_rfl (by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1
              (show 0 ≤ P1 * K * E by positivity)))
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr2 (add_nonneg hC1 hK))) hE)
        (by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hr2 (mul_nonneg hC1 hE))
    have aj7 : D0 * (t - s) ≤ A * Real.sqrt delta := by
      calc
        _ ≤ D0 * (delta * r ^ 2) := mul_le_mul_of_nonneg_left (aoM t ht) hD0
        _ = (D0 * r ^ 2) * delta := by ring
        _ ≤ A * delta := mul_le_mul_of_nonneg_right abK hd.le
        _ ≤ A * Real.sqrt delta := mul_le_mul_of_nonneg_left h3Y hA
    have hroot : 2 * D1 * Real.sqrt (t - s) ≤ B * Real.sqrt delta := by
      calc
        _ ≤ 2 * D1 * (Real.sqrt delta * r) :=
          mul_le_mul_of_nonneg_left (yT t ht) (mul_nonneg (by norm_num) hD1)
        _ = B * Real.sqrt delta := by
          dsimp only [D1, B]
          field_simp [hr.ne']
    linarith only [ax8, z8, hstart, aj7, hroot]
  obtain ⟨_, sigma, oA, _, _, _, hpos, _, _, _⟩ :=
    u9.hT6 F (fun x => c x s) s
      (hc.periodic s hsclosed) (hc.wA_regular s hsclosed) (hc.immersed s hsclosed)
  have hmono : StrictMono (sigma : Real → Real) := strictMono_of_deriv_pos hpos
  have anz (x y : Real) : akH F c s x y = sigma y - sigma x := by
    rw [oA y, oA x]
    exact (intervalIntegral.integral_interval_sub_left
      ((hv s hsclosed).intervalIntegrable 0 y) ((hv s hsclosed).intervalIntegrable 0 x)).symm
  intro t ht alpha beta hab p8 b9Z
  have oC : akH F c s alpha beta ≤ r := by
    by_contra! abo
    let z : Real := sigma.symm (sigma alpha + r)
    have hz : sigma z = sigma alpha + r := sigma.apply_symm_apply _
    have haz : alpha ≤ z := hmono.le_iff_le.mp (by rw [hz]; linarith only [hr])
    have hzb : z ≤ beta := hmono.le_iff_le.mp (by
      rw [hz]
      rw [anz] at abo
      linarith only [abo])
    have hlen : akH F c s alpha z = r := by rw [anz, hz]; ring
    have hl := bdl haz (hzb.trans p8) hlen.le t ht
    have hm : akH F c t alpha z ≤ akH F c t alpha beta :=
      intervalIntegral.integral_mono_interval le_rfl haz hzb
        (Eventually.of_forall (aPJ F c t)) ((hv t (hclosed t ht)).intervalIntegrable _ _)
    rw [hlen] at hl
    linarith only [hl, hm, b9Z, hr]
  let z : Real := sigma.symm ((sigma alpha + sigma beta) / 2)
  have hz : sigma z = (sigma alpha + sigma beta) / 2 := sigma.apply_symm_apply _
  have horder := hmono.monotone hab
  have haz : alpha ≤ z := hmono.le_iff_le.mp (by rw [hz]; linarith only [horder])
  have hzb : z ≤ beta := hmono.le_iff_le.mp (by rw [hz]; linarith only [horder])
  have hleft : akH F c s alpha z ≤ r / 2 := by
    rw [anz, hz]
    rw [anz] at oC
    linarith only [oC]
  have hright : akH F c s z beta ≤ r / 2 := by
    rw [anz, hz]
    rw [anz] at oC
    linarith only [oC]
  have tPh := hinner haz (hzb.trans p8) hleft t ht
  have tPi := hinner hzb (p8.trans (add_le_add haz le_rfl)) hright t ht
  have hcont := (hk t (hclosed t ht)).mul (hv t (hclosed t ht))
  have hadd : aNF F c t alpha z + aNF F c t z beta =
      aNF F c t alpha beta :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable alpha z) (hcont.intervalIntegrable z beta)
  linarith only [tPh, tPi, hadd]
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
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
set_option maxHeartbeats 800000 in
theorem tNk [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K : ℝ} (_hK : 0 ≤ K)
    (af6 : awg F K K K)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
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
    let g := F.metric t
    let k := g.cV (c x t) (abb F c 0 t x)
    let u := g.cV (c x t) (abb F c 1 t x)
    let w := g.cV (c x t) (abb F c 2 t x)
    let r2 := am2 F c t (ajm F c t)
    DifferentiableAt ℝ r2 x ∧
      |ab4 F c t r2 x| ≤
        K * (1 + 9 * k + 7 * u + 12 * k ^ 2 + 6 * k * u + 2 * w) := by
  classical
  let D := F.connection t
  let g := F.metric t
  let p := c x t
  let T := D.j7 D.v9
  let U := D.j7 T
  let V : ℕ → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2)
    | 0, z => afv F c z.2 z.1
    | i + 1, z => abb F c i z.2 z.1
  let N : ℕ → ℝ := fun i => g.cV p (V i (x, t))
  let k := N 1
  let u := N 2
  let w := N 3
  have hV (i : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, V i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    cases i with
    | zero => exact czy F c hc
    | succ i => exact u9.bsO F c hc i
  have hrec (i : ℕ) : arh F c t (fun y => V i (y, t)) x =
      V (i + 1) (x, t) := by
    cases i <;> rfl
  have hN0 : N 0 = 1 := bxQ F c hc (Ioo_subset_Icc_self ht) x
  have hN1 : N 1 = k := rfl
  have hN2 : N 2 = u := rfl
  have hN3 : N 3 = w := rfl
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y : ℝ => (y, t)) x :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x hs
  have bb3 {d : ℕ} (Q : r6 n M d)
      (hQ : vX Q)
      (bsX : ∀ v : Fin d → TangentSpace (𝓡 n) p,
        (∀ i, g.cV p (v i) ≤ 1) → |Q p v| ≤ K)
      (k1m : ∀ v : Fin (d + 1) → TangentSpace (𝓡 n) p,
        (∀ i, g.cV p (v i) ≤ 1) → |D.j7 Q p v| ≤ K)
      (alpha : Fin d → ℕ) :
      DifferentiableAt ℝ (fun y => Q (c y t) ((fun l => V l (y, t)) ∘ alpha)) x ∧
        |ab4 F c t (fun y => Q (c y t)
          ((fun l => V l (y, t)) ∘ alpha)) x| ≤
          K * ((∏ i, N (alpha i)) +
            ∑ i, ∏ l, N (Function.update alpha i (alpha i + 1) l)) := by
    let Y := fun i z => V (alpha i) z
    have hYs (i : Fin d) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun y => (⟨c y t, Y i (y, t)⟩ : TangentBundle (𝓡 n) M)) x :=
      (((hV (alpha i)).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp)
    refine ⟨(dlM D Q hQ aak
      (fun i y => Y i (y, t)) hYs).differentiableAt, ?_⟩
    have aFt (i : Fin d) :
        Function.update (fun l => Y l (x, t)) i
            (arh F c t (fun y => Y i (y, t)) x) =
          fun l => V (Function.update alpha i (alpha i + 1) l) (x, t) := by
      funext l
      by_cases hli : l = i
      · subst l
        simp only [Function.update_self]
        exact hrec (alpha i)
      · simp only [Function.update_of_ne hli]
        rfl
    have hlead := bz6 g (D.j7 Q)
      (M04.aBA D hQ) p k1m
      (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t)))
    have k1n : |D.j7 Q p
        (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t)))| ≤
        K * ∏ i, N (alpha i) := by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at hlead
      change |D.j7 Q p
          (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t)))| ≤
        K * (N 0 * ∏ i, N (alpha i)) at hlead
      simpa only [hN0, one_mul] using hlead
    have c9l (i : Fin d) : |Q p
        (fun l => V (Function.update alpha i (alpha i + 1) l) (x, t))| ≤
        K * ∏ l, N (Function.update alpha i (alpha i + 1) l) :=
      bz6 g Q hQ p bsX _
    have afn := dO6 F c hc Q hQ Y
      (fun i => hV (alpha i)) ht x
    simp_rw [aFt] at afn
    change ab4 F c t (fun y => Q (c y t)
        ((fun l => V l (y, t)) ∘ alpha)) x =
      D.j7 Q p
        (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t))) +
        ∑ i, Q p (fun l => V (Function.update alpha i (alpha i + 1) l) (x, t)) at afn
    rw [afn]
    calc
      _ ≤ |D.j7 Q p
          (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t)))| +
          |∑ i, Q p (fun l => V (Function.update alpha i (alpha i + 1) l) (x, t))| :=
        abs_add_le _ _
      _ ≤ K * (∏ i, N (alpha i)) +
          ∑ i, K * ∏ l, N (Function.update alpha i (alpha i + 1) l) :=
        add_le_add k1n ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => c9l i))
      _ = _ := by rw [← Finset.mul_sum, ← mul_add]
  have m5 := M04.isSmoothCovariantTensor_ricciEvaluation D
  have hT := M04.aBA D m5
  have hU := M04.aBA D hT
  have oke (v : Fin 2 → TangentSpace (𝓡 n) p)
      (hv : ∀ i, g.cV p (v i) ≤ 1) : |D.v9 p v| ≤ K :=
    af6.e4 t (Ioo_subset_Icc_self ht) p (v 0) (v 1) (hv 0) (hv 1)
  have dPb := af6.e4_derivative t (Ioo_subset_Icc_self ht) p
  let f0 : ℝ → ℝ := fun y => U (c y t) ((fun l => V l (y, t)) ∘ ![0, 0, 0, 0])
  let f1 : ℝ → ℝ := fun y => T (c y t) ((fun l => V l (y, t)) ∘ ![1, 0, 0])
  let f2 : ℝ → ℝ := fun y => T (c y t) ((fun l => V l (y, t)) ∘ ![0, 1, 0])
  let f3 : ℝ → ℝ := fun y => D.v9 (c y t)
    ((fun l => V l (y, t)) ∘ ![2, 0])
  let f4 : ℝ → ℝ := fun y => D.v9 (c y t)
    ((fun l => V l (y, t)) ∘ ![1, 1])
  obtain ⟨hd0, hb0⟩ := bb3 U hU aZC fIB ![0, 0, 0, 0]
  obtain ⟨hd1, hb1⟩ := bb3 T hT dPb aZC ![1, 0, 0]
  obtain ⟨hd2, hb2⟩ := bb3 T hT dPb aZC ![0, 1, 0]
  obtain ⟨hd3, hb3⟩ := bb3 D.v9 m5 oke dPb ![2, 0]
  obtain ⟨hd4, hb4⟩ := bb3 D.v9 m5 oke dPb ![1, 1]
  change DifferentiableAt ℝ f0 x at hd0
  change DifferentiableAt ℝ f1 x at hd1
  change DifferentiableAt ℝ f2 x at hd2
  change DifferentiableAt ℝ f3 x at hd3
  change DifferentiableAt ℝ f4 x at hd4
  have h0 : |ab4 F c t f0 x| ≤ K * (1 + 4 * k) := by
    convert hb0 using 1
    congr 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1]
    ring
  have h1 : |ab4 F c t f1 x| ≤ K * (k + u + 2 * k ^ 2) := by
    convert hb1 using 1
    congr 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2]
    ring
  have h2 : |ab4 F c t f2 x| ≤ K * (k + u + 2 * k ^ 2) := by
    convert hb2 using 1
    congr 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2]
    ring
  have h3 : |ab4 F c t f3 x| ≤ K * (u + w + k * u) := by
    convert hb3 using 1
    congr 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2, hN3]
    ring
  have h4 : |ab4 F c t f4 x| ≤ K * (k ^ 2 + 2 * k * u) := by
    convert hb4 using 1
    congr 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN1, hN2]
    ring
  have heq : am2 F c t (ajm F c t) =
      fun y => f0 y + f1 y + 4 * f2 y + 2 * f3 y + 2 * f4 y := by
    funext y
    simpa only [f0, f1, f2, f3, f4, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq,
      V, aO.v9, Fin.cons_zero, Fin.cons_one]
      using (kYg F c hc ht y).2
  change DifferentiableAt ℝ (am2 F c t (ajm F c t)) x ∧
    |ab4 F c t (am2 F c t (ajm F c t)) x| ≤
      K * (1 + 9 * k + 7 * u + 12 * k ^ 2 + 6 * k * u + 2 * w)
  rw [heq]
  have hd := (((hd0.hasDerivAt.add hd1.hasDerivAt).add
    (hd2.hasDerivAt.const_mul 4)).add (hd3.hasDerivAt.const_mul 2)).add
      (hd4.hasDerivAt.const_mul 2)
  change HasDerivAt (fun y => f0 y + f1 y + 4 * f2 y + 2 * f3 y + 2 * f4 y)
    (deriv f0 x + deriv f1 x + 4 * deriv f2 x + 2 * deriv f3 x + 2 * deriv f4 x) x at hd
  refine ⟨hd.differentiableAt, ?_⟩
  have cyf : ab4 F c t
      (fun y => f0 y + f1 y + 4 * f2 y + 2 * f3 y + 2 * f4 y) x =
      ab4 F c t f0 x + ab4 F c t f1 x +
        4 * ab4 F c t f2 x + 2 * ab4 F c t f3 x +
        2 * ab4 F c t f4 x := by
    rw [ab4, hd.deriv]
    dsimp only [ab4]
    ring
  rw [cyf]
  apply abs_le.mpr
  constructor
  · nlinarith only [(abs_le.mp h0).1, (abs_le.mp h1).1, (abs_le.mp h2).1,
      (abs_le.mp h3).1, (abs_le.mp h4).1]
  · nlinarith only [(abs_le.mp h0).2, (abs_le.mp h1).2, (abs_le.mp h2).2,
      (abs_le.mp h3).2, (abs_le.mp h4).2]
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
noncomputable def awC (F : bY n M (Icc a b))
    (ρ : W → M) (t : ℝ) (z v : W) : ℝ :=
  ((F.metric t).inner (ρ z) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z v)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z v))⁻¹
noncomputable def aHn (F : bY n M (Icc a b))
    (e : M → W) (ρ : W → M) (t : ℝ) (z v : W) : W :=
  -(awC F ρ t z v • auE (F.connection t) e (ρ z)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z v) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z v))
theorem d5k (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) :
    let S : Set ((ℝ × W) × W) := {z | z.1.1 ∈ Icc a b ∧ z.1.2 ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2 ≠ 0}
    ContDiffOn ℝ ∞ (fun z : (ℝ × W) × W =>
      awC F ρ z.1.1 z.1.2 z.2) S ∧
    ContDiffOn ℝ ∞ (fun z : (ℝ × W) × W =>
      aHn F e ρ z.1.1 z.1.2 z.2) S ∧
    ∀ t z, z ∈ U → ∀ v : W, mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z v ≠ 0 →
      0 < awC F ρ t z v := by
  let S : Set ((ℝ × W) × W) := {z | z.1.1 ∈ Icc a b ∧ z.1.2 ∈ U ∧
    mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2 ≠ 0}
  have hsub : S ⊆ (Icc a b ×ˢ U) ×ˢ univ := fun _ hz => ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩
  have d7 := (cG1 F hU hρ
    (f := fun _ => 0) contMDiff_const).1.mono hsub
  have hA : ContDiffOn ℝ ∞ (fun z : (ℝ × W) × W =>
      awC F ρ z.1.1 z.1.2 z.2) S :=
    d7.inv (fun z hz => ne_of_gt ((F.metric z.1.1).pos (ρ z.1.2) _ hz.2.2))
  refine ⟨hA, ?_, ?_⟩
  · exact (hA.smul ((fHs F he hU hρ).mono hsub)).neg
  · intro t z _ v hv
    exact inv_pos.mpr ((F.metric t).pos (ρ z) _ hv)
theorem tJh (F : bY n M (Icc a b))
    {e : M → W} (he : Qm (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Ql 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (t : ℝ) {z : W} (hz : z ∈ U) (v : W) :
    epE (e ∘ ρ) (awC F ρ)
      (aHn F e ρ) t ((e ∘ ρ) z) (fderiv ℝ (e ∘ ρ) z v) = 0 := by
  let r : W → W := e ∘ ρ
  let p := ρ z
  let u := mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z v
  let w := mfderiv (𝓡 n) 𝓘(ℝ, W) e p u
  let H := auE (F.connection t) e p u u
  obtain ⟨hr, hDr, hleft⟩ := boq he hU heU hρ hρe
  have hw : fderiv ℝ r z v = w := hDr z hz v
  have hH : auE (F.connection t) e (ρ (e p))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e p) w)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e p) w) = H := by
    erw [hleft p u, hρe p]
  have hB : aHn F e ρ t (e p) w =
      -(awC F ρ t (e p) w • H) := by
    unfold aHn
    rw [hH]
  have hnormal := tHB (F.connection t) he hU heU
    (hr.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (fun q => congrArg e (hρe q)) p u u
  change fderiv ℝ (fderiv ℝ r) (e p) w w + fderiv ℝ r (e p) H = H at hnormal
  change epE r (awC F ρ)
    (aHn F e ρ) t (e p) (fderiv ℝ r z v) = 0
  rw [hw, epE, hB,
    eq_sub_of_add_eq hnormal, map_neg, map_smul, smul_sub]
  abel
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
set_option maxHeartbeats 800000 in
theorem tD8
    (F : bY n M (Icc a b)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (c : ℕ → ℝ → ℝ → M) (c0 : ℝ → ℝ → M)
    (hc : ∀ j, akG F (c j) (Icc a b))
    (hc0 : akG F c0 (Icc a b))
    (R S H : ℕ → C(Icc a b, X)) (V G : ℕ → C(Icc a b, XR))
    (r s h : C(Icc a b, X)) (v g : C(Icc a b, XR))
    (hR : Tendsto R atTop (𝓝 r)) (hS : Tendsto S atTop (𝓝 s))
    (hH : Tendsto H atTop (𝓝 h)) (hV : Tendsto V atTop (𝓝 v))
    (hG : Tendsto G atTop (𝓝 g))
    (a2L : ∀ j (t : Icc a b) (x : ℝ),
      R j t (x : AddCircle c9) = e (c j x t))
    (bz5 : ∀ j (t : Icc a b) (x : ℝ), S j t (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (afv F (c j) t x))
    (biO : ∀ j (t : Icc a b) (x : ℝ), H j t (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x))
    (bmp : ∀ j (t : Icc a b) (x : ℝ),
      V j t (x : AddCircle c9) = oc F (c j) t x)
    (cfa : ∀ j (t : Icc a b) (x : ℝ),
      G j t (x : AddCircle c9) = deriv (oc F (c j) t) x)
    (fcQ : ∀ (t : Icc a b) (x : ℝ), r t (x : AddCircle c9) = e (c0 x t))
    (fcR : ∀ (t : Icc a b) (x : ℝ), s t (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c0 x t) (afv F c0 t x))
    (tE0 : ∀ (t : Icc a b) (x : ℝ), h t (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c0 x t) (adK F c0 t x))
    (ck2 : ∀ (t : Icc a b) (x : ℝ),
      v t (x : AddCircle c9) = oc F c0 t x)
    (tE1 : ∀ (t : Icc a b) (x : ℝ),
      g t (x : AddCircle c9) = deriv (oc F c0 t) x) :
    let B := fun t z p => auE (F.connection t) e (ρ z)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p)
    ∃ (D Z : ℕ → C(Icc a b, X)) (d z : C(Icc a b, X)),
      Tendsto D atTop (𝓝 d) ∧ Tendsto Z atTop (𝓝 z) ∧
      (∀ j (t : Icc a b) (x : ℝ),
        D j t (x : AddCircle c9) = deriv (fun y => e (c j y t)) x ∧
        Z j t (x : AddCircle c9) = deriv (deriv (fun y => e (c j y t))) x) ∧
      (∀ (t : Icc a b) (x : ℝ),
        d t (x : AddCircle c9) = deriv (fun y => e (c0 y t)) x ∧
        z t (x : AddCircle c9) = deriv (deriv (fun y => e (c0 y t))) x) ∧
      (∀ j (t : Icc a b) y, D j t y = V j t y • S j t y ∧
        Z j t y = G j t y • S j t y + (V j t y) ^ 2 •
          (H j t y + B t (R j t y) (S j t y))) ∧
      (∀ (t : Icc a b) y, d t y = v t y • s t y ∧
        z t y = g t y • s t y + (v t y) ^ 2 • (h t y + B t (r t y) (s t y))) ∧
      ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ (t : Icc a b) (x : ℝ),
        ‖e (c j x t) - e (c0 x t)‖ < ε ∧
        ‖deriv (fun y => e (c j y t)) x - deriv (fun y => e (c0 y t)) x‖ < ε ∧
        ‖deriv (deriv (fun y => e (c j y t))) x -
          deriv (deriv (fun y => e (c0 y t))) x‖ < ε := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  let B : ℝ → W → W → W := fun t z p => auE (F.connection t) e (ρ z)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p)
  have hleft := (boq he hU heU hρ hρe).2.2
  have a2K (t : ℝ) (p : M) (Y : TangentSpace (𝓡 n) p) :
      B t (e p) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p Y) =
        auE (F.connection t) e p Y Y := by
    dsimp only [B]
    rw [hleft, hρe]
  have nQ (q : ℝ → ℝ → M) (hq : akG F q (Icc a b))
      (t : Icc a b) (x : ℝ) :
      deriv (fun y => e (q y t)) x = oc F q t x •
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) (afv F q t x) ∧
      deriv (deriv (fun y => e (q y t))) x =
        HAdd.hAdd (α := W) (β := W) (γ := W)
          (deriv (oc F q t) x •
            mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) (afv F q t x))
          (oc F q t x ^ 2 • HAdd.hAdd (α := W) (β := W) (γ := W)
            (mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) (adK F q t x))
            (auE (F.connection t) e (q x t)
              (afv F q t x) (afv F q t x))) := by
    let v0 := oc F q t x
    let S0 := afv F q t x
    have hv0 : v0 ≠ 0 :=
      (Real.sqrt_pos.mpr ((F.metric t).pos _ _ (hq.immersed t t.2 x))).ne'
    have abx : jV (fun y => q y t) x = v0 • S0 := by
      dsimp only [S0, afv]
      rw [smul_smul, mul_inv_cancel₀ hv0, one_smul]
    have fO := (b9I hq he).2.1 t t.2 x
    rw [abx, map_smul] at fO
    refine ⟨fO.deriv, ?_⟩
    have jg : auE (F.connection t) e (q x t)
        (v0 • S0) (v0 • S0) =
        v0 ^ 2 • auE (F.connection t) e (q x t) S0 S0 := by
      ext i
      have hei : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p => e p i) :=
        (EuclideanSpace.proj i).contDiff.contMDiff.comp he
      obtain ⟨L, hL⟩ := (M04.cG3 (F.connection t) hei).1
        (q x t)
      have h0 (Y Z : TangentSpace (𝓡 n) (q x t)) :
          Function.update ![S0, Z] 0 Y = ![Y, Z] := by
        ext k
        fin_cases k <;> simp [Function.update]
      have h1 (Y : TangentSpace (𝓡 n) (q x t)) :
          Function.update ![S0, S0] 1 Y = ![S0, Y] := by
        ext k
        fin_cases k <;> simp [Function.update]
      have tE2 :
          (F.connection t).k8 (fun p => e p i) (q x t) (v0 • S0) (v0 • S0) =
            v0 * (F.connection t).k8 (fun p => e p i) (q x t) S0 (v0 • S0) := by
        simpa only [h0, ← hL, smul_eq_mul] using! L.map_update_smul ![S0, v0 • S0] 0 v0 S0
      have tE3 :
          (F.connection t).k8 (fun p => e p i) (q x t) S0 (v0 • S0) =
            v0 * (F.connection t).k8 (fun p => e p i) (q x t) S0 S0 := by
        simpa only [h1, ← hL, smul_eq_mul] using! L.map_update_smul ![S0, S0] 1 v0 S0
      change (F.connection t).k8 (fun p => e p i) (q x t) (v0 • S0) (v0 • S0) =
        v0 ^ 2 * (F.connection t).k8 (fun p => e p i) (q x t) S0 S0
      rw [tE2, tE3]
      ring
    have kq := fHL F he q
      (hq.wA_regular t t.2) (hq.immersed t t.2) x
    rw [abx, jg, fO.deriv] at kq
    ext i
    have hi := congrArg (fun z : W => z i) kq
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    change _ = deriv (oc F q t) x * _ + v0 ^ 2 * (_ + _)
    change _ = (v0 ^ 2)⁻¹ * (_ - v0 ^ 2 * _) -
      (deriv (oc F q t) x / v0 ^ 3) * (v0 * _) at hi
    field_simp [hv0] at hi
    nlinarith [hi]
  let Y := Icc a b × AddCircle c9
  let E := (Icc a b × U) × W
  have hBC : ContinuousOn (fun z : (ℝ × W) × W => B z.1.1 z.1.2 z.2)
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    (fHs F he hU hρ).continuousOn
  let bIc : E → (ℝ × W) × W :=
    fun z => ((z.1.1.1, z.1.2.1), z.2)
  have fHN : Continuous bIc :=
    (((continuous_subtype_val.comp continuous_fst.fst).prodMk
      (continuous_subtype_val.comp continuous_fst.snd)).prodMk continuous_snd)
  have hT4 (z : E) : bIc z ∈ ((Icc a b ×ˢ U) ×ˢ univ) :=
    ⟨⟨z.1.1.2, z.1.2.2⟩, mem_univ _⟩
  let BC : C(E, W) := ⟨fun z => B z.1.1 z.1.2 z.2,
    hBC.comp_continuous (f := bIc) fHN hT4⟩
  have hRU (j : ℕ) (y : Y) : (R j).uncurry y ∈ U := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective y.2
    change R j y.1 y.2 ∈ U
    rw [← hx, a2L]
    exact heU (mem_range_self _)
  have hrU (y : Y) : r.uncurry y ∈ U := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective y.2
    change r y.1 y.2 ∈ U
    rw [← hx, fcQ]
    exact heU (mem_range_self _)
  let R0 (j : ℕ) : C(Y, U) :=
    ⟨fun y => ⟨(R j).uncurry y, hRU j y⟩, (R j).uncurry.continuous.subtype_mk _⟩
  let r0 : C(Y, U) := ⟨fun y => ⟨r.uncurry y, hrU y⟩,
    r.uncurry.continuous.subtype_mk _⟩
  let inc : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hR0 : Tendsto R0 atTop (𝓝 r0) := by
    apply (inc.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    exact (ContinuousMap.continuous_uncurry.tendsto r).comp hR
  have hS0 := (ContinuousMap.continuous_uncurry.tendsto s).comp hS
  have hH0 := (ContinuousMap.continuous_uncurry.tendsto h).comp hH
  have hV0 := (ContinuousMap.continuous_uncurry.tendsto v).comp hV
  have hG0 := (ContinuousMap.continuous_uncurry.tendsto g).comp hG
  let bundle (q : C(Y, U) × C(Y, W)) : C(Y, E) :=
    ((ContinuousMap.fst : C(Y, Icc a b)).prodMk q.1).prodMk q.2
  have d5h : Continuous bundle := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.fst.eval continuous_snd)).prodMk
      (continuous_fst.snd.eval continuous_snd)
  let En (j : ℕ) : C(Y, W) := BC.comp (bundle (R0 j, (S j).uncurry))
  let E0 : C(Y, W) := BC.comp (bundle (r0, s.uncurry))
  have hEn : Tendsto En atTop (𝓝 E0) :=
    (BC.continuous_postcomp.tendsto _).comp
      ((d5h.tendsto _).comp (hR0.prodMk_nhds hS0))
  let c8Y (q : C(Y, ℝ) × C(Y, W)) : C(Y, W) :=
    ⟨fun y => q.1 y • q.2 y, q.1.continuous.smul q.2.continuous⟩
  have fcI : Continuous c8Y := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hscalar : Continuous (fun q : (C(Y, ℝ) × C(Y, W)) × Y => q.1.1 q.2) :=
      continuous_fst.fst.eval continuous_snd
    have bvj : Continuous (fun q : (C(Y, ℝ) × C(Y, W)) × Y => q.1.2 q.2) :=
      continuous_fst.snd.eval continuous_snd
    exact hscalar.smul bvj
  let square (q : C(Y, ℝ)) : C(Y, ℝ) := ⟨fun y => (q y) ^ 2, q.continuous.pow 2⟩
  have aek : Continuous square := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.eval continuous_snd).pow 2
  let Dn (j : ℕ) : C(Y, W) := c8Y ((V j).uncurry, (S j).uncurry)
  let d0 : C(Y, W) := c8Y (v.uncurry, s.uncurry)
  let Zn (j : ℕ) : C(Y, W) := c8Y ((G j).uncurry, (S j).uncurry) +
    c8Y (square (V j).uncurry, (H j).uncurry + En j)
  let z0 : C(Y, W) := c8Y (g.uncurry, s.uncurry) +
    c8Y (square v.uncurry, h.uncurry + E0)
  have hDn : Tendsto Dn atTop (𝓝 d0) :=
    (fcI.tendsto _).comp (hV0.prodMk_nhds hS0)
  have hZn : Tendsto Zn atTop (𝓝 z0) :=
    ((fcI.tendsto _).comp (hG0.prodMk_nhds hS0)).add
      ((fcI.tendsto _).comp (((aek.tendsto _).comp hV0).prodMk_nhds (hH0.add hEn)))
  have hDj (j : ℕ) (t : Icc a b) (x : ℝ) :
      (Dn j).curry t (x : AddCircle c9) = deriv (fun y => e (c j y t)) x ∧
      (Zn j).curry t (x : AddCircle c9) =
        deriv (deriv (fun y => e (c j y t))) x := by
    change V j t (x : AddCircle c9) • S j t (x : AddCircle c9) = _ ∧
      G j t (x : AddCircle c9) • S j t (x : AddCircle c9) +
        (V j t (x : AddCircle c9)) ^ 2 •
          (H j t (x : AddCircle c9) +
            B t (R j t (x : AddCircle c9)) (S j t (x : AddCircle c9))) = _
    rw [a2L, bz5, biO, bmp, cfa, a2K]
    exact ⟨(nQ (c j) (hc j) t x).1.symm, (nQ (c j) (hc j) t x).2.symm⟩
  have hdj (t : Icc a b) (x : ℝ) :
      d0.curry t (x : AddCircle c9) = deriv (fun y => e (c0 y t)) x ∧
      z0.curry t (x : AddCircle c9) = deriv (deriv (fun y => e (c0 y t))) x := by
    change v t (x : AddCircle c9) • s t (x : AddCircle c9) = _ ∧
      g t (x : AddCircle c9) • s t (x : AddCircle c9) +
        (v t (x : AddCircle c9)) ^ 2 •
          (h t (x : AddCircle c9) +
            B t (r t (x : AddCircle c9)) (s t (x : AddCircle c9))) = _
    rw [fcQ, fcR, tE0, ck2, tE1, a2K]
    exact ⟨(nQ c0 hc0 t x).1.symm, (nQ c0 hc0 t x).2.symm⟩
  have hD := (ContinuousMap.continuous_curry.tendsto d0).comp hDn
  have hZ := (ContinuousMap.continuous_curry.tendsto z0).comp hZn
  refine ⟨fun j => (Dn j).curry, fun j => (Zn j).curry, d0.curry, z0.curry,
    hD, hZ, hDj, hdj, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro ε hε
  obtain ⟨NR, hNR⟩ := (Metric.tendsto_atTop (u := R) (a := r)).mp hR ε hε
  obtain ⟨ND, hND⟩ :=
    (Metric.tendsto_atTop (u := fun j => (Dn j).curry) (a := d0.curry)).mp hD ε hε
  obtain ⟨NZ, hNZ⟩ :=
    (Metric.tendsto_atTop (u := fun j => (Zn j).curry) (a := z0.curry)).mp hZ ε hε
  refine ⟨max NR (max ND NZ), ?_⟩
  intro j hj t x
  have hval (f f0 : C(Icc a b, X)) (hf : dist f f0 < ε) :
      ‖f t (x : AddCircle c9) - f0 t (x : AddCircle c9)‖ < ε := by
    have hd : dist (f t (x : AddCircle c9))
        (f0 t (x : AddCircle c9)) < ε :=
      (ContinuousMap.dist_apply_le_dist (f := f t) (g := f0 t)
        (x : AddCircle c9)).trans_lt
        ((ContinuousMap.dist_apply_le_dist (f := f) (g := f0) t).trans_lt hf)
    simpa only [dist_eq_norm] using! hd
  have h0 := hval (R j) r (hNR j ((le_max_left _ _).trans hj))
  have h1 := hval (Dn j).curry d0.curry
    (hND j ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hj))
  have h2 := hval (Zn j).curry z0.curry
    (hNZ j ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hj))
  rw [a2L, fcQ] at h0
  rw [(hDj j t x).1, (hdj t x).1] at h1
  rw [(hDj j t x).2, (hdj t x).2] at h2
  exact ⟨h0, h1, h2⟩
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
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem fcx [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K0 K1 K2 : ℝ}
    (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    |deriv (fun y => ajm F c t y + abB F c t y) x| ≤
      oc F c t x * (K1 + 2 * K2 * ah2 F c t x +
        2 * ah2 F c t x *
          (F.metric t).cV (c x t) (abb F c 1 t x)) := by
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let S := afv F c t x
  let H := abb F c 0 t x
  let B := abb F c 1 t x
  let v := oc F c t x
  let k := ah2 F c t x
  let u := g.cV p B
  let r := ajm F c t
  let q := abB F c t
  let A : ℝ → ℝ := fun y => r y + q y
  have ht' := Ioo_subset_Icc_self ht
  have hv : 0 < v := aDl F c hc ht' x
  have hS : g.cV p S = 1 := bxQ F c hc ht' x
  have hH : g.cV p H = k := rfl
  have hB : g.cV p B = u := rfl
  have hA : Qg ℝ ∞ A :=
    (czi F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hq : Qg ℝ ∞ q :=
    (cG9 F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hr : Qg ℝ ∞ r := by
    convert! hA.sub hq using 1
    funext y
    dsimp only [A]
    ring
  have hsplit : ab4 F c t A x =
      ab4 F c t r x + ab4 F c t q x := by
    have hd : Qj A (deriv r x + deriv q x) x :=
      ((hr.differentiable (by simp) x).hasDerivAt).add
      ((hq.differentiable (by simp) x).hasDerivAt)
    rw [ab4, hd.deriv]
    dsimp only [ab4]
    ring
  have cYQ : ab4 F c t q x = 2 * g.inner p H B := by
    have czg := bsO F c hc 0
    have h := cPY F c hc
      (fun z => abb F c 0 z.2 z.1)
      (fun z => abb F c 0 z.2 z.1) czg czg ht x
    change ab4 F c t q x = g.inner p B H + g.inner p H B at h
    rw [g.symm p B H] at h
    linarith
  have kYf : ab4 F c t r x =
      D.j7 D.v9 p ![S, S, S] +
        2 * D.e4 p H S := (kYg F c hc ht x).1
  have hdx : v * ab4 F c t A x = deriv A x := by
    dsimp only [ab4]
    change v * (v⁻¹ * deriv A x) = deriv A x
    rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
  have cZr : |D.j7 D.v9 p ![S, S, S]| ≤ K1 := by
    apply af6.e4_derivative t ht' p
    intro i
    fin_cases i <;> simpa [g] using hS.le
  have m5 : |D.e4 p H S| ≤ K2 * k := by
    have h := bz6 g D.v9
      (M04.isSmoothCovariantTensor_ricciEvaluation D) p
      (fun w hw => af6.e4 t ht' p (w 0) (w 1) (hw 0) (hw 1)) ![H, S]
    simpa [aO.v9, Fin.prod_univ_succ, hH, hS] using h
  let : Bundle.RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hn (Z : Qh (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hN : |g.inner p H B| ≤ k * u := by
    change |inner ℝ H B| ≤ k * u
    simpa only [hn, hH, hB] using abs_real_inner_le_norm H B
  change |deriv A x| ≤ v * (K1 + 2 * K2 * k + 2 * k * u)
  rw [← hdx, hsplit, kYf, cYQ, abs_mul, abs_of_pos hv]
  apply mul_le_mul_of_nonneg_left _ hv.le
  apply abs_le.mpr
  constructor
  · nlinarith only [(abs_le.mp cZr).1, (abs_le.mp m5).1, (abs_le.mp hN).1]
  · nlinarith only [(abs_le.mp cZr).2, (abs_le.mp m5).2, (abs_le.mp hN).2]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
set_option maxHeartbeats 800000 in
theorem kXu
    [T2Space M] (F : bY n M (Icc a b)) {tau s : ℝ}
    (_hat : a < tau) (hts : tau < s) (_hsb : s ≤ b)
    {e : M → W} (he : Qm (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Ql 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {c : ℝ → ℝ → M} (hc : akG F c (Icc tau s))
    (η : ℕ → C(Icc tau s, X))
    (hzero : ∀ (t : Icc tau s) (x : ℝ), η 0 t (x : Qd c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x))
    (hrec : ∀ i (t : Icc tau s) (x : ℝ),
      Qj (fun y : ℝ => η i t (y : Qd c9))
        (oc F c t x • (η (i + 1) t (x : Qd c9) +
          auE (F.connection t) e (ρ (e (c x t)))
            (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (c x t))
              (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x)))
            (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (c x t))
              (η i t (x : Qd c9))))) x) :
    (∀ i (t : Icc tau s) (x : ℝ), η i t (x : Qd c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (abb F c i t x)) ∧
    (∀ i (t : Icc tau s), Qm 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun x => (⟨c x t, abb F c i t x⟩ : Qo (𝓡 n) M))) ∧
    ∀ i, Qi
      (fun z : ℝ × ℝ => (⟨c z.1 z.2, abb F c i z.2 z.1⟩ :
        Qo (𝓡 n) M)) (univ ×ˢ Icc tau s) := by
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  let B := fun (t : ℝ) (z p q : W) => auE (F.connection t) e (ρ z)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z q)
  have hpush : Qf (fun p : Qo (𝓡 n) M =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).continuous.comp
      (he.continuous_tangentMap (by simp))
  have alA (t : Icc tau s) (x : ℝ) : 0 < oc F c t x :=
    Real.sqrt_pos.mpr ((F.metric t).pos _ _ (hc.immersed t t.property x))
  have fcH (i : ℕ) (t : Icc tau s) :
      Qf (fun x : ℝ => η i t (x : Qd c9)) :=
    (η i t).continuous.comp (AddCircle.continuous_mk' c9)
  have hB : Qi
      (fun z : (ℝ × W) × (W × W) => B z.1.1 z.1.2 z.2.1 z.2.2)
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    (epD F he hU hρ).continuousOn
  have kXv (i : ℕ) (t : Icc tau s) :
      Qg ℝ 1 (fun x : ℝ => η i t (x : Qd c9)) := by
    have hbase := hc.wA_regular t t.property
    have hS : Qf (fun x => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
        (afv F c t x) : W)) :=
      hpush.comp (b9M F c hbase
        (hc.immersed t t.property)).continuous
    let bIc : ℝ → (ℝ × W) × (W × W) := fun x => ((t.1, e (c x t)),
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x),
          η i t (x : Qd c9)))
    have hmap : Qf bIc :=
      (continuous_const.prodMk (he.continuous.comp hbase.continuous)).prodMk
        (hS.prodMk (fcH i t))
    have hBi := hB.comp_continuous (f := bIc) hmap (fun x =>
      show bIc x ∈ ((Icc a b ×ˢ U) ×ˢ univ) from
        ⟨⟨hc.aIH t.property, heU (mem_range_self (c x t))⟩, mem_univ _⟩)
    have hRHS : Qf (fun x : ℝ => oc F c t x •
        (η (i + 1) t (x : Qd c9) + B t (e (c x t))
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x))
          (η i t (x : Qd c9)))) :=
      (fHM F c hbase (hc.immersed t t.property)).continuous.smul
        ((fcH (i + 1) t).add hBi)
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hrec i t x).differentiableAt, ?_⟩
    have hd : deriv (fun x : ℝ => η i t (x : Qd c9)) =
        fun x => oc F c t x •
          (η (i + 1) t (x : Qd c9) + B t (e (c x t))
            (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x))
            (η i t (x : Qd c9))) :=
      funext (fun x => (hrec i t x).deriv)
    rw [hd]
    exact hRHS
  have hleft := (boq he hU heU hρ hρe).2.2
  have aaL (i : ℕ)
      (hi : ∀ (t : Icc tau s) (x : ℝ), η i t (x : Qd c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (abb F c i t x))
      (t : Icc tau s) : Qm 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x t, abb F c i t x⟩ : Qo (𝓡 n) M)) := by
    let T : ℝ → Qo 𝓘(ℝ, W) W :=
      fun x => ⟨e (c x t), η i t (x : Qd c9)⟩
    have he1 : ContMDiff (𝓡 n) 𝓘(ℝ, W) 1 e := he.of_le (by simp)
    have hc1 : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun x => c x t) :=
      (hc.wA_regular t t.property).of_le (by norm_num)
    have oq : Qm (𝓘(ℝ, W)).tangent (𝓘(ℝ, W)).tangent 1
        (fun q : W × W => (⟨q.1, q.2⟩ : Qo 𝓘(ℝ, W) W)) := by
      convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
        (I := 𝓘(ℝ, W)) (n := 1)) using 1
      rw [chartedSpaceSelf_prod]
      rfl
    have hT : Qm 𝓘(ℝ, ℝ) (𝓘(ℝ, W)).tangent 1 T :=
      oq.comp ((he1.comp hc1).prodMk (kXv i t).contMDiff)
    have hr := hρ.contMDiffOn_tangentMapWithin (m := 1) (by
      change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top) hU.uniqueMDiffOn
    have hcomp := hr.comp_contMDiff hT (fun x => heU (mem_range_self (c x t)))
    have heq : tangentMapWithin 𝓘(ℝ, W) (𝓡 n) ρ U ∘ T =
        fun x => (⟨c x t, abb F c i t x⟩ : Qo (𝓡 n) M) := by
      funext x
      dsimp only [Function.comp_def, T, tangentMapWithin]
      rw [mfderivWithin_of_isOpen hU (heU (mem_range_self (c x t))), hi t x]
      apply Bundle.TotalSpace.ext (hρe (c x t))
      apply heq_of_eq
      exact hleft (c x t) (abb F c i t x)
    rw [heq] at hcomp
    exact hcomp
  have jg (t : ℝ) (p : M) (Y Z : Qh (𝓡 n) p) (r : ℝ) :
      auE (F.connection t) e p (r • Y) Z =
        r • auE (F.connection t) e p Y Z := by
    ext k
    have hek : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => e q k) :=
      (EuclideanSpace.proj k).contDiff.contMDiff.comp he
    obtain ⟨A, hA⟩ := (M04.cG3 (F.connection t) hek).1 p
    have hrep (v w : Qh (𝓡 n) p) :
        (F.connection t).k8 (fun q => e q k) p v w = A ![v, w] := hA ![v, w]
    change (F.connection t).k8 (fun q => e q k) p (r • Y) Z =
      r * (F.connection t).k8 (fun q => e q k) p Y Z
    rw [hrep, hrep]
    simpa only [Matrix.vecCons, smul_eq_mul] using A.cons_smul ![Z] r Y
  have hident : ∀ i (t : Icc tau s) (x : ℝ), η i t (x : Qd c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (abb F c i t x) := by
    intro i
    induction i with
    | zero => exact hzero
    | succ i hi =>
      intro t x
      have abx : jV (n := n) (fun y => c y t) x =
          oc F c t x • afv F c t x := by
        symm
        change oc F c t x • ((oc F c t x)⁻¹ •
          jV (n := n) (fun y => c y t) x) = _
        rw [smul_smul, mul_inv_cancel₀ (alA t x).ne', one_smul]
      have hcov : adf (F.connection t) (fun y => c y t)
          (fun y => abb F c i t y) x =
          oc F c t x • abb F c (i + 1) t x := by
        change _ = oc F c t x • ((oc F c t x)⁻¹ • _)
        rw [smul_smul, mul_inv_cancel₀ (alA t x).ne', one_smul]
      have hBi : B t (e (c x t))
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x))
          (η i t (x : Qd c9)) =
          auE (F.connection t) e (c x t)
            (afv F c t x) (abb F c i t x) := by
        dsimp only [B]
        rw [hi t x]
        erw [hleft (c x t) (afv F c t x),
          hleft (c x t) (abb F c i t x), hρe (c x t)]
      have hp := hS8
        (F.connection t) he ((hc.wA_regular t t.property).of_le (by norm_num) x)
        (fun y => abb F c i t y) (aaL i hi t x)
      have hp' : Qj (fun y : ℝ => η i t (y : Qd c9))
          (oc F c t x •
            (HAdd.hAdd (α := W) (β := W) (γ := W)
              (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (abb F c (i + 1) t x))
              (B t (e (c x t))
                (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x))
                (η i t (x : Qd c9))))) x := by
        rw [show (fun y : ℝ => η i t (y : AddCircle c9)) =
          (fun y => mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t) (abb F c i t y))
          from funext (hi t)]
        apply hp.congr_deriv
        change HAdd.hAdd (α := W) (β := W) (γ := W)
          (auE (F.connection t) e (c x t)
            (jV (n := n) (fun y => c y t) x) (abb F c i t x))
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
            (adf (F.connection t) (fun y => c y t)
              (fun y => abb F c i t y) x)) = _
        rw [abx, hcov, jg, map_smul, smul_add, hBi]
        exact add_comm _ _
      have hd := congrArg (fun w : W => (oc F c t x)⁻¹ • w)
        ((hrec i t x).unique hp')
      simp only [smul_smul, inv_mul_cancel₀ (alA t x).ne', one_smul] at hd
      exact add_right_cancel hd
  refine ⟨hident, fun i t => aaL i (hident i) t, ?_⟩
  intro i
  apply d5g he hU heU hρ hρe
    (fun z : ℝ × ℝ => c z.1 z.2)
    (fun z => abb F c i z.2 z.1) hc.continuous
  have heval : Qf (fun z : ℝ × ℝ =>
      η i (projIcc tau s hts.le z.2) (z.1 : Qd c9)) :=
    ((η i).continuous.comp (continuous_projIcc.comp continuous_snd)).eval
      ((AddCircle.continuous_mk' c9).comp continuous_fst)
  apply heval.continuousOn.congr
  intro z hz
  exact (hident i ⟨z.2, hz.2⟩ z.1).symm.trans
    (congrArg (fun t : Icc tau s => η i t (z.1 : Qd c9))
      (projIcc_of_mem hts.le hz.2).symm)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {Z : Type w} [Qb Z] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem oeo
    (F : bY n M (Icc a b)) {tau : ℝ} (kB : tau ∈ Icc a b)
    (gamma : Z → ℝ → M)
    (kN : Qf (fun z : Z × ℝ => gamma z.1 z.2))
    (fO : Qf (fun z : Z × ℝ =>
      bsK (n := n) (gamma z.1) z.2))
    (kJ : Qf (fun z : Z × ℝ =>
      dOm (F.connection tau) (gamma z.1) z.2))
    (hC2 : ∀ z, Qm 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    {e : M → W} (he : Qm (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Ql 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p) :
    (∀ z, Qg ℝ 2 (fun x => e (gamma z x))) ∧
    Qf (fun z : Z × ℝ => e (gamma z.1 z.2)) ∧
    Qf (fun z : Z × ℝ => deriv (fun y => e (gamma z.1 y)) z.2) ∧
    Qf (fun z : Z × ℝ => deriv (deriv (fun y => e (gamma z.1 y))) z.2) := by
  have oD (z : Z) : Qg ℝ 2 (fun x => e (gamma z x)) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hC2 z)).contDiff
  have hderiv (z : Z) (x : ℝ) : Qj (fun y => e (gamma z y))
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
  have hpush : Qf (fun p : Qo (𝓡 n) M =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).continuous.comp
      (he.continuous_tangentMap (by simp))
  have hzero : Qf (fun z : Z × ℝ => e (gamma z.1 z.2)) :=
    he.continuous.comp kN
  have fHr : Qf
      (fun z : Z × ℝ => deriv (fun y => e (gamma z.1 y)) z.2) :=
    (hpush.comp fO).congr (fun z => (hderiv z.1 z.2).deriv.symm)
  have hacc : Qf (fun z : Z × ℝ =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z.1 z.2)
        (adf (F.connection tau) (gamma z.1)
          (fun y => jV (n := n) (gamma z.1) y) z.2) : W)) :=
    hpush.comp kJ
  have hB : Qi
      (fun z : (ℝ × W) × W =>
        (auE (F.connection z.1.1) e (ρ z.1.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2) : W))
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    (fHs F he hU hρ).continuousOn
  let bIc : Z × ℝ → (ℝ × W) × W := fun z =>
    ((tau, e (gamma z.1 z.2)), deriv (fun y => e (gamma z.1 y)) z.2)
  have anc : Qf bIc :=
    (continuous_const.prodMk hzero).prodMk fHr
  have hmem (z : Z × ℝ) : bIc z ∈ ((Icc a b ×ˢ U) ×ˢ univ) :=
    ⟨⟨kB, heU (mem_range_self _)⟩, mem_univ _⟩
  have dyZ := hB.comp_continuous (f := bIc) anc hmem
  have hleft := (boq he hU heU hρ hρe).2.2
  have dxC : Qf (fun z : Z × ℝ =>
      (auE (F.connection tau) e (gamma z.1 z.2)
        (jV (n := n) (gamma z.1) z.2)
        (jV (n := n) (gamma z.1) z.2) : W)) := by
    apply dyZ.congr
    intro z
    change auE (F.connection tau) e (ρ (e (gamma z.1 z.2)))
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
      (F.connection tau) he (hC2 z.1) z.2).symm)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open AddCircle PoincareMT.amv
open scoped ContDiff
universe v
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle L, W)
local notation "J" => ((X × X) × X) × ℝ
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem tGo :
    ∃ A : J →L[ℝ] S, ∀ p : J,
      (∀ x : ℝ,
        Qj (fun y : ℝ => p.1.1.1 (y : Qd L))
          (p.1.1.2 (x : Qd L)) x ∧
        Qj (fun y : ℝ => p.1.1.2 (y : Qd L))
          (p.1.2 (x : Qd L)) x) →
      (∀ z : Qd L,
        WithLp.toLp 2 (akB (L := L) 1 0 (by omega) (A p) z) =
          p.1.1.1 z ∧
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) (A p) z) =
          p.1.1.2 z) ∧
      (Qg ℝ ∞ (fun x : ℝ => p.1.1.1 (x : Qd L)) →
        Qg ℝ ∞ (fun s : ℝ => arK (L := L) s (A p))) := by
  classical
  let E : W ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  let T := E.toContinuousLinearMap.compLeftContinuous ℝ (Qd L)
  let C (i : ι) : W →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp E.toContinuousLinearMap
  let P (i : ι) : X →L[ℝ] C(Qd L, ℝ) :=
    (C i).compLeftContinuous ℝ (Qd L)
  let Q0 : J →L[ℝ] X := (ContinuousLinearMap.fst ℝ X X).comp
    ((ContinuousLinearMap.fst ℝ (X × X) X).comp
      (ContinuousLinearMap.fst ℝ ((X × X) × X) ℝ))
  let Q2 : J →L[ℝ] X := (ContinuousLinearMap.snd ℝ (X × X) X).comp
    (ContinuousLinearMap.fst ℝ ((X × X) × X) ℝ)
  let A0 : (X × X) →L[ℝ] S :=
    (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i => dzg.comp ((P i).prodMap (P i))))
  let A : J →L[ℝ] S := A0.comp (Q0.prod Q2)
  have hAi (p : J) (i : ι) : aC4 ℝ (A p) i =
      dzg (P i p.1.1.1, P i p.1.2) := by
    change aC4 ℝ ((aC4 ℝ).symm
      (fun j => dzg (P j p.1.1.1, P j p.1.2))) i = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨A, ?_⟩
  intro p hp
  have hs (i : ι) := kYq (P i p.1.1.1)
    (P i p.1.1.2) (P i p.1.2)
    (fun x => (C i).hasFDerivAt.comp_hasDerivAt x (hp x).1)
    (fun x => (C i).hasFDerivAt.comp_hasDerivAt x (hp x).2)
  have hcoeff (i : ι) (n : ℤ) :
      aDm.symm (aC4 ℝ (A p) i) n =
        ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
          fourierCoeff (Complex.ofRealCLM.compLeftContinuous ℝ (Qd L)
            (P i p.1.1.1)) n := by
    rw [hAi]
    exact (hs i).1 n
  have hzero : akB (L := L) 1 0 (by omega) (A p) = T p.1.1.1 := by
    ext z i
    change b9N (L := L) 1 0 (by omega)
      (aC4 ℝ (A p) i) z = E (p.1.1.1 z) i
    rw [hAi, (hs i).2.1]
    rfl
  have aTp (z : Qd L) :
      WithLp.toLp 2 (akB (L := L) 1 0 (by omega) (A p) z) = p.1.1.1 z := by
    rw [hzero]
    exact E.symm_apply_apply (p.1.1.1 z)
  refine ⟨?_, ?_⟩
  · intro z
    refine ⟨aTp z, ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hd := E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (eLg (L := L) (k := 1) (j := 0) (by omega) (A p) x)
    change HasDerivAt (fun y : ℝ => E.symm
      (akB (L := L) 1 0 (by omega) (A p) (y : AddCircle L))) _ x at hd
    have hf : (fun y : ℝ => E.symm
        (akB (L := L) 1 0 (by omega) (A p) (y : AddCircle L))) =
        fun y : ℝ => p.1.1.1 (y : Qd L) := funext (fun y => aTp (y : Qd L))
    rw [hf] at hd
    exact hd.unique (hp x).1
  · intro hsm
    have hsm' : Qg ℝ ∞ (fun x : ℝ => T p.1.1.1 (x : Qd L)) :=
      E.toContinuousLinearMap.contDiff.comp hsm
    obtain ⟨w, hw, _hrec, _hbase, amZ⟩ :=
      kYo (T p.1.1.1) hsm'
    have heq : A p = w := by
      apply (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).injective
      funext i
      apply aDm.symm.injective
      apply lp.ext
      funext n
      exact (hcoeff i n).trans (hw i n).symm
    rw [heq]
    exact amZ
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open AddCircle Filter PoincareMT.amv
open scoped ContDiff Topology
namespace PoincareMT.u9
theorem tIx
    {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
    (f f1 f2 : C(Qd L, ι → ℝ))
    (fn fn1 fn2 : ℕ → C(Qd L, ι → ℝ))
    (h1 : ∀ x : ℝ, Qj (fun y : ℝ => f (y : Qd L))
      (f1 (x : Qd L)) x)
    (h2 : ∀ x : ℝ, Qj (fun y : ℝ => f1 (y : Qd L))
      (f2 (x : Qd L)) x)
    (hn1 : ∀ j (x : ℝ), Qj (fun y : ℝ => fn j (y : Qd L))
      (fn1 j (x : Qd L)) x)
    (hn2 : ∀ j (x : ℝ), Qj (fun y : ℝ => fn1 j (y : Qd L))
      (fn2 j (x : Qd L)) x)
    (hfn : Tendsto fn atTop (𝓝 f)) (kZt : Tendsto fn2 atTop (𝓝 f2)) :
    ∃ (w : State ((ℤ × Fin 2) × ι)) (wn : ℕ → State ((ℤ × Fin 2) × ι)),
      akB (L := L) 1 0 (by omega) w = f ∧
      (∀ j, akB (L := L) 1 0 (by omega) (wn j) = fn j) ∧
      Tendsto wn atTop (𝓝 w) ∧
      ∀ j, Qg ℝ ∞ (fun x : ℝ => fn j (x : Qd L)) →
        Qg ℝ ∞ (fun s : ℝ => arK (L := L) s (wn j)) := by
  classical
  let P (i : ι) : C(Qd L, ι → ℝ) →L[ℝ] C(Qd L, ℝ) :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).compLeftContinuous ℝ (Qd L)
  let A : (C(Qd L, ι → ℝ) × C(Qd L, ι → ℝ)) →L[ℝ]
      State ((ℤ × Fin 2) × ι) :=
    (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i => dzg.comp ((P i).prodMap (P i))))
  have hAi (g h : C(Qd L, ι → ℝ)) (i : ι) :
      aC4 ℝ (A (g, h)) i = dzg (P i g, P i h) := by
    change aC4 ℝ ((aC4 ℝ).symm
      (fun j => dzg (P j g, P j h))) i = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have kZu (g g1 g2 : C(Qd L, ι → ℝ))
      (hg1 : ∀ x : ℝ, Qj (fun y : ℝ => g (y : Qd L))
        (g1 (x : Qd L)) x)
      (hg2 : ∀ x : ℝ, Qj (fun y : ℝ => g1 (y : Qd L))
        (g2 (x : Qd L)) x) :
      (∀ i (n : ℤ), aDm.symm (aC4 ℝ (A (g, g2)) i) n =
        ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
          fourierCoeff (Complex.ofRealCLM.compLeftContinuous ℝ (Qd L) (P i g)) n) ∧
      akB (L := L) 1 0 (by omega) (A (g, g2)) = g := by
    have hs (i : ι) := kYq (P i g) (P i g1) (P i g2)
      (fun x => (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        x (hg1 x))
      (fun x => (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        x (hg2 x))
    refine ⟨?_, ?_⟩
    · intro i n
      rw [hAi]
      exact (hs i).1 n
    · ext x i
      change b9N (L := L) 1 0 (by omega)
        (aC4 ℝ (A (g, g2)) i) x = g x i
      rw [hAi, (hs i).2.1]
      rfl
  refine ⟨A (f, f2), fun j => A (fn j, fn2 j), (kZu f f1 f2 h1 h2).2,
    fun j => (kZu (fn j) (fn1 j) (fn2 j) (hn1 j) (hn2 j)).2,
    A.continuous.continuousAt.tendsto.comp (hfn.prodMk_nhds kZt), ?_⟩
  intro j hj
  obtain ⟨v, hv, _hrec, _hbase, amZ⟩ :=
    kYo (fn j) hj
  have heq : A (fn j, fn2 j) = v := by
    apply (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).injective
    funext i
    apply aDm.symm.injective
    apply lp.ext
    funext n
    exact ((kZu (fn j) (fn1 j) (fn2 j) (hn1 j) (hn2 j)).1 i n).trans (hv i n).symm
  change ContDiff ℝ ∞ (fun s : ℝ =>
    arK (L := L) s (A (fn j, fn2 j)))
  rw [heq]
  exact amZ
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T2Space M] {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem hT5
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let de : TangentSpace (𝓡 n) (c x t) →L[ℝ] W :=
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
    HasDerivAt (fun y => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t)
      (abb F c i t y) : W))
      (oc F c t x • (de (abb F c (i + 1) t x) +
        auE (F.connection t) e (c x t)
          (afv F c t x) (abb F c i t x))) x := by
  classical
  dsimp only
  let p := c x t
  let D := F.connection t
  let v := oc F c t x
  let S := afv F c t x
  let J := abb F c i t x
  let J1 := abb F c (i + 1) t x
  let de : TangentSpace (𝓡 n) p →L[ℝ] W := mfderiv (𝓡 n) 𝓘(ℝ, W) e p
  have hv : v ≠ 0 := (aDl F c hc (Ioo_subset_Icc_self ht) x).ne'
  have hX : jV (fun y => c y t) x = v • S := by
    dsimp only [S, afv]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDX : adf D (fun y => c y t)
      (fun y => abb F c i t y) x = v • J1 := by
    change _ = v • (v⁻¹ • _)
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hE : auE D e p (v • S) J = v • auE D e p S J := by
    ext k
    have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => e q k) :=
      (EuclideanSpace.proj k).contDiff.contMDiff.comp he
    obtain ⟨L, hL⟩ := (M04.cG3 D hf).1 p
    have hu (Y : TangentSpace (𝓡 n) p) : Function.update ![S, J] 0 Y = ![Y, J] := by
      ext j
      fin_cases j <;> simp [Function.update]
    change D.k8 (fun q => e q k) p (v • S) J =
      v * D.k8 (fun q => e q k) p S J
    simpa [hu, ← hL, smul_eq_mul] using L.map_update_smul ![S, J] 0 v S
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hd := hV7 D he aak
    (fun y => abb F c i t y) (grv F c hc ht i x)
  change HasDerivAt (fun y => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t)
    (abb F c i t y) : W))
    (auE D e p (jV (fun y => c y t) x) J +
      de (adf D (fun y => c y t)
        (fun y => abb F c i t y) x)) x at hd
  rw [hX, hDX, hE, map_smul] at hd
  convert! hd using 1
  dsimp only [v, D, p, S, J, J1, de]
  simp only [smul_add]
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
theorem kXw
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    {E1 E2 E3 : ℝ} (_hE1 : 0 ≤ E1) (_hE2 : 0 ≤ E2) (_hE3 : 0 ≤ E3)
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
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t) (abb F c i t y)
    let v := oc F c t x
    let k := ah2 F c t x
    let hj := fun j => (F.metric t).cV (c x t) (abb F c j t x)
    ‖deriv (deriv eta) x‖ ≤
      |deriv (oc F c t) x| * (E2 * hj i + E1 * hj (i + 1)) +
        v ^ 2 * (E3 * hj i + E2 * k * hj i + 2 * E2 * hj (i + 1) +
          E1 * hj (i + 2)) := by
  classical
  dsimp only
  let D := F.connection t
  let p := c x t
  let v := oc F c t x
  let vx := deriv (oc F c t) x
  let S := afv F c t
  let H := adK F c t
  let J := abb F c i t
  let J1 := abb F c (i + 1) t
  let J2 := abb F c (i + 2) t x
  let de (y : ℝ) : TangentSpace (𝓡 n) (c y t) →L[ℝ] W :=
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t)
  let E (y : ℝ) := auE D e (c y t)
  let T : ι → r6 n M 2 :=
    fun k q w => D.k8 (fun z => e z k) q (w 0) (w 1)
  let T0 := WithLp.toLp 2 (fun k => D.j7 (T k) p ![S x, S x, J x])
  let eta : ℝ → W := fun y => de y (J y)
  let C : ℝ → W := fun y => de y (J1 y) + E y (S y) (J y)
  let C2 := de x J2 + (2 : ℝ) • E x (S x) (J1 x) + E x (H x) (J x) + T0
  let hj := fun j => (F.metric t).cV p (abb F c j t x)
  let k := ah2 F c t x
  have hv : v ≠ 0 := (aDl F c hc (Ioo_subset_Icc_self ht) x).ne'
  have hX : jV (fun y => c y t) x = v • S x := by
    dsimp only [S, afv]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDS : adf D (fun y => c y t) S x = v • H x := by
    dsimp only [H, adK, arh]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDJ : adf D (fun y => c y t) J x = v • J1 x := by
    change _ = v • (v⁻¹ • _)
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have bqm (j : ι) : vX (T j) :=
    M04.cG3 D ((EuclideanSpace.proj j).contDiff.contMDiff.comp he)
  have jpI (Y Z : TangentSpace (𝓡 n) p) : E x (v • Y) Z = v • E x Y Z := by
    ext j
    obtain ⟨L, hL⟩ := (bqm j).1 p
    have hu (A : TangentSpace (𝓡 n) p) : Function.update ![Y, Z] 0 A = ![A, Z] := by
      ext q
      fin_cases q <;> simp [Function.update]
    change T j p ![v • Y, Z] = v * T j p ![Y, Z]
    simpa only [hu, ← hL, smul_eq_mul] using L.map_update_smul ![Y, Z] 0 v Y
  have kX7 (Y Z : TangentSpace (𝓡 n) p) : E x Y (v • Z) = v • E x Y Z := by
    ext j
    obtain ⟨L, hL⟩ := (bqm j).1 p
    have hu (A : TangentSpace (𝓡 n) p) : Function.update ![Y, Z] 1 A = ![Y, A] := by
      ext q
      fin_cases q <;> simp [Function.update]
    change T j p ![Y, v • Z] = v * T j p ![Y, Z]
    simpa only [hu, ← hL, smul_eq_mul] using L.map_update_smul ![Y, Z] 1 v Z
  have hT0 : WithLp.toLp 2 (fun j => D.j7 (T j) p
      ![v • S x, S x, J x]) = v • T0 := by
    ext j
    obtain ⟨L, hL⟩ :=
      (M04.aBA D (bqm j)).1 p
    have hu (A : TangentSpace (𝓡 n) p) : Function.update ![S x, S x, J x] 0 A =
        ![A, S x, J x] := by
      ext q
      fin_cases q <;> simp [Function.update]
    change D.j7 (T j) p ![v • S x, S x, J x] =
      v * D.j7 (T j) p ![S x, S x, J x]
    simpa only [hu, ← hL, smul_eq_mul] using L.map_update_smul ![S x, S x, J x] 0 v (S x)
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hJ1 := hT5 F c hc he (i + 1) ht x
  change HasDerivAt (fun y => de y (J1 y))
    (v • (de x J2 + E x (S x) (J1 x))) x at hJ1
  have hlG := ofs D he aak S J
    (jpJ F c hc ht x)
    (grv F c hc ht i x)
  change HasDerivAt (fun y => E y (S y) (J y))
    (WithLp.toLp 2 (fun j => D.j7 (T j) p
        ![jV (fun y => c y t) x, S x, J x]) +
      E x (adf D (fun y => c y t) S x) (J x) +
      E x (S x) (adf D (fun y => c y t) J x)) x at hlG
  rw [hX, hDS, hDJ, hT0, jpI, kX7] at hlG
  have hC : HasDerivAt C (v • C2) x := by
    apply (hJ1.add hlG).congr_deriv
    dsimp only [C2]
    simp only [smul_add, smul_smul]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have oM : ContDiff ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have fO : deriv eta = fun y => oc F c t y • C y := by
    funext y
    exact (hT5 F c hc he i ht y).deriv
  have kJ : deriv (deriv eta) x = v ^ 2 • C2 + vx • C x := by
    rw [fO]
    have hd := ((oM.differentiable (by simp) x).hasDerivAt).fun_smul hC
    simpa only [Pi.smul_apply, v, vx, smul_smul, pow_two] using hd.deriv
  have hS : (F.metric t).cV p (S x) = 1 :=
    bxQ F c hc (Ioo_subset_Icc_self ht) x
  have hH : (F.metric t).cV p (H x) = k := rfl
  have hEJ : ‖E x (S x) (J x)‖ ≤ E2 * hj i := by
    have hh := hE (S x) (J x)
    change ‖E x (S x) (J x)‖ ≤ E2 * (F.metric t).cV p (S x) * hj i at hh
    simpa only [hS, mul_one] using hh
  have tFT : ‖E x (S x) (J1 x)‖ ≤ E2 * hj (i + 1) := by
    have hh := hE (S x) (J1 x)
    change ‖E x (S x) (J1 x)‖ ≤
      E2 * (F.metric t).cV p (S x) * hj (i + 1) at hh
    simpa only [hS, mul_one] using hh
  have tFU : ‖E x (H x) (J x)‖ ≤ E2 * k * hj i := by
    have hh := hE (H x) (J x)
    change ‖E x (H x) (J x)‖ ≤ E2 * (F.metric t).cV p (H x) * hj i at hh
    simpa only [hH] using hh
  have dlR : ‖T0‖ ≤ E3 * hj i := by
    have hh := hT (S x) (S x) (J x)
    change ‖T0‖ ≤ E3 * (F.metric t).cV p (S x) *
      (F.metric t).cV p (S x) * hj i at hh
    simpa only [hS, mul_one] using hh
  have bpU : ‖C x‖ ≤ E2 * hj i + E1 * hj (i + 1) := by
    calc
      ‖C x‖ ≤ ‖de x (J1 x)‖ + ‖E x (S x) (J x)‖ := norm_add_le _ _
      _ ≤ E1 * hj (i + 1) + E2 * hj i := add_le_add (hde (J1 x)) hEJ
      _ = _ := add_comm _ _
  have htwo : ‖(2 : ℝ) • E x (S x) (J1 x)‖ ≤ 2 * E2 * hj (i + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left tFT (by norm_num : (0 : ℝ) ≤ 2)
  have tFV : ‖C2‖ ≤
      E3 * hj i + E2 * k * hj i + 2 * E2 * hj (i + 1) + E1 * hj (i + 2) := by
    have hnorm : ‖C2‖ ≤
        ‖de x J2‖ + ‖(2 : ℝ) • E x (S x) (J1 x)‖ + ‖E x (H x) (J x)‖ + ‖T0‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))) (le_refl _))
    have hsum := hnorm.trans (add_le_add (add_le_add (add_le_add (hde J2) htwo) tFU) dlR)
    change ‖C2‖ ≤ E1 * hj (i + 2) + 2 * E2 * hj (i + 1) + E2 * k * hj i + E3 * hj i at hsum
    linarith only [hsum]
  change ‖deriv (deriv eta) x‖ ≤ |vx| * (E2 * hj i + E1 * hj (i + 1)) +
    v ^ 2 * (E3 * hj i + E2 * k * hj i + 2 * E2 * hj (i + 1) + E1 * hj (i + 2))
  rw [kJ]
  calc
    ‖v ^ 2 • C2 + vx • C x‖ ≤ ‖v ^ 2 • C2‖ + ‖vx • C x‖ := norm_add_le _ _
    _ = v ^ 2 * ‖C2‖ + |vx| * ‖C x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg v)]
    _ ≤ v ^ 2 * (E3 * hj i + E2 * k * hj i + 2 * E2 * hj (i + 1) + E1 * hj (i + 2)) +
        |vx| * (E2 * hj i + E1 * hj (i + 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left tFV (sq_nonneg v))
        (mul_le_mul_of_nonneg_left bpU (abs_nonneg vx))
    _ = _ := add_comm _ _
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
set_option maxHeartbeats 800000 in
theorem tJD
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) (hi : bom F c J)
    {tau s : ℝ} (hat : a < tau) (hts : tau < s) (abC : Icc tau s ⊆ J)
    {psi : ℝ → ℝ} (aad : ContDiff ℝ 2 psi) (hpos : ∀ x, 0 < deriv psi x)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p) :
    let d := fun x t => c (psi x) t
    let q := fun x t => e (d x t)
    let v := fun x t => oc F d t x
    let K := fun (i : ℕ) (t x : ℝ) => match i with
      | 0 => afv F c t x
      | i + 1 => abb F c i t x
    let R : ℕ → ℝ → ℝ → W :=
      fun i x t => mfderiv (𝓡 n) 𝓘(ℝ, W) e (d x t) (K i t (psi x))
    let B := fun (t : ℝ) (z p h : W) => auE (F.connection t) e (ρ z)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z h)
    ContinuousOn (fun z : ℝ × ℝ => q z.1 z.2) (univ ×ˢ Icc tau s) ∧
      ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (univ ×ˢ Icc tau s) ∧
      (∀ i, ContinuousOn (fun z : ℝ × ℝ => R i z.1 z.2) (univ ×ˢ Icc tau s)) ∧
      (∀ t ∈ Icc tau s, ∀ x, HasDerivAt (fun y => q y t) (v x t • R 0 x t) x) ∧
      ∀ i, ∀ t ∈ Icc tau s, ∀ x, HasDerivAt (fun y => R i y t)
        (v x t • (B t (q x t) (R 0 x t) (R i x t) + R (i + 1) x t)) x := by
  let d := fun x t => c (psi x) t
  let q := fun x t => e (d x t)
  let v := fun x t => oc F d t x
  let K := fun (i : ℕ) (t x : ℝ) => match i with
    | 0 => afv F c t x
    | i + 1 => abb F c i t x
  let R : ℕ → ℝ → ℝ → W :=
    fun i x t => mfderiv (𝓡 n) 𝓘(ℝ, W) e (d x t) (K i t (psi x))
  let B := fun (t : ℝ) (z p h : W) => auE (F.connection t) e (ρ z)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z h)
  let A : ℝ × ℝ → ℝ × ℝ := fun z => (psi z.1, z.2)
  have hA : Continuous A := (aad.continuous.comp continuous_fst).prodMk continuous_snd
  have hAJ : MapsTo A (univ ×ˢ Icc tau s) (univ ×ˢ J) :=
    fun z hz => ⟨mem_univ _, abC hz.2⟩
  have hAS : MapsTo A (univ ×ˢ Icc tau s) (univ ×ˢ Icc tau s) :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have z4 := b9I hc he
  have hq : ContinuousOn (fun z : ℝ × ℝ => q z.1 z.2) (univ ×ˢ Icc tau s) :=
    z4.2.2.1.comp hA.continuousOn hAJ
  have d5x : ContinuousOn (fun z : ℝ × ℝ => oc F c z.2 (psi z.1))
      (univ ×ˢ Icc tau s) :=
    (jpK F hc).1.comp hA.continuousOn hAJ
  have alA (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) : 0 < oc F c t x :=
    Real.sqrt_pos.mpr ((F.metric t).pos _ _ (hc.immersed t (abC ht) x))
  have c9d (x : ℝ) : HasDerivAt psi (deriv psi x) x :=
    (aad.differentiable (by norm_num) x).hasDerivAt
  have epM (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
      v x t = deriv psi x * oc F c t (psi x) :=
    cr5 F c ((hc.wA_regular t (abC ht)).mdifferentiable
      (by norm_num) (psi x)) (c9d x) (hpos x).le
  have hv : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (univ ×ˢ Icc tau s) :=
    (((aad.deriv' (n := 1)).continuous.comp continuous_fst).continuousOn.mul d5x).congr
      (fun z hz => epM z.2 hz.2 z.1)
  have hpush : Continuous (fun p : TangentBundle (𝓡 n) M =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).continuous.comp
      (he.continuous_tangentMap (by simp))
  have hR : ∀ i, ContinuousOn (fun z : ℝ × ℝ => R i z.1 z.2) (univ ×ˢ Icc tau s) := by
    intro i
    cases i with
    | zero =>
      have fO := z4.2.2.2.1.comp hA.continuousOn hAJ
      have hnorm := (d5x.inv₀ (fun z hz => (alA z.2 hz.2 (psi z.1)).ne')).smul fO
      apply hnorm.congr
      intro z hz
      change mfderiv (𝓡 n) 𝓘(ℝ, W) e (c (psi z.1) z.2)
          ((oc F c z.2 (psi z.1))⁻¹ •
            jV (n := n) (fun y => c y z.2) (psi z.1)) =
        (oc F c z.2 (psi z.1))⁻¹ • deriv (fun y => e (c y z.2)) (psi z.1)
      rw [map_smul, (z4.2.1 z.2 (abC hz.2) (psi z.1)).deriv]
    | succ i =>
      exact (hpush.comp_continuousOn (hi.dOp tau s hat hts.le abC i)).comp
        hA.continuousOn hAS
  have hleft := (boq he hU heU hρ hρe).2.2
  have a2K (i : ℕ) (t x : ℝ) :
      B t (q x t) (R 0 x t) (R i x t) =
        auE (F.connection t) e (d x t) (K 0 t (psi x)) (K i t (psi x)) := by
    dsimp only [B, q, R]
    erw [hleft (d x t) (K 0 t (psi x)), hleft (d x t) (K i t (psi x)), hρe (d x t)]
  have hB : ContinuousOn
      (fun z : (ℝ × W) × (W × W) => (B z.1.1 z.1.2 z.2.1 z.2.2 : W))
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    (epD F he hU hρ).continuousOn
  have hmap (i : ℕ) : ContinuousOn
      (fun z : ℝ × ℝ => ((z.2, q z.1 z.2), (R 0 z.1 z.2, R i z.1 z.2)))
      (univ ×ˢ Icc tau s) :=
    (continuous_snd.continuousOn.prodMk hq).prodMk ((hR 0).prodMk (hR i))
  have hmaps (i : ℕ) : MapsTo
      (fun z : ℝ × ℝ => ((z.2, q z.1 z.2), (R 0 z.1 z.2, R i z.1 z.2)))
      (univ ×ˢ Icc tau s) ((Icc a b ×ˢ U) ×ˢ univ) :=
    fun z hz => ⟨⟨hc.aIH (abC hz.2), heU (mem_range_self _)⟩, mem_univ _⟩
  have hBR (i : ℕ) :=
    hB.comp (s := univ ×ˢ Icc tau s) (hmap i) (hmaps i)
  have hRHS (i : ℕ) : ContinuousOn
      (fun z : ℝ × ℝ => v z.1 z.2 •
        (B z.2 (q z.1 z.2) (R 0 z.1 z.2) (R i z.1 z.2) + R (i + 1) z.1 z.2))
      (univ ×ˢ Icc tau s) := hv.smul ((hBR i).add (hR (i + 1)))
  have aev (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
      jV (n := n) (fun y => c y t) x = oc F c t x • K 0 t x := by
    symm
    change oc F c t x • ((oc F c t x)⁻¹ •
      jV (n := n) (fun y => c y t) x) = _
    rw [smul_smul, mul_inv_cancel₀ (alA t ht x).ne', one_smul]
  have cG7 (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
      HasDerivAt (fun y => q y t) (v x t • R 0 x t) x := by
    have hd := (z4.2.1 t (abC ht) (psi x)).scomp x (c9d x)
    apply hd.congr_deriv
    change deriv psi x • (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c (psi x) t)
      (jV (n := n) (fun y => c y t) (psi x))) = v x t • R 0 x t
    rw [aev t ht (psi x), map_smul, smul_smul, ← epM t ht x]
  have fIi (i : ℕ) (t x : ℝ) : K (i + 1) t x =
      (oc F c t x)⁻¹ • adf (F.connection t)
        (fun y => c y t) (K i t) x := by
    cases i <;> rfl
  have kYZ (i : ℕ) (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
      adf (F.connection t) (fun y => c y t) (K i t) x =
        oc F c t x • K (i + 1) t x := by
    rw [fIi, smul_smul, mul_inv_cancel₀ (alA t ht x).ne', one_smul]
  have hKi (i : ℕ) (t : ℝ) (ht : t ∈ interior J) (x : ℝ) :
      ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun y => (⟨c y t, K i t y⟩ : TangentBundle (𝓡 n) M)) x := by
    cases i with
    | zero =>
      exact b9M F c (t := t)
        (hc.wA_regular t (interior_subset ht)) (hc.immersed t (interior_subset ht)) x
    | succ i =>
      have hm : (x, t) ∈ univ ×ˢ interior J := ⟨mem_univ _, ht⟩
      have kY5 := ((hi.cG0 i) (x, t) hm).contMDiffAt
        ((isOpen_univ.prod isOpen_interior).mem_nhds hm)
      have w8 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun y : ℝ => (y, t)) x :=
        (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
      exact kY5.comp x w8
  have jg (t : ℝ) (p : M) (X Y : TangentSpace (𝓡 n) p) (r : ℝ) :
      auE (F.connection t) e p (r • X) Y =
        r • auE (F.connection t) e p X Y := by
    ext i
    have hei : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => e q i) :=
      (EuclideanSpace.proj i).contDiff.contMDiff.comp he
    obtain ⟨T, hT⟩ := (M04.cG3 (F.connection t) hei).1 p
    have hrep (v w : TangentSpace (𝓡 n) p) :
        (F.connection t).k8 (fun q => e q i) p v w = T ![v, w] := hT ![v, w]
    change (F.connection t).k8 (fun q => e q i) p (r • X) Y =
      r * (F.connection t).k8 (fun q => e q i) p X Y
    rw [hrep, hrep]
    simpa only [Matrix.vecCons, smul_eq_mul] using T.cons_smul ![Y] r X
  have hder (i : ℕ) (t : ℝ) (ht : t ∈ Ioo tau s) (x : ℝ) :
      HasDerivAt (fun y => R i y t)
        (v x t • (B t (q x t) (R 0 x t) (R i x t) + R (i + 1) x t)) x := by
    have htS : t ∈ Icc tau s := Ioo_subset_Icc_self ht
    have htI : t ∈ interior J := interior_mono abC (by simpa only [interior_Icc] using ht)
    have hYG : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 psi x :=
      (aad.of_le (by norm_num)).contMDiff.contMDiffAt
    have hd : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun y => d y t) x :=
      (((hc.wA_regular t (abC htS)).comp aad.contMDiff).of_le (by norm_num)) x
    have hY : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun y => (⟨d y t, K i t (psi y)⟩ : TangentBundle (𝓡 n) M)) x :=
      (hKi i t htI (psi x)).comp x hYG
    have abx : jV (n := n) (fun y => d y t) x = v x t • K 0 t (psi x) := by
      rw [b47
        ((hc.wA_regular t (abC htS)).mdifferentiable (by norm_num) (psi x))
        (c9d x), aev t htS (psi x), smul_smul, ← epM t htS x]
    have hcov : adf (F.connection t)
        (fun y => d y t) (fun y => K i t (psi y)) x = v x t • K (i + 1) t (psi x) := by
      rw [pullback_comp (F.connection t)
        ((hKi i t htI (psi x)).mdifferentiableAt (by norm_num)) (c9d x),
        kYZ i t htS (psi x), smul_smul, ← epM t htS x]
    have hp := hS8
      (F.connection t) he hd (fun y => K i t (psi y)) hY
    apply hp.congr_deriv
    change HAdd.hAdd (α := W) (β := W) (γ := W)
      (auE (F.connection t) e (d x t)
        (jV (n := n) (fun y => d y t) x) (K i t (psi x)))
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (d x t)
        (adf (F.connection t)
          (fun y => d y t) (fun y => K i t (psi y)) x)) =
      v x t • (B t (q x t) (R 0 x t) (R i x t) + R (i + 1) x t)
    rw [abx, hcov, jg, map_smul, smul_add, a2K]
  refine ⟨hq, hv, hR, cG7, ?_⟩
  intro i
  exact tJS Ioo_subset_Icc_self
    (by rw [closure_Ioo hts.ne]) (hR i) (hRHS i) (hder i)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem oie
    (F : bY n M (Icc a b)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) {U : Set W} (hU : IsOpen U)
    (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {t : ℝ} (ht : t ∈ Icc a b) {L : ℝ} (hL : 0 < L) {γ : ℝ → M}
    (hγp : Function.Periodic γ L) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 γ)
    (ajq : ∀ x, jV (n := n) γ x ≠ 0)
    (hunit : ∀ x, oc F (fun y _ => γ y) t x = 1)
    {eps : ℝ} (oQ : 0 < eps) :
    let c := fun x => e (γ x)
    ∃ r : ℝ → W, ∃ m : ℝ, 0 < m ∧ |m - 1| < eps ∧
      ContDiff ℝ ∞ r ∧ Function.Periodic r L ∧
      (∀ x, r x ∈ U ∧ e (ρ (r x)) = r x) ∧
      (∀ x, mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r x) (deriv r x) ≠ 0) ∧
      (∀ x, oc F (fun y _ => ρ (r y)) t x = m) ∧
      ∀ x, ‖r x - c x‖ < eps ∧ ‖deriv r x - deriv c x‖ < eps ∧
        ‖deriv (deriv r) x - deriv (deriv c) x‖ < eps := by
  let c := fun x => e (γ x)
  have hc : ContDiff ℝ 2 c :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp hγ).contDiff
  have hcp : Function.Periodic c L := hγp.comp e
  have hcU (x : ℝ) : c x ∈ U := heU (mem_range_self (γ x))
  have hP : ContDiffOn ℝ ∞ (e ∘ ρ) U :=
    (boq he hU heU hρ hρe).1
  have hPU : MapsTo (e ∘ ρ) U U := fun z _ => heU (mem_range_self (ρ z))
  have hPP (z : W) (_hz : z ∈ U) : (e ∘ ρ) ((e ∘ ρ) z) = (e ∘ ρ) z := by
    simp only [Function.comp_apply, hρe]
  have hfix (x : ℝ) : (e ∘ ρ) (c x) = c x := by simp only [Function.comp_apply, c, hρe]
  have abx (d : ℝ → W) (hd : ContDiff ℝ 1 d) (hdU : ∀ x, d x ∈ U) (x : ℝ) :
      jV (n := n) (fun y => ρ (d y)) x =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (d x) (deriv d x) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ d) x) 1 = _
    erw [mfderiv_comp x
      ((hρ.contMDiffAt (hU.mem_nhds (hdU x))).mdifferentiableAt (by simp))
      ((hd.contMDiff x).mdifferentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  have oif (x : ℝ) : mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (c x) (deriv c x) =
      jV (n := n) γ x := by
    rw [← abx c (hc.of_le (by norm_num)) hcU x]
    have hid : (fun y => ρ (c y)) = γ := funext fun y => hρe (γ y)
    rw [hid]
  let Q : W × W → ℝ := fun z => (F.metric t).inner (ρ z.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2)
  have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ univ) :=
    (cG1 F hU hρ
      (f := fun _ => (0 : ℝ)) contMDiff_const).1.comp
        ((contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
        (fun _ hz => ⟨⟨ht, hz.1⟩, mem_univ _⟩)
  let O := (U ×ˢ (univ : Set W)) ∩ Q ⁻¹' Ioi 0
  have hO : IsOpen O := hQ.continuousOn.isOpen_inter_preimage
    (hU.prod isOpen_univ) isOpen_Ioi
  let σ := fun z => Real.sqrt (Q z)
  have hσ : ContDiffOn ℝ ∞ σ O :=
    (hQ.mono inter_subset_left).sqrt (fun _ hz => hz.2.ne')
  have hcO (x : ℝ) : (c x, deriv c x) ∈ O := by
    refine ⟨⟨hcU x, mem_univ _⟩, ?_⟩
    change 0 < (F.metric t).inner (ρ (c x))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (c x) (deriv c x))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (c x) (deriv c x))
    rw [oif x]
    change 0 < (F.metric t).inner (ρ (e (γ x))) (jV γ x) (jV γ x)
    rw [hρe]
    exact (F.metric t).pos _ _ (ajq x)
  have hσc : (fun x => σ (c x, deriv c x)) = fun _ => (1 : ℝ) := by
    funext x
    change Real.sqrt ((F.metric t).inner (ρ (c x))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (c x) (deriv c x))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (c x) (deriv c x))) = 1
    rw [oif x]
    change Real.sqrt ((F.metric t).inner (ρ (e (γ x)))
      (jV γ x) (jV γ x)) = 1
    rw [hρe]
    exact hunit x
  obtain ⟨δ, hδ, jqs⟩ := tJF hL hc hcp oQ
  have hden : 0 < 4 * L + 23 := by positivity
  let η := min (1 / 2) (min eps (δ / (4 * L + 23))) / 2
  have hmin : 0 < min (1 / 2) (min eps (δ / (4 * L + 23))) :=
    lt_min (by norm_num) (lt_min oQ (div_pos hδ hden))
  have hη : 0 < η := half_pos hmin
  have bRU : η < min (1 / 2) (min eps (δ / (4 * L + 23))) := half_lt_self hmin
  have cP6 : η < 1 / 2 := bRU.trans_le (min_le_left _ _)
  have tJG : η < eps := bRU.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have kZS : η * (4 * L + 23) < δ := (lt_div_iff₀ hden).mp
    (bRU.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hηL : 4 * L * η < δ := by nlinarith only [kZS, hη]
  have hη4 : 4 * η < δ := by nlinarith only [kZS, hη, mul_pos hL hη]
  have tJI : 18 * η < δ := by nlinarith only [kZS, hη, mul_pos hL hη]
  obtain ⟨θ, hθ, tJJ⟩ := tJK
    hO (hσ.of_le (by simp)) hL hc hcp hcO hη
  let tol := min (δ / 2) (θ / 2)
  have bgT : 0 < tol := lt_min (half_pos hδ) (half_pos hθ)
  have htδ : tol < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have htθ : tol < θ := (min_le_right _ _).trans_lt (half_lt_self hθ)
  obtain ⟨h, hh, hhp, hZ7, happ⟩ := oig
    hU hP hPU hPP hL hc hcp (by rintro _ ⟨x, rfl⟩; exact hcU x) hfix bgT
  have hh2 : ContDiff ℝ 2 h := hh.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have tJL (x : ℝ) : ‖h x - c x‖ < δ ∧ ‖deriv h x - deriv c x‖ < δ ∧
      ‖deriv (deriv h) x - deriv (deriv c) x‖ < δ :=
    ⟨(happ x).1.trans htδ, (happ x).2.1.trans htδ, (happ x).2.2.trans htδ⟩
  obtain ⟨hhO, _hσh, gr1⟩ := tJJ h hh2 hhp (fun x =>
    ⟨(happ x).1.trans htθ, (happ x).2.1.trans htθ, (happ x).2.2.trans htθ⟩)
  have oih (x : ℝ) : mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (h x) (deriv h x) ≠ 0 := by
    intro hz
    have hqpos := (hhO x).2
    change 0 < (F.metric t).inner (ρ (h x))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (h x) (deriv h x))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (h x) (deriv h x)) at hqpos
    simp only [hz, map_zero] at hqpos
    exact lt_irrefl 0 hqpos
  have hγh : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => ρ (h x)) :=
    hρ.comp_contMDiff hh.contMDiff (fun x => (hZ7 x).1)
  have hhv (x : ℝ) : jV (n := n) (fun y => ρ (h y)) x =
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (h x) (deriv h x) :=
    abx h (hh.of_le (by simp)) (fun y => (hZ7 y).1) x
  have oij (x : ℝ) : jV (n := n) (fun y => ρ (h y)) x ≠ 0 := by
    rw [hhv]
    exact oih x
  let v := oc F (fun y _ => ρ (h y)) t
  have hv : ContDiff ℝ ∞ v := ogy F (fun y _ => ρ (h y)) hγh oij
  have alA (x : ℝ) : 0 < v x := Real.sqrt_pos.mpr ((F.metric t).pos _ _ (oij x))
  have hvσ : v = fun x => σ (h x, deriv h x) := by
    funext x
    change Real.sqrt ((F.metric t).inner (ρ (h x))
      (jV (fun y => ρ (h y)) x) (jV (fun y => ρ (h y)) x)) = _
    rw [hhv]
  have hvp : Function.Periodic v L := by
    rw [hvσ]
    have hdp := hhp.a2J (hh.differentiable (by simp))
    intro x
    change σ (h (x + L), deriv h (x + L)) = σ (h x, deriv h x)
    rw [hhp x, hdp x]
  have dlt (x : ℝ) : |v x - 1| < η ∧ |deriv v x| < η := by
    have iJ := gr1 x
    change |(fun y => σ (h y, deriv h y)) x - (fun y => σ (c y, deriv c y)) x| < η ∧
      |deriv (fun y => σ (h y, deriv h y)) x -
        deriv (fun y => σ (c y, deriv c y)) x| < η at iJ
    rw [← hvσ, hσc] at iJ
    simpa only [deriv_const, sub_zero] using iJ
  let m := (∫ x in (0 : ℝ)..L, v x) / L
  obtain ⟨hell, dzo, phi, _hformula, _hphi, hψ, _hzero, _hshift, tJM,
      _hd, _hdd, hψd, _hψdd, _hpositive, _hdispl, _hfirst, _hsecond,
      tJN, hH5, hH6⟩ :=
    tJO hL hv hvp alA
      hη.le cP6.le (fun x => (dlt x).1.le) (fun x => (dlt x).2.le)
  have a2D : 0 < m := div_pos hell hL
  let r := fun x => h (phi.symm x)
  obtain ⟨_hr2, hrp, cF3⟩ := jqs h hh2 hhp phi.symm
    (hψ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) tJM tJL
    (fun x => ⟨(tJN x).trans_lt hηL, (hH5 x).trans_lt hη4,
      (hH6 x).trans_lt tJI⟩)
  have epP (x : ℝ) : deriv r x = (m / v (phi.symm x)) • deriv h (phi.symm x) :=
    ((hh.differentiable (by simp) (phi.symm x)).hasDerivAt.scomp x (hψd x)).deriv
  refine ⟨r, m, a2D, dzo.trans_lt tJG, hh.comp hψ, hrp,
    fun x => hZ7 (phi.symm x), ?_, ?_, cF3⟩
  · intro x
    change mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (h (phi.symm x)) (deriv r x) ≠ 0
    rw [epP x, map_smul]
    exact smul_ne_zero (div_pos a2D (alA _)).ne' (oih _)
  · intro x
    calc
      oc F (fun y _ => ρ (r y)) t x = (m / v (phi.symm x)) * v (phi.symm x) :=
        cr5 F (fun y _ => ρ (h y))
          (hγh.mdifferentiable (by simp) _) (hψd x) (div_pos a2D (alA _)).le
      _ = m := div_mul_cancel₀ _ (alA _).ne'
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.u9
open amv
variable {L : ℝ} {ι : Type*} [Fintype ι]
local notation "S" => State ((ℤ × Fin 2) × ι)
local notation "H" => lp (fun _ : ℤ => ℂ) 2
local notation "lambda" => (fun p : (ℤ × Fin 2) × ι => aTn L (Prod.fst p))
theorem ohq
    (M : H →L[ℝ] S →L[ℝ] S) (G : ℝ × S → H) (Q : ℝ × S → S)
    (hM : ∀ s c v, arK (L := L) s (M c v) =
      M (bIi (L := L) s c)
        (arK (L := L) s v))
    {O : Set (ℝ × S)} (hO : IsOpen O)
    (hcoeff : ∀ s t v, 0 ≤ t → (t, v) ∈ O →
      (t, arK (L := L) s v) ∈ O →
      G (t, arK (L := L) s v) =
          bIi (L := L) s (G (t, v)) ∧
        Q (t, arK (L := L) s v) =
          arK (L := L) s (Q (t, v)))
    {T : ℝ} (hT : 0 ≤ T) (w : S) (F : aiB ((ℤ × Fin 2) × ι) T)
    (u : S → aiB ((ℤ × Fin 2) × ι) T)
    (heq : ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      F t = M (G (t, avR lambda w hT F ⟨t, ht⟩))
          (aII lambda w t + awD hT lambda F t -
            aea lambda (avR lambda w hT F ⟨t, ht⟩)) +
        Q (t, avR lambda w hT F ⟨t, ht⟩))
    (hunique : ∀ᶠ z : S × aiB ((ℤ × Fin 2) × ι) T in 𝓝 (w, F),
      (∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
        z.2 t = M (G (t, avR lambda z.1 hT z.2 ⟨t, ht⟩))
            (aII lambda z.1 t + awD hT lambda z.2 t -
              aea lambda (avR lambda z.1 hT z.2 ⟨t, ht⟩)) +
          Q (t, avR lambda z.1 hT z.2 ⟨t, ht⟩)) ↔ u z.1 = z.2)
    (lU : ∀ t : Icc (0 : ℝ) T,
      ((t : ℝ), avR lambda w hT F t) ∈ O) :
    ∀ᶠ s : ℝ in 𝓝 0,
      u (arK (L := L) s w) =
        (arK (L := L) s).compLpL 2 (aeL T) F := by
  let V := avR lambda w hT F
  let K : ℝ → C(Icc (0 : ℝ) T, ℝ × S) := fun s =>
    ⟨fun t => ((t : ℝ), arK (L := L) s (V t)),
      continuous_subtype_val.prodMk
        ((arK (L := L) s).continuous.comp V.continuous)⟩
  have hK : Qf K := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have harg : Qf (fun z : ℝ × Icc (0 : ℝ) T => (z.1, V z.2)) :=
      continuous_fst.prodMk (V.continuous.comp continuous_snd)
    have hshift := (kZe (L := L) (ι := ι)).comp harg
    exact (continuous_subtype_val.comp continuous_snd).prodMk
      hshift
  have hdomain : ∀ᶠ s : ℝ in 𝓝 0, ∀ t : Icc (0 : ℝ) T,
      ((t : ℝ), arK (L := L) s (V t)) ∈ O := by
    have hN : K ⁻¹' {f : C(Icc (0 : ℝ) T, ℝ × S) | MapsTo f univ O} ∈ 𝓝 0 :=
      ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hO).preimage hK).mem_nhds
        (by
          intro t _
          change ((t : ℝ), arK (L := L) 0 (V t)) ∈ O
          simpa only [jpP,
            ContinuousLinearMap.id_apply] using lU t)
    filter_upwards [hN] with s hs
    exact fun t => hs (mem_univ t)
  have tH6 : Qf (fun s : ℝ => (s, w)) :=
    continuous_id.prodMk continuous_const
  have tH7 : Qf (fun s : ℝ => (s, F)) :=
    continuous_id.prodMk continuous_const
  have b4L :=
    (kZe (L := L) (ι := ι)).comp tH6
  have bzN := (tH8
    (L := L) (ι := ι) (aeL T)).comp tH7
  have hpair := b4L.prodMk bzN
  have hlim : Tendsto (fun s : ℝ =>
      (arK (L := L) s w,
        (arK (L := L) s).compLpL 2 (aeL T) F))
      (𝓝 0) (𝓝 (w, F)) := by
    have h := hpair.continuousAt.tendsto (x := 0)
    simp only [Function.comp_def] at h
    rw [tH9,
      jpP, ContinuousLinearMap.id_apply] at h
    exact h
  filter_upwards [hdomain, hlim.eventually hunique] with s hs hu
  exact hu.mp (tHV M G Q hM hcoeff hT w F heq s
    lU hs)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
namespace PoincareMT.u9.csa
open amv cfq
theorem ogv
    {iota E : Type*} [Countable iota] [Qq E] [Qv ℝ E]
    [MeasurableSpace (State iota)] [BorelSpace (State iota)]
    {lambda : iota → NNReal} {w : State iota} {T r r0 : ℝ} {k : ℕ∞}
    (N : csa lambda w T) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (_hr : 0 ≤ r) (cPZ : 2 * r ≤ r0)
    (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (G : ℝ × State iota → E) (Q : ℝ × State iota → State iota)
    (hG : Qg ℝ k G) (hQ : Qg ℝ k Q)
    (hsource : ∀ᵐ t ∂aeL T, ∀ x,
      ‖aea lambda x‖ ≤ r0 →
      N.toFun t x =
        M (G (t, aKK lambda t.toNNReal w + aea lambda x))
          (aII lambda w t + x) +
        Q (t, aKK lambda t.toNNReal w + aea lambda x) -
        M (G (t, aKK lambda t.toNNReal w + aea lambda x))
          (aea lambda
            (aKK lambda t.toNNReal w + aea lambda x))) :
    ∃ R : State iota × aiB iota T → aiB iota T,
      Qg ℝ k R ∧
      (∀ w' F, ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
        R (w', F) t =
          M (G (t, avR lambda w' hT F ⟨t, ht⟩))
            (aII lambda w' t + awD hT lambda F t -
              aea lambda (avR lambda w' hT F ⟨t, ht⟩)) +
            Q (t, avR lambda w' hT F ⟨t, ht⟩)) ∧
      ∀ F, ‖F‖ ≤ r → R (w, F) = N.a8U hT F := by
  obtain ⟨R, hR, hrep⟩ := ogn lambda hT M G Q hG hQ
  refine ⟨R, hR, hrep, ?_⟩
  intro F hF
  apply Lp.ext
  filter_upwards [hrep w F, N.d5z hT F, hsource,
    grP hT lambda F, eLA hT hT1 lambda F,
    ae_restrict_mem measurableSet_Ioc] with t hRt hNt hXM htrace hbound hmem
  have ht : t ∈ Icc (0 : ℝ) T := ⟨hmem.1.le, hmem.2⟩
  have hball : ‖aea lambda (awD hT lambda F t)‖ ≤ r0 :=
    hbound.trans ((mul_le_mul_of_nonneg_left hF (by norm_num)).trans cPZ)
  have hV : aKK lambda t.toNNReal w +
      aea lambda (awD hT lambda F t) =
        avR lambda w hT F ⟨t, ht⟩ := by
    change aKK lambda t.toNNReal w +
      aea lambda (awD hT lambda F t) =
        aKK lambda t.toNNReal w + bSt hT lambda F ⟨t, ht⟩
    rw [htrace ht]
  have hN := hXM (awD hT lambda F t) hball
  rw [hV] at hN
  rw [hRt ht, hNt, hN, map_sub]
  abel
end PoincareMT.u9.csa
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.u9
open amv cfq c88
theorem tIa
    {iota E : Type*} [Countable iota] [Qq E] [Qv ℝ E]
    (lambda : iota → NNReal) {T : ℝ} (hT : 0 ≤ T)
    (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (G1 G2 : ℝ × State iota → E) (Q1 Q2 : ℝ × State iota → State iota)
    (R1 R2 : State iota × aiB iota T → aiB iota T)
    (hR1 : ∀ w F, ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      R1 (w, F) t =
        M (G1 (t, avR lambda w hT F ⟨t, ht⟩))
          (aII lambda w t + awD hT lambda F t -
            aea lambda (avR lambda w hT F ⟨t, ht⟩)) +
          Q1 (t, avR lambda w hT F ⟨t, ht⟩))
    (hR2 : ∀ w F, ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      R2 (w, F) t =
        M (G2 (t, avR lambda w hT F ⟨t, ht⟩))
          (aII lambda w t + awD hT lambda F t -
            aea lambda (avR lambda w hT F ⟨t, ht⟩)) +
          Q2 (t, avR lambda w hT F ⟨t, ht⟩))
    (w : State iota) (F0 : aiB iota T) {O : Set (ℝ × State iota)}
    (hO : IsOpen O)
    (htrace : ∀ t : Icc (0 : ℝ) T, ((t : ℝ), avR lambda w hT F0 t) ∈ O)
    (heq : ∀ t u, 0 ≤ t → (t, u) ∈ O → G1 (t, u) = G2 (t, u) ∧ Q1 (t, u) = Q2 (t, u)) :
    R1 =ᶠ[𝓝 (w, F0)] R2 := by
  obtain ⟨V0, _, hV0⟩ := jpN lambda hT
  let S := State iota
  let X := S × aiB iota T
  let V : X →L[ℝ] bLr iota T :=
    V0.comp (ContinuousLinearMap.fst ℝ S (aiB iota T)) +
      (c89 hT lambda).comp (ContinuousLinearMap.snd ℝ S (aiB iota T))
  have hV (z : X) (t : Icc (0 : ℝ) T) :
      V z t = avR lambda z.1 hT z.2 t := by
    change V0 z.1 t + bSt hT lambda z.2 t = _
    rw [hV0]
    rfl
  let Z : X × Icc (0 : ℝ) T → ℝ × S := fun p => ((p.2 : ℝ), V p.1 p.2)
  have hZ : Qf Z :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_eval.comp ((V.continuous.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨eps, oQ, iJ⟩ := jp7 (x0 := (w, F0)) hZ hO
    (fun t => by simpa only [Z, hV] using htrace t)
  filter_upwards [Metric.ball_mem_nhds (w, F0) oQ] with z hz
  apply Lp.ext
  filter_upwards [hR1 z.1 z.2, hR2 z.1 z.2,
    ae_restrict_mem measurableSet_Ioc] with t h1 h2 ht
  have hmem : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have lU : (t, avR lambda z.1 hT z.2 ⟨t, hmem⟩) ∈ O := by
    simpa only [Z, hV] using iJ z hz ⟨t, hmem⟩
  obtain ⟨hG, hQ⟩ := heq t _ hmem.1 lU
  rw [h1 hmem, h2 hmem, hG, hQ]
theorem ogw
    {iota E : Type*} [Countable iota] [Qq E] [Qv ℝ E]
    (lambda : iota → NNReal) {T : ℝ} (hT : 0 ≤ T)
    (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (G : ℝ × State iota → E) (Q : ℝ × State iota → State iota)
    (R : State iota × aiB iota T → aiB iota T)
    (hR : ∀ w F, ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      R (w, F) t =
        M (G (t, avR lambda w hT F ⟨t, ht⟩))
          (aII lambda w t + awD hT lambda F t -
            aea lambda (avR lambda w hT F ⟨t, ht⟩)) +
          Q (t, avR lambda w hT F ⟨t, ht⟩))
    (w : State iota) (F0 : aiB iota T) {O : Set (ℝ × State iota)}
    (hO : IsOpen O)
    (htrace : ∀ t : Icc (0 : ℝ) T, ((t : ℝ), avR lambda w hT F0 t) ∈ O)
    (hext : ∀ k : ℕ, ∃ (Gk : ℝ × State iota → E) (Qk : ℝ × State iota → State iota),
      Qg ℝ k Gk ∧ Qg ℝ k Qk ∧
      ∀ t u, 0 ≤ t → (t, u) ∈ O → G (t, u) = Gk (t, u) ∧ Q (t, u) = Qk (t, u)) :
    ContDiffAt ℝ ∞ R (w, F0) := by
  apply contDiffAt_infty.mpr
  intro k
  obtain ⟨Gk, Qk, hGk, hQk, heq⟩ := hext k
  obtain ⟨Rk, hRk, hrep⟩ := ogn lambda hT M Gk Qk hGk hQk
  exact hRk.contDiffAt.congr_of_eventuallyEq
    (tIa lambda hT M G Gk Q Qk R Rk
      hR hrep w F0 hO htrace heq)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b T : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem h1X (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) {K0 K1 K2 : ℝ}
    (af6 : awg P.flow K0 K1 K2)
    (c : ℝ → ℝ → P.charts.Point)
    (hc : akG P.flow c (Icc a T)) (hT : a < T) :
    kWj P c T K2 := by
  let := P.charts.chartedSpace
  have hTb : T ≤ b := (hc.aIH ⟨hT.le, le_rfl⟩).2
  refine ⟨fun _ ht x => ojw P c hc ht x, ?_, ?_⟩
  · intro t ht x
    obtain ⟨tau, biQ, bdG⟩ := exists_between ht.1
    obtain ⟨s, hts, hsT⟩ := exists_between ht.2
    have a0z := bdG.trans hts
    have hsub : Icc tau s ⊆ Icc a b := Icc_subset_Icc biQ.le (hsT.le.trans hTb)
    let Q := kWl P tau s hsub a0z
    obtain ⟨phi, d, jw, _, hpos, _, hd, _, hcd⟩ :=
      hlocal.eK2 T hT hTb (Icc a T) (Or.inl rfl) c hc tau s
        biQ a0z hsT.le (Icc_subset_Icc biQ.le hsT.le)
    have hdM : aeE Q.flow d := bLl hd tau s Subset.rfl a0z
    exact ojB Q hdM (jw.differentiable (by norm_num))
      hpos hcd ⟨bdG, hts⟩
  · intro t ht x hu
    obtain ⟨tau, biQ, bdG⟩ := exists_between ht.1
    obtain ⟨s, hts, hsT⟩ := exists_between ht.2
    have a0z := bdG.trans hts
    have hsub : Icc tau s ⊆ Icc a b := Icc_subset_Icc biQ.le (hsT.le.trans hTb)
    let Q := kWl P tau s hsub a0z
    obtain ⟨phi, d, jw, _, hpos, _, hd, _, hcd⟩ :=
      hlocal.eK2 T hT hTb (Icc a T) (Or.inl rfl) c hc tau s
        biQ a0z hsT.le (Icc_subset_Icc biQ.le hsT.le)
    have hdM : aeE Q.flow d := bLl hd tau s Subset.rfl a0z
    exact tM8 Q hdM (jw.differentiable (by norm_num))
      hpos hcd (dlF af6 tau s hsub a0z) ⟨bdG, hts⟩ hu
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.M30
open PoincareMT.nF.iG PoincareMT.Proofs.nF.bFS
open PoincareMT.Proofs.nF.aUz PoincareMT.Proofs.nF.bvM
private theorem yTb
    {R S : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hR : ∀ k, a ≤ R k)
    (hS : ∀ᶠ k in atTop, a / 2 ≤ S k)
    (yJ : ∀ delta : ℝ, 0 < delta → ∀ᶠ k in atTop, |R k - S k| < delta) :
    Tendsto (fun k => (R k)⁻¹ - (S k)⁻¹) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro delta hdelta
  have aed : 0 < delta * (a ^ 2 / 2) := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hS.and (yJ _ aed))
  refine ⟨K, ?_⟩
  intro k hk
  have aja : 0 < R k := ha.trans_le (hR k)
  have aAO : 0 < S k := (half_pos ha).trans_le (hK k hk).1
  have hden : a ^ 2 / 2 ≤ R k * S k := by
    have hh := mul_le_mul (hR k) (hK k hk).1 (half_pos ha).le aja.le
    nlinarith only [hh]
  have hinv : (R k)⁻¹ - (S k)⁻¹ = (S k - R k) / (R k * S k) := by
    field_simp [aja.ne', aAO.ne']
  rw [Real.dist_eq, sub_zero, hinv, abs_div, abs_mul,
    abs_of_pos aja, abs_of_pos aAO, abs_sub_comm]
  apply (div_lt_iff₀ (mul_pos aja aAO)).mpr
  exact (hK k hk).2.trans_le (mul_le_mul_of_nonneg_left hden hdelta.le)
theorem mga
    {M : Type v} [Qb M] [T3Space M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {X : ℕ → Type u} [∀ k, Qb (X k)] [∀ k, T2Space (X k)]
    [∀ k, Qc (Qa ℝ (Fin 3)) (X k)]
    [∀ k, Qe (𝓡 3) ∞ (X k)] {ι : Type w} [Finite ι]
    (g : RiemannianMetric 3 M) (D : aO g)
    (h : ∀ k, RiemannianMetric 3 (X k)) (aMJ : ∀ k, aO (h k))
    {epsilon eta : ℝ} (hepsilon : 0 < epsilon) (byr : epsilon < eta)
    (jh : eta < 1 / 2) (horder : ⌊eta⁻¹⌋₊ + 1 ≤ ⌊epsilon⁻¹⌋₊)
    (U : Set M) (_hU : IsOpen U)
    (e : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) M (X k) ∞)
    (hsource : ∀ k, (e k).source = U)
    (N : ∀ k, d9 (h k)) (oQ : ∀ k, (N k).epsilon = epsilon)
    (K : Set M) (_hK : Qn K) (hKU : K ⊆ U)
    (w7 : ∀ k, (N k).carrier ⊆ (e k) '' K)
    (a b : ℝ) (ha : 0 < a)
    (hscalar : ∀ k, a ≤ (aMJ k).aF (N k).center ∧
      (aMJ k).aF (N k).center ≤ b)
    (yTc : TendstoUniformlyOn
      (fun k y => (aMJ k).aF (e k y)) D.aF atTop K)
    (q : ι → M) (L : ι → Set (Qa ℝ (Fin 3)))
    (hL : ∀ i, Qn (L i))
    (htarget : ∀ i, L i ⊆ (extChartAt (𝓡 3) (q i)).target)
    (_hLsource : ∀ i, (extChartAt (𝓡 3) (q i)).symm '' L i ⊆ U)
    (hcover : K ⊆ ⋃ i, (extChartAt (𝓡 3) (q i)).symm '' L i)
    (qO : ∀ i r, r ≤ ⌊eta⁻¹⌋₊ + 1 → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ r
        ((h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm)))
      (iteratedFDeriv ℝ r (g.c7 (extChartAt (𝓡 3) (q i)).symm))
      atTop (L i)) :
    ∀ᶠ k in atTop, ∃ V : d9 g,
      V.epsilon = eta ∧ V.center = (e k).symm (N k).center ∧
        V.connection = D ∧ V.cO = (e k).symm ∘ (N k).cO := by
  classical
  let m := ⌊eta⁻¹⌋₊
  let y := fun k => (e k).symm (N k).center
  let R := fun k => (aMJ k).aF (N k).center
  let S := fun k => D.aF (y k)
  have hcap (k : ℕ) : (N k).carrier ⊆ (e k).target := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := w7 k hx
    exact (e k).map_source (by rw [hsource]; exact hKU hz)
  have hy (k : ℕ) : y k ∈ K := by
    obtain ⟨z, hz, heq⟩ := w7 k
      ((N k).abQ (N k).aay)
    have hzy : (e k).symm (N k).center = z :=
      (congrArg (e k).symm heq).symm.trans
        ((e k).left_inv (by rw [hsource]; exact hKU hz))
    change (e k).symm (N k).center ∈ K
    exact hzy.symm ▸ hz
  have yI (k : ℕ) : e k (y k) = (N k).center :=
    (e k).right_inv (hcap k ((N k).abQ (N k).aay))
  have yJ : ∀ delta : ℝ, 0 < delta → ∀ᶠ k in atTop, |R k - S k| < delta := by
    intro delta hdelta
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp yTc delta hdelta] with k hk
    have hh := hk (y k) (hy k)
    simpa only [yI, Real.dist_eq, abs_sub_comm, R, S] using hh
  have aja (k : ℕ) : 0 < R k := ha.trans_le (hscalar k).1
  have hb : 0 < b := (aja 0).trans_le (hscalar 0).2
  have qah : ∀ᶠ k in atTop, a / 2 ≤ S k ∧ S k ≤ b + 1 := by
    filter_upwards [yJ (min (a / 2) 1) (lt_min (half_pos ha) zero_lt_one)] with k hk
    have hh := abs_le.mp hk.le
    have hleft := min_le_left (a / 2) 1
    have hright := min_le_right (a / 2) 1
    constructor <;> linarith [(hscalar k).1, (hscalar k).2]
  have bSY (k : ℕ) : (N k).scale ^ 2 = (R k)⁻¹ := by
    rw [(N k).aye, (N k).connection.aMm (aMJ k)]
    dsimp only [R]
    rw [← Real.rpow_mul_natCast (aja k).le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
    rfl
  have aSb (k : ℕ) : b⁻¹ ≤ (N k).scale ^ 2 ∧ (N k).scale ^ 2 ≤ a⁻¹ := by
    rw [bSY]
    exact ⟨inv_anti₀ (aja k) (hscalar k).2, inv_anti₀ ha (hscalar k).1⟩
  let c := fun k => (R k)⁻¹ - (S k)⁻¹
  have hc : Tendsto c atTop (𝓝 0) := yTb ha
    (fun k => (hscalar k).1) (qah.mono fun _ hk => hk.1) yJ
  obtain ⟨delta, hdelta, cmi⟩ :=
    jCH hepsilon byr
  obtain ⟨rho, jD, z8⟩ := jCF m hdelta
  let L0 := avt.symm.toContinuousLinearMap
  let F := (b + 1) * (max 1 ‖L0‖) ^ m
  have hF : 0 < F := mul_pos (by linarith)
    (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) m)
  have aed : 0 < rho / (2 * F) := div_pos jD (mul_pos (by norm_num) hF)
  obtain ⟨lp6, fhy⟩ := j1i.yS6
    g h e N hepsilon byr.le jh oQ hsource hKU w7 (inv_pos.mpr hb)
    aSb q L hL htarget hcover m horder qO (rho / (2 * F)) aed
  let I := {z : ℕ × e8 // z.2.2 ∈ Ioo (-eta⁻¹) eta⁻¹}
  have hs (i : I) : i.1.2.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    cIp hepsilon byr.le i.2
  have hm : m ≤ ⌊epsilon⁻¹⌋₊ := (Nat.le_succ m).trans horder
  have hcoeff := gym (fun i : I => N i.1.1)
    hepsilon (by linarith) (fun i => oQ i.1.1) m hm
    (fun i => i.1.2.1) (fun i => i.1.2.2) hs
  have fRi (i : I) : ContDiffAt ℝ ∞
      (bmL (N i.1.1) i.1.2.1 i.1.2.2) 0 := by
    apply (eti (N i.1.1) i.1.2.1 i.1.2.2).contDiffAt
    apply (bTf (N i.1.1) i.1.2.1 i.1.2.2).mem_nhds
    apply cgq
    simpa only [oQ] using hs i
  obtain ⟨lp7, fO4⟩ := hcoeff.oRP fRi hc
    (fun i => i.1.1) (rho / (2 * F)) aed
  filter_upwards [qah, eventually_ge_atTop (max lp6 lp7)] with k hk hkK
  have aAO : 0 < S k := (half_pos ha).trans_le hk.1
  let qai := (N k).dbk eta (by rw [oQ]; exact byr.le) jh
  have yTd : qai.carrier ⊆ (e k).target := fun _ hx => hcap k hx.1
  let V : cgp g eta := fhb (e k) qai yTd D aAO
  have lxI : V.scale = (S k) ^ (-1 / 2 : ℝ) := rfl
  have dM9 : V.scale ^ 2 = (S k)⁻¹ := by
    rw [lxI, ← Real.rpow_mul_natCast aAO.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  have lwm : V.scale⁻¹ ^ 2 = S k := by
    rw [inv_pow, dM9, inv_inv]
  let T : abl := fun z v w => (N k).scale⁻¹ ^ 2 *
    oP (h k) (N k).cO z v w
  have qaj : acF epsilon 0 T := by
    simpa only [oQ] using (N k).aj0.close
  have lZ : acF eta 0 V.tensor := by
    apply cmi 0 (by norm_num) V.tensor T qaj V.fhd
    intro z hz
    apply z8 eta V.tensor T V.fhd
      (qaj.1.fOw hepsilon byr.le) z hz
    intro r hr i j
    have hsN : z.2 ∈ Ioo (-(N k).epsilon⁻¹) (N k).epsilon⁻¹ := by
      rw [oQ]
      exact cIp hepsilon byr.le hz
    have hh := V.oSk
      (N k) 1 (by norm_num) z.1 hz hsN i j r
    have hlocal : V.cO ∘
        (bfN z.1 ∘ awU z.2) =
          cIo (e k) (N k) z.1 z.2 := by
      funext x
      rfl
    have hunit (f : Qa ℝ (Fin 3) → X k) :
        RiemannianMetric.c7 (M13.ado (h k) 1 (by norm_num)) f =
          (h k).c7 f := by
      funext x
      ext v w
      change 1 * (h k).c7 f x v w = _
      rw [one_mul]
    rw [hlocal, hunit, one_mul] at hh
    have d7 := fhy k ((le_max_left _ _).trans hkK) z hz r hr
    have lp8 : ‖iteratedFDeriv ℝ r (fun x =>
        ((N k).scale ^ 2 - V.scale ^ 2) • bmL (N k) z.1 z.2 x) 0‖ ≤
          rho / (2 * F) := by
      simpa only [c, sub_zero, bSY, dM9] using
        fO4 ⟨(k, z), hz⟩ ((le_max_right _ _).trans hkK) r hr
    have hsum := add_le_add d7 lp8
    have yTe : rho / (2 * F) + rho / (2 * F) = rho / F := by ring
    rw [yTe] at hsum
    have aoK : ‖L0‖ ^ r ≤ (max 1 ‖L0‖) ^ m :=
      (pow_le_pow_left₀ (norm_nonneg L0) (le_max_right _ _) r).trans
        (pow_le_pow_right₀ (le_max_left _ _) hr)
    have xg : V.scale⁻¹ ^ 2 * ‖L0‖ ^ r ≤ F := by
      rw [lwm]
      exact mul_le_mul hk.2 aoK (pow_nonneg (norm_nonneg _) _) (by linarith)
    exact hh.trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))).trans
        ((mul_le_mul_of_nonneg_right xg (div_pos jD hF).le).trans_eq
          (mul_div_cancel₀ rho hF.ne')))
  exact ⟨V.tod9 lZ, rfl, rfl, rfl, rfl⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKh
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem oW2 (T : aKh g)
    (N : d9 g) (hNU : N.carrier ⊆ T.iG.carrier)
    (hS : at2 T.iG.carrier N.lK
      T.iG.cylinder.asu)
    (ihG : Disjoint T.cap.carrier N.carrier) :
    ∃ K : Set M, Qn K ∧ K ⊆ T.carrier ∧
      ∀ γ : ℝ → M, γ 0 ∈ T.cap.carrier → γ 1 ∈ N.lK →
        Qi γ (Icc (0 : ℝ) 1) → MapsTo γ (Icc (0 : ℝ) 1) T.carrier →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
          ∃ c d : ℝ, 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
            γ c ∈ N.lK ∧ γ d ∈ N.lK ∧
            γ t ∉ N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2) := by
  obtain ⟨C, hC, hCU, daI, _, cW⟩ :=
    T.vh9 hS (ihG.mono_right N.abQ)
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let D := N.cO '' (univ ×ˢ Icc (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2))
  have hD : Qn D := N.cIn (by linarith) (by linarith)
  have hDN : D ⊆ N.carrier := N.ctQ (by linarith) (by linarith)
  have agG : N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2) ⊆ D := by
    intro x hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N.aif hx.1⟩
  let K := C ∪ D
  refine ⟨K, hC.union hD, union_subset hCU ((hDN.trans hNU).trans T.iG_subset), ?_⟩
  intro γ hγ₀ hγ₁ hγ _hγU t ht htK
  have htC : γ t ∉ C := fun hx => htK (Or.inl hx)
  have h₀C : γ 0 ∈ C := interior_subset (daI hγ₀)
  have bqV : γ t ∉ N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2) :=
    fun hx => htK (Or.inr (agG hx))
  have mD : ∃ c ∈ Icc (0 : ℝ) t, γ c ∈ N.lK := by
    have hcomp : IsOpen Cᶜ := hC.isClosed.isOpen_compl
    have hconn : IsPreconnected (γ '' Icc (0 : ℝ) t) :=
      isPreconnected_Icc.image γ (hγ.mono (Icc_subset_Icc le_rfl ht.2))
    by_contra kO
    push Not at kO
    have hsubset : γ '' Icc (0 : ℝ) t ⊆ Cᶜ := by
      apply hconn.subset_of_closure_inter_subset hcomp
        ⟨γ t, ⟨t, right_mem_Icc.mpr ht.1, rfl⟩, htC⟩
      rintro x ⟨an3, c, hc, rfl⟩
      by_contra ls4
      have hfc : γ c ∈ frontier Cᶜ := hcomp.frontier_eq.symm ▸ And.intro an3 ls4
      have hfC : γ c ∈ frontier C := by simpa only [frontier_compl] using hfc
      exact kO c hc (cW hfC)
    exact (hsubset ⟨0, left_mem_Icc.mpr ht.1, rfl⟩) h₀C
  obtain ⟨c, hc, ifF⟩ := mD
  exact ⟨c, 1, hc.1, hc.2, ht.2, le_rfl, ifF, hγ₁, bqV⟩
end PoincareMT.aKh
end
