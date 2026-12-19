/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Semicontinuity.Basic
import PoincareCore.Part415
import PoincareCore.Part416
import PoincareCore.Part417
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => ConnectedSpace
local notation:max "Qh" => BorelSpace
local notation:max "Qi" => TangentSpace
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => OpenPartialHomeomorph
local notation:max "Ql" => ContDiff
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => NormedAddCommGroup
local notation:max "Qo" => ContinuousOn
local notation:max "Qp" => PartialDiffeomorph
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => HasFDerivAt
local notation:max "Qs" => LinearIndependent
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
open abq
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem oBy (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hAi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map aHP) (b : M) :
    let q := extChartAt (𝓡 n) b
    let u := q ∘ A.map
    let B := g.c7 q.symm
    ∀ p ∈ aHP, A.map p ∈ q.source →
      eNg (aaZ B) u r p = 0 := by
  let q := extChartAt (𝓡 n) b
  let u := q ∘ A.map
  let B := g.c7 q.symm
  let Gamma := aaZ B
  let W := aHP ∩ A.map ⁻¹' q.source
  have hW : IsOpen W := hAi.continuousOn.isOpen_inter_preimage
    bWt (isOpen_extChartAt_source b)
  have hu : ContDiffOn ℝ ∞ u W := by
    intro p hp
    have hq : ContMDiffAt (𝓡 n) (𝓡 n) ∞ q (A.map p) :=
      contMDiffAt_extChartAt' (by simpa only [mem_preimage, q, extChartAt_source] using hp.2)
    exact (contMDiffAt_iff_contDiffAt.mp (hq.comp p
      (hAi.contMDiffAt (bWt.mem_nhds hp.1)))).contDiffWithinAt
  have ahj (p : aW) (hp : p ∈ W) : ContDiffAt ℝ ∞ Gamma (u p) := by
    have ht : u p ∈ q.target := q.map_source hp.2
    exact aOg
      ((g.apf b).contDiffAt
        ((isOpen_extChartAt_target b).mem_nhds ht))
      (g.aDh b ht)
  have p8 : ∀ x s, u (g8 (x + c9) s) = u (g8 x s) :=
    fun x s => congrArg q (A.periodic x s)
  apply uwH
    (uwF Gamma r p8) A.periodic hW
    (uwG r hW hu ahj).continuousOn
  intro p hp hs
  have hpi : p ∈ aHP := ((juO p).mp hp).2.2
  exact k66 A hr ai4 aD2 b
    (hW.inter a8W) inter_subset_right
    (hAi.mono (fun _ hz => hz.1.1)) (fun _ hz => hz.1.2) p ⟨⟨hpi, hs⟩, hp⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {E : Type*} [Qn E] [NormedSpace ℝ E]
  {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uu9
    (D : aO g) (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map ay3)
    {dQ : ℝ × E → M} {O : Set (ℝ × E)} (hO : IsOpen O)
    (aaV : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ dQ O)
    {h : aW → E} (hh : ContDiffOn ℝ 1 h pJ)
    (hbase : ∀ p, dQ (0, h p) = A.map p)
    {x s : ℝ} (hp : (0, h (g8 x s)) ∈ O)
    (lU : g8 x s ∈ ay3) :
    let v := fun t p => dQ (t, h p)
    deriv (fun t => aE9 g r (v t) (g8 x s)) 0 =
      r * fderiv ℝ (bCy g v 0) (g8 x s)
        (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (bCy g v 1) (g8 x s)
        (EuclideanSpace.single (1 : Fin 2) 1) := by
  let p := g8 x s
  let v := fun t q => dQ (t, h q)
  change deriv (fun t => aE9 g r (v t) p) 0 =
    r * fderiv ℝ (bCy g v 0) p (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (bCy g v 1) p (EuclideanSpace.single (1 : Fin 2) 1)
  have hsub : ay3 ⊆ interior pJ :=
    interior_maximal h6N a8W
  have cGG : pJ ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp (hsub lU)
  have jv3 : ContDiffAt ℝ 1 h p := hh.contDiffAt cGG
  have hh0 : DifferentiableAt ℝ (fun y => h (g8 y s)) x :=
    (jv3.differentiableAt one_ne_zero).comp x
      (c9W s x).differentiableAt
  have hh1 : DifferentiableAt ℝ (fun y => h (g8 x y)) s :=
    (jv3.differentiableAt one_ne_zero).comp s
      (cZT x s).differentiableAt
  have hAv : ContMDiffOn (𝓡 2) (𝓡 n) ∞ (v 0) ay3 := by
    change ContMDiffOn (𝓡 2) (𝓡 n) ∞ (fun q => dQ (0, h q)) ay3
    rw [funext hbase]
    exact hA
  have hX0 := ((uva
    a8W hAv lU).comp x
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).mdifferentiableAt (by simp)
  have hX1 := ((uvb
    a8W hAv lU).comp s
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp)
  have h0 := las D hO aaV hh0 hp
  have h1 := las D hO aaV hh1 hp
  have hdiv0 := oAP D hO aaV hh0 hp hX0
  have laB := oAP D hO aaV hh1 hp hX1
  have hdensity : HasDerivAt
      (fun t => aE9 g r (v t) p)
      (r * g.inner (v 0 p)
        (adf D (fun y => v 0 (g8 y s))
          (fun y => jV (fun t => v t (g8 y s)) 0) x)
        (jV (fun y => v 0 (g8 y s)) x) +
      r⁻¹ * g.inner (v 0 p)
        (adf D (fun y => v 0 (g8 x y))
          (fun y => jV (fun t => v t (g8 x y)) 0) s)
        (jV (fun y => v 0 (g8 x y)) s)) 0 := by
    apply ((h0.const_mul r).add (h1.const_mul r⁻¹)).congr_of_eventuallyEq
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt
      (hO.mem_nhds hp)] with t ht
    have hmd : MDifferentiableAt (𝓡 2) (𝓡 n) (v t) p :=
      ((aaV.contMDiffAt (hO.mem_nhds ht)).mdifferentiableAt (by simp)).comp p
        ((differentiableAt_const t).prodMk
          (jv3.differentiableAt one_ne_zero)).mdifferentiableAt
    dsimp only [Pi.add_apply]
    rw [k7a hmd, k7b hmd]
    simp only [aE9, xZ, EuclideanSpace.basisFun_apply]
    ring
  have hV : ContMDiffAt (𝓡 2) ((𝓡 n).prod (𝓡 n)) 1 (fun q =>
      (⟨v 0 q, jV (fun t => v t q) 0⟩ : TangentBundle (𝓡 n) M)) p :=
    ((jv1 hO aaV hp).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp p
        ((contDiffAt_const.prodMk jv3).contMDiffAt)
  have hJ (i : Fin 2) : DifferentiableAt ℝ (bCy g v i) p :=
    oAZ g (hsub lU)
      (hAv.contMDiffAt (a8W.mem_nhds lU)) hV i
  have dkQ : ∀ᶠ y in 𝓝 x, g8 y s ∈ ay3 :=
    (c9W s x).continuousAt
      (a8W.mem_nhds lU)
  have eqH : ∀ᶠ y in 𝓝 s, g8 x y ∈ ay3 :=
    (cZT x s).continuousAt
      (a8W.mem_nhds lU)
  have uvc := oAV g (v := v) 0 (hJ 0)
    (fun y => by simpa only [EuclideanSpace.basisFun_apply] using
      c9W         s y)
    (dkQ.mono fun _ hy => hsub hy)
    (dkQ.mono fun _ hy =>
      (hAv.contMDiffAt (a8W.mem_nhds hy)).mdifferentiableAt (by simp))
  have uvd := oAV g (v := v) 1 (hJ 1)
    (fun y => by simpa only [EuclideanSpace.basisFun_apply] using
      cZT         x y)
    (eqH.mono fun _ hy => hsub hy)
    (eqH.mono fun _ hy =>
      (hAv.contMDiffAt (a8W.mem_nhds hy)).mdifferentiableAt (by simp))
  have h4T : r • adf D
        (fun y => v 0 (g8 y s))
        (fun y => jV (fun z => v 0 (g8 z s)) y) x +
      r⁻¹ • adf D (fun y => v 0 (g8 x y))
        (fun y => jV (fun z => v 0 (g8 x z)) y) s = 0 := by
    have aeF := congrArg (fun f : aW → M =>
      (r • adf D (fun y => f (g8 y s))
          (fun y => jV (fun z => f (g8 z s)) y) x +
        r⁻¹ • adf D (fun y => f (g8 x y))
          (fun y => jV (fun z => f (g8 x z)) y) s :
            EuclideanSpace ℝ (Fin n))) (funext hbase)
    exact aeF.trans (ouo
      D A hr ai4 aD2 hA lU)
  have hpair := congrArg (fun w : TangentSpace (𝓡 n) (v 0 p) =>
    g.inner (v 0 p) (jV (fun t => v t p) 0) w) h4T
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at hpair
  rw [h0.deriv] at hdiv0
  rw [h1.deriv] at laB
  rw [uvc.deriv] at hdiv0
  rw [uvd.deriv] at laB
  rw [hdensity.deriv]
  simp only [EuclideanSpace.basisFun_apply] at *
  dsimp only [v, p] at *
  linear_combination r * hdiv0 + r⁻¹ * laB - hpair
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem udG
    (P : oY.ac5 F circumference) (a0x : 0 < circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (P.flow.metric t) c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (P.flow.metric t) A.map p 0 0 =
        r⁻¹ * xZ (P.flow.metric t) A.map p 1 1 ∧
        xZ (P.flow.metric t) A.map p 0 1 = 0)
    (hA : Qj (𝓡 2) (𝓡 (n + 1)) ∞ A.map ay3)
    {x s : ℝ} (hp : g8 x s ∈ ay3) :
    r * fderiv ℝ (eML P t A.map 0) (g8 x s)
        (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (eML P t A.map 1) (g8 x s)
        (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
  let : Fact (0 < circumference) := ⟨a0x⟩
  have hfp := hA.contMDiffAt (a8W.mem_nhds hp)
  rw [uem P t hfp,
    uen P t hfp]
  have hxx := oY.bsN (P.flow.connection t)
    (γ := fun y => A.map (g8 y s))
    (Y := fun y => mfderiv (𝓡 2) (𝓡 (n + 1)) A.map (g8 y s)
      (EuclideanSpace.single (0 : Fin 2) 1))
    (Z := fun y => jV (fun z => A.map (g8 z s)) y) (x := x) (by
      filter_upwards [(c9W s x).continuousAt
        (a8W.mem_nhds hp)] with y hy
      exact (k7a
        ((hA.contMDiffAt (a8W.mem_nhds hy)).mdifferentiableAt
          (by simp))).symm)
  have hyy := oY.bsN (P.flow.connection t)
    (γ := fun y => A.map (g8 x y))
    (Y := fun y => mfderiv (𝓡 2) (𝓡 (n + 1)) A.map (g8 x y)
      (EuclideanSpace.single (1 : Fin 2) 1))
    (Z := fun y => jV (fun z => A.map (g8 x z)) y) (x := s) (by
      filter_upwards [(cZT x s).continuousAt
        (a8W.mem_nhds hp)] with y hy
      exact (k7b
        ((hA.contMDiffAt (a8W.mem_nhds hy)).mdifferentiableAt
          (by simp))).symm)
  rw [hxx, hyy]
  have hzero := ouo
    (P.flow.connection t) A hr ai4 aD2 hA hp
  have hscalar := congrArg (fun v => (P.flow.metric t).inner (A.map (g8 x s)) v
    (P.charts.aWi (A.map (g8 x s)))) hzero
  simpa only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_zero, zero_apply]
    using hscalar
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
private theorem ouq (A : agw g c0 c1)
    (p : aW) : A.map (g8 c9 0 + p) = A.map p := by
  have hp : g8 (p 0) (p 1) = p := by
    ext i
    fin_cases i <;> simp [g8]
  have hshift : g8 c9 0 + p =
      g8 (p 0 + c9) (p 1) := by
    ext i
    fin_cases i <;> simp [g8, add_comm]
  rw [hshift, A.periodic, hp]
private theorem uef (A : agw g c0 c1) (r : ℝ)
    (p : aW)
    (hp : MDifferentiableAt (𝓡 2) (𝓡 n) A.map (g8 c9 0 + p)) :
    aE9 g r A.map (g8 c9 0 + p) =
      aE9 g r A.map p := by
  let T : aW := g8 c9 0
  have hshift : Qr (fun q : aW => T + q)
      (ContinuousLinearMap.id ℝ aW) p := (hasFDerivAt_id p).const_add T
  have hfun : (A.map ∘ fun q : aW => T + q) = A.map :=
    funext (ouq A)
  have hmd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun q : aW => T + q) p :=
    hshift.differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 n) p hp hmd
  have hT : mfderiv (𝓡 2) (𝓡 2) (fun q : aW => T + q) p =
      ContinuousLinearMap.id ℝ aW := by
    rw [mfderiv_eq_fderiv]
    exact hshift.fderiv
  rw [hfun, hT] at hd
  have hd' : mfderiv (𝓡 2) (𝓡 n) A.map p =
      mfderiv (𝓡 2) (𝓡 n) A.map (T + p) := by
    simpa only [ContinuousLinearMap.comp_id] using! hd
  have heq : xZ g A.map (T + p) = xZ g A.map p := by
    ext i j
    simp only [xZ, ← hd']
    exact congrArg (fun x : M => g.inner x
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ j)))
      (ouq A p)
  exact congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ =>
    (r * B 0 0 + r⁻¹ * B 1 1) / 2) heq
private theorem ueg
    (A : agw g c0 c1) (r : ℝ) (dQ : ℝ → ℝ) (p : aW)
    (hp : ContMDiffAt (𝓡 2) (𝓡 n) ∞ A.map (g8 c9 0 + p)) :
    fderiv ℝ (fun q => dQ (aE9 g r A.map q))
        (g8 c9 0 + p) =
      fderiv ℝ (fun q => dQ (aE9 g r A.map q)) p := by
  let T : aW := g8 c9 0
  have iJ : ∀ᶠ q in 𝓝 (T + p), ContMDiffAt (𝓡 2) (𝓡 n) 1 A.map q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hp.of_le (by simp))
  have adx : Tendsto (fun q : aW => T + q) (𝓝 p) (𝓝 (T + p)) :=
    (continuous_const.add continuous_id).continuousAt.tendsto
  have heq : (fun q => dQ (aE9 g r A.map (T + q))) =ᶠ[𝓝 p]
      fun q => dQ (aE9 g r A.map q) := by
    filter_upwards [adx.eventually iJ] with q hq
    exact congrArg dQ (uef A r q (hq.mdifferentiableAt one_ne_zero))
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_left (f := fun q => dQ (aE9 g r A.map q)) T] at hd
  exact hd
theorem ueh
    (A : agw g c0 c1) (r : ℝ) (dQ : ℝ → ℝ) (p : aW)
    (hp : ContMDiffAt (𝓡 2) (𝓡 n) ∞ A.map (g8 c9 0 + p)) :
    fderiv ℝ (fun q => dQ (aE9 g r A.map q))
        (g8 c9 0 + p) =
      fderiv ℝ (fun q => dQ (aE9 g r A.map q)) p :=
  ueg A r dQ p hp
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT.bs8
variable {C : Type*} [Qn C] [NormedSpace ℝ C]
open aqW
def bmy (r : ℝ) (a b : C) (s : ℝ) : C :=
  AffineMap.lineMap b a ((s + r) / (2 * r))
theorem h5T {r : ℝ} (hr : r ≠ 0)
    (v : ℝ → C) (s : ℝ) :
    let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
    asZ r m v s 0 = bmy r (v 0) (v Real.pi) s ∧
      asZ r m v s Real.pi = bmy r (v 0) (v Real.pi) (-s) := by
  have hratio (t : ℝ) : (t + r) / (2 * r) = 1 / 2 + (t / r) / 2 := by
    field_simp
    ring
  constructor <;>
    simp only [asZ, bmy, AffineMap.lineMap_apply_module, hratio] <;>
    module
theorem fJB {ρ : ℝ} {a b : C}
    (ha : a ∈ closedBall 0 ρ) (hb : b ∈ closedBall 0 ρ) :
    (1 / 2 : ℝ) • (a + b) ∈ closedBall 0 ρ := by
  have h := (convex_closedBall (0 : C) ρ) ha hb
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  simpa only [smul_add] using h
theorem jtk [CompleteSpace C] [ProperSpace C] {g : C → ℝ}
    {v d : ℝ → C} {r ρ K : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : AbsolutelyContinuousOnInterval v 0 Real.pi)
    (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ρ)))
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ θ in s..t, d θ)
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (test : aW → ℝ) (ht : ContDiff ℝ 1 test) (i : Fin 2) :
    let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
    IntegrableOn (fun z => aTu g r m v d 0 i z * test z +
      aYN g r m v 0 z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
    (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      aTu g r m v d 0 i z * test z + aYN g r m v 0 z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        g (v θ) * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i) -
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
        ∫ s in (-r)..r, g (bmy r (v 0) (v Real.pi) s) *
          test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let L := bmy r (v 0) (v Real.pi)
  let h := fun s => g (L s) * test (s • e 0)
  have h0 : m ∈ closedBall 0 ρ := fJB
    (hvb (by exact ⟨le_rfl, Real.pi_pos.le⟩)) (hvb (by exact ⟨Real.pi_pos.le, le_rfl⟩))
  have hLc : Continuous L := by
    change Continuous (fun s => bmy r (v 0) (v Real.pi) s)
    simp only [bmy, AffineMap.lineMap_apply_module]
    fun_prop
  have hLm : MapsTo L (Icc (-r) r) (ball 0 (2 * ρ)) := by
    intro s hs
    apply (closedBall_subset_ball (by linarith : ρ < 2 * ρ))
    apply (convex_closedBall (0 : C) ρ).mapsTo_lineMap
      (hvb (by exact ⟨Real.pi_pos.le, le_rfl⟩)) (hvb (by exact ⟨le_rfl, Real.pi_pos.le⟩))
    exact ⟨div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith : 0 < 2 * r)).mpr (by linarith [hs.2])⟩
  have hc : ContinuousOn h (Icc (-r) r) :=
    (hg.continuousOn.comp hLc.continuousOn hLm).mul
      (ht.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have hi : IntervalIntegrable h volume (-r) r := hc.intervalIntegrable_of_Icc (by linarith)
  have hi0 : IntervalIntegrable h volume 0 r := hi.mono_set (by
    rw [uIcc_of_le hr.le, uIcc_of_le (by linarith : -r ≤ r)]
    exact Icc_subset_Icc (by linarith) le_rfl)
  have hi1 : IntervalIntegrable h volume (-r) 0 := hi.mono_set (by
    rw [uIcc_of_le (by linarith : -r ≤ 0), uIcc_of_le (by linarith : -r ≤ r)]
    exact Icc_subset_Icc le_rfl hr.le)
  have hneg : IntervalIntegrable (fun s => h (-s)) volume 0 r := by
    have a9Y : ContinuousOn (fun s => h (-s)) (Icc (0 : ℝ) r) :=
      hc.comp continuous_neg.continuousOn (by
        intro s hs
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    exact a9Y.intervalIntegrable_of_Icc hr.le
  have hpi : Proofs.lT.lO Real.pi = -(e 0) := by
    ext j
    fin_cases j <;> simp [e, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  have hz : Proofs.lT.lO 0 = e 0 := by
    ext j
    fin_cases j <;> simp [e, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  have h5U : Proofs.lT.aoc Real.pi = -(e 1) := by
    ext j
    fin_cases j <;> simp [e, Proofs.lT.aoc, EuclideanSpace.basisFun_apply]
  have htz : Proofs.lT.aoc 0 = e 1 := by
    ext j
    fin_cases j <;> simp [e, Proofs.lT.aoc, EuclideanSpace.basisFun_apply]
  have u6 : (∫ s in (0 : ℝ)..r,
      bg3 g r m v 0 test i s Real.pi - bg3 g r m v 0 test i s 0) =
        -(e 1 i * ∫ s in (-r)..r, h s) := by
    have heq (s : ℝ) : bg3 g r m v 0 test i s Real.pi -
        bg3 g r m v 0 test i s 0 = -(e 1 i * (h (-s) + h s)) := by
      dsimp only [bg3, ad2]
      rw [(h5T hr.ne' v s).1, (h5T hr.ne' v s).2]
      simp only [hpi, hz, h5U, htz, zero_add, PiLp.neg_apply, smul_neg, ← neg_smul]
      dsimp only [h, L]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hneg hi0, intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_add_adjacent_intervals hi1 hi0]
  have alh := k4C hr hρ hK hv hg h0 hvb hd hinc hD 0 test ht i
  rw [u6] at alh
  refine ⟨alh.1, ?_⟩
  simpa [ad2, m, e, h, L, sub_eq_add_neg] using alh.2
theorem k4D {v d : ℝ → C}
    (hv : Qo v (Icc (0 : ℝ) Real.pi))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ θ in s..t, d θ) :
    (∫ θ in Icc (0 : ℝ) Real.pi,
      (‖v θ - (1 / 2 : ℝ) • (v 0 + v Real.pi)‖ ^ 2 + ‖d θ‖ ^ 2)) ≤
      (1 + 4 * Real.pi ^ 2) * ∫ θ in Icc (0 : ℝ) Real.pi, ‖d θ‖ ^ 2 := by
  let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  let E := ∫ θ in Icc (0 : ℝ) Real.pi, ‖d θ‖ ^ 2
  have avp := fun t ht => hinc 0 ⟨le_rfl, Real.pi_pos.le⟩ t ht
  have h0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Real.pi) :=
    ovV v d hd avp ht ⟨le_rfl, Real.pi_pos.le⟩
  have hπ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) Real.pi) :=
    ovV v d hd avp ht ⟨Real.pi_pos.le, le_rfl⟩
  have hp (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) : ‖v θ - m‖ ^ 2 ≤ 4 * Real.pi * E := by
    let A := v θ - v 0
    let B := v θ - v Real.pi
    have he : v θ - m = (1 / 2 : ℝ) • (A + B) := by
      dsimp only [m, A, B]
      module
    have hn := pow_le_pow_left₀ (norm_nonneg (A + B)) (norm_add_le A B) 2
    have hA := h0 θ hθ
    have hB := hπ θ hθ
    rw [he, norm_smul]
    norm_num
    change ‖A‖ ^ 2 ≤ 4 * Real.pi * E at hA
    change ‖B‖ ^ 2 ≤ 4 * Real.pi * E at hB
    nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  have hm : IntegrableOn (fun θ => ‖v θ - m‖ ^ 2) (Icc (0 : ℝ) Real.pi) :=
    ((hv.sub continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc
  have hle := integral_mono_ae hm (integrable_const (4 * Real.pi * E))
    (ae_restrict_of_forall_mem measurableSet_Icc hp)
  have hle' : (∫ θ in Icc (0 : ℝ) Real.pi, ‖v θ - m‖ ^ 2) ≤ 4 * Real.pi ^ 2 * E := by
    simp only [integral_const, Measure.restrict_apply_univ, Measure.real,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] at hle
    nlinarith only [hle]
  rw [integral_add hm hd.norm.integrable_sq]
  dsimp only [E] at hle'
  nlinarith only [hle']
theorem utP
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : C → E} {v d : ℝ → C} {r ρ K : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : ContinuousOn v (Icc (0 : ℝ) Real.pi))
    (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ρ)))
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ θ in s..t, d θ)
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K) :
    let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
    IntegrableOn (fun z => ∑ i : Fin 2, ‖aTu g r m v d 0 i z‖ ^ 2)
      (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
    (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      ∑ i : Fin 2, ‖aTu g r m v d 0 i z‖ ^ 2) ≤
      (K ^ 2 / 2) * (1 + 4 * Real.pi ^ 2) *
        ∫ θ in Icc (0 : ℝ) Real.pi, ‖d θ‖ ^ 2 := by
  have h0 := fJB
    (hvb ⟨le_rfl, Real.pi_pos.le⟩) (hvb ⟨Real.pi_pos.le, le_rfl⟩)
  obtain ⟨hI, hE⟩ := k4L hr hρ hK hv hg h0 hvb hd hD 0
  refine ⟨hI, hE.trans ?_⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (k4D hv hd hinc) (div_nonneg (sq_nonneg K) (by norm_num))
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem ozH
    {E : Type*} [Qn E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : aW ≃ₜ aW) (hT : Ql ℝ ∞ T) (hi : Ql ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S) (u V : aW → E)
    {phi : aW → ℝ} (hp : Ql ℝ 1 phi) :
    (∫ p in S, phi p • ((fderiv ℝ T p e0 0) • V (T p))) +
      (∫ p in S, fderiv ℝ phi p e0 • u (T p)) =
    (∫ p in S, (phi ∘ T.symm) p • V p) +
      (∫ p in S, fderiv ℝ (phi ∘ T.symm) p e0 • u p) := by
  let psi := phi ∘ T.symm
  have aad : ContDiff ℝ 1 psi := hp.comp (hi.of_le (by simp))
  have heq : psi ∘ T = phi := by funext p; simp [psi]
  have hd (p : aW) : fderiv ℝ T p e0 0 * fderiv ℝ psi (T p) e0 =
      fderiv ℝ phi p e0 := by
    have h := ozM (hT.differentiable (by simp))
      kJ (aad.differentiable (by simp)) p
    rw [heq] at h
    exact h.symm
  change _ = (∫ p in S, psi p • V p) + ∫ p in S, fderiv ℝ psi p e0 • u p
  congr 1
  · calc
      _ = ∫ p in S, fderiv ℝ T p e0 0 • (psi (T p) • V (T p)) := by
        apply integral_congr_ae
        filter_upwards [] with p
        simp only [psi, Function.comp_apply, Homeomorph.symm_apply_apply]
        exact smul_comm _ _ _
      _ = _ := h7Z T (hT.differentiable (by simp))
        kJ hpos hpre (fun p => psi p • V p)
  · calc
      _ = ∫ p in S, fderiv ℝ T p e0 0 • (fderiv ℝ psi (T p) e0 • u (T p)) := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [← hd, mul_smul]
      _ = _ := h7Z T (hT.differentiable (by simp))
        kJ hpos hpre (fun p => fderiv ℝ psi p e0 • u p)
theorem ozG
    (T : aW ≃ₜ aW) (hT : Differentiable ℝ T)
    (hi : Differentiable ℝ T.symm) (kJ : ∀ p, T p 1 = p 1)
    (phi : aW → ℝ) (p : aW) :
    fderiv ℝ T p e0 0 * dP3 T phi (T p) =
      fderiv ℝ T p e1 0 * phi p ∧
    fderiv ℝ T p e0 0 * dP2 T phi (T p) = phi p := by
  have hinv := k9W T hT hi kJ p
  simp only [dP3, dP2,
    h7Y hi, Homeomorph.symm_apply_apply]
  constructor
  · linear_combination -(fderiv ℝ T p e0 0 * phi p) * hinv.2 +
      (fderiv ℝ T p e1 0 * phi p) * hinv.1
  · rw [← mul_assoc, mul_comm (fderiv ℝ T p e0 0), hinv.1, one_mul]
theorem ozJ
    {E : Type*} [Qn E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : aW ≃ₜ aW) (hT : Ql ℝ ∞ T) (hi : Ql ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S) {u V0 V1 : aW → E}
    (hu : MemLp u 2 mu) (hV0 : MemLp V0 2 mu) (hV1 : MemLp V1 2 mu)
    {phi : aW → ℝ} (hp : Ql ℝ 1 phi) :
    (∫ p in S, phi p • ((fderiv ℝ T p e1 0) • V0 (T p) + V1 (T p))) +
      (∫ p in S, fderiv ℝ phi p e1 • u (T p)) =
    ((∫ p in S, dP3 T phi p • V0 p) +
      (∫ p in S, fderiv ℝ (dP3 T phi) p e0 • u p)) +
    ((∫ p in S, dP2 T phi p • V1 p) +
      (∫ p in S, fderiv ℝ (dP2 T phi) p e1 • u p)) := by
  let c96 := dP3 T phi
  let erk := dP2 T phi
  have ht := hT.differentiable (by simp)
  have hit := hi.differentiable (by simp)
  have hs := k9P T hi hp (by simp)
  have hI0 := bLJ hV0 (biZ hs.1.continuous)
  have hI1 := bLJ hV1 (biZ hs.2.continuous)
  have uuB := bLJ hu (biZ
    ((hs.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e0))))
  have uuC := bLJ hu (biZ
    ((hs.2.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e1))))
  have ae5 : (∫ p in S,
      phi p • ((fderiv ℝ T p e1 0) • V0 (T p) + V1 (T p))) =
      (∫ p in S, c96 p • V0 p) + ∫ p in S, erk p • V1 p := by
    rw [← integral_add hI0 hI1]
    rw [← h7Z T ht kJ hpos hpre
      (fun p => c96 p • V0 p + erk p • V1 p)]
    apply integral_congr_ae
    filter_upwards [] with p
    have hv := ozG T ht hit kJ phi p
    simp only [smul_add, smul_smul]
    rw [hv.1, hv.2]
    exact congrArg (fun v : E => v + phi p • V1 (T p))
      (by rw [mul_comm])
  have cZ0 : (∫ p in S, fderiv ℝ phi p e1 • u (T p)) =
      (∫ p in S, fderiv ℝ c96 p e0 • u p) +
        ∫ p in S, fderiv ℝ erk p e1 • u p := by
    rw [← integral_add uuB uuC]
    rw [← h7Z T ht kJ hpos hpre
      (fun p => fderiv ℝ c96 p e0 • u p + fderiv ℝ erk p e1 • u p)]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [← add_smul, ← mul_smul, ur7 T hi kJ hp,
      Homeomorph.symm_apply_apply, h7Y hit,
      ← mul_assoc, mul_comm (fderiv ℝ T p e0 0),
      (k9W T ht hit kJ p).1, one_mul]
  rw [ae5, cZ0]
  abel
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.M64
open Proofs.lT
local notation "S" => interior pJ
local notation "Strip" => Set.preimage (fun p : aW => p 1) (Ioo (0 : ℝ) 1)
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
theorem uqn
    {L : aW → ℝ} (hL : Qq ℝ 1 L Strip) {d : ℝ}
    (hshift : ∀ x s, L (g8 (x + c9) s) = L (g8 x s) + d)
    (hI : IntegrableOn (fun p => (fderiv ℝ L p e0) ^ 2) S) :
    d ^ 2 ≤ c9 * ∫ p in S, (fderiv ℝ L p e0) ^ 2 := by
  let D := fun p : aW => (fderiv ℝ L p e0) ^ 2
  have hO : IsOpen Strip := isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous
  have hDf : Qo (fderiv ℝ L) Strip :=
    (hL.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn
  have hP : 0 < c9 := by unfold c9; positivity
  have sO (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      d ^ 2 ≤ c9 * ∫ x in Icc (0 : ℝ) c9, D (g8 x s) := by
    have hp (x : ℝ) : g8 x s ∈ Strip := hs
    have w8 : Continuous (fun x : ℝ => g8 x s) := by
      unfold g8
      fun_prop
    have hc : Continuous (fun x => fderiv ℝ L (g8 x s) e0) :=
      (hDf.comp_continuous w8 hp).clm_apply continuous_const
    have hd (x : ℝ) : Qm (fun y => L (g8 y s))
        (fderiv ℝ L (g8 x s) e0) x :=
      (((hL _ (hp x)).contDiffAt (hO.mem_nhds (hp x))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt x
          (c9W s x)
    have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable 0 c9)
    have p8 := hshift 0 s
    simp only [zero_add] at p8
    rw [p8, add_sub_cancel_left] at avp
    have hcs := amv.fJ8 hP.le
      (hc.intervalIntegrable 0 c9) ((hc.pow 2).intervalIntegrable 0 c9)
    rw [avp] at hcs
    simpa only [intervalIntegral.integral_of_le hP.le,
      ← integral_Icc_eq_integral_Ioc, D] using hcs
  have hprod := bO0.integrable_comp_of_integrable hI
  have hae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), s ∈ Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  calc
    d ^ 2 = ∫ _s in Icc (0 : ℝ) 1, d ^ 2 := by simp
    _ ≤ ∫ s in Icc (0 : ℝ) 1,
        c9 * ∫ x in Icc (0 : ℝ) c9, D (g8 x s) := by
      apply integral_mono_ae
        (show IntegrableOn (fun _ : ℝ => d ^ 2) (Icc (0 : ℝ) 1) volume from
          integrableOn_const isCompact_Icc.measure_ne_top)
        (hprod.integral_prod_right.const_mul c9)
      exact hae.mono sO
    _ = c9 * ∫ p in S, D p := by
      rw [integral_const_mul,
        fKa D hI]
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem uqo
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    (hA : Qj (𝓡 2) (𝓡 (n + 1)) 1 A.map Strip)
    (L0 : ℝ → ℝ) (hL0 : Continuous L0)
    (hzero : ∀ x, P.circle.quotient (L0 x) = (c0 x).2)
    {d : ℝ} (hshift : ∀ x, L0 (x + c9) = L0 x + d)
    {r : ℝ} (hr : 0 < r)
    (hE : IntegrableOn (fun p => (r * xZ (P.flow.metric t) A.map p 0 0 +
      r⁻¹ * xZ (P.flow.metric t) A.map p 1 1) / 2) pJ) :
    r * d ^ 2 / (2 * c9) ≤ cav (P.flow.metric t) A r := by
  obtain ⟨L, -, hL, hquot, -, hp⟩ :=
    uqp P t A hA L0 hL0 hzero hshift
  let D := fun p : aW => (fderiv ℝ L p e0) ^ 2
  let W := fun p => (r * xZ (P.flow.metric t) A.map p 0 0 +
    r⁻¹ * xZ (P.flow.metric t) A.map p 1 1) / 2
  have hO : IsOpen Strip := isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous
  have hsub : S ⊆ Strip := fun p hp =>
    let h := (aZJ p).mp hp
    ⟨h.2.2.1, h.2.2.2⟩
  have hbound (p : aW) (hpS : p ∈ S) : (r / 2) * D p ≤ W p := by
    have hp' := hsub hpS
    have oR := k9o P t A.map L p
      (((hA p hp').contMDiffAt (hO.mem_nhds hp')).mdifferentiableAt one_ne_zero)
      (((hL p hp').contDiffAt (hO.mem_nhds hp')).differentiableAt one_ne_zero)
      (show P.circle.quotient ∘ L =ᶠ[𝓝 p] Prod.snd ∘ A.map from by
        filter_upwards [hO.mem_nhds hp'] with q hq
        exact hquot q ⟨hq.1.le, hq.2.le⟩) (0 : Fin 2)
    have ckC : D p ≤ xZ (P.flow.metric t) A.map p 0 0 := by
      simpa only [EuclideanSpace.basisFun_apply] using oR
    have hpos := mul_nonneg (inv_nonneg.mpr hr.le)
      (bZU (P.flow.metric t) A.map p 1)
    have hmul := mul_le_mul_of_nonneg_left ckC hr.le
    dsimp only [W]
    nlinarith
  have arJ (p : aW) (hpS : p ∈ S) : D p ≤ (2 / r) * W p := by
    have h := mul_le_mul_of_nonneg_left (hbound p hpS) (by positivity : 0 ≤ 2 / r)
    have heq : (2 / r) * ((r / 2) * D p) = D p := by field_simp
    rwa [heq] at h
  have hDf : Qo (fderiv ℝ L) Strip :=
    (hL.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn
  have hDc : Qo D S :=
    ((hDf.clm_apply continuousOn_const).pow 2).mono hsub
  have hWi : IntegrableOn W S := hE.mono_set interior_subset
  have hDi : IntegrableOn D S := by
    apply (hWi.const_mul (2 / r)).mono_nonneg
      (hDc.aestronglyMeasurable isOpen_interior.measurableSet)
      (ae_of_all _ (fun p => sq_nonneg (fderiv ℝ L p e0)))
    exact (ae_restrict_mem isOpen_interior.measurableSet).mono arJ
  have zW := uqn hL hp hDi
  change d ^ 2 ≤ c9 * ∫ p in S, D p at zW
  have hi := setIntegral_mono_on (hDi.const_mul (r / 2)) hWi
    isOpen_interior.measurableSet hbound
  rw [integral_const_mul] at hi
  have hWE : (∫ p in S, W p) = cav (P.flow.metric t) A r := by
    unfold cav
    rw [dAh]
  rw [hWE] at hi
  have hP : 0 < c9 := by unfold c9; positivity
  apply (div_le_iff₀ (mul_pos (by norm_num) hP)).mpr
  have hh := mul_le_mul_of_nonneg_left zW hr.le
  have hh' := mul_le_mul_of_nonneg_right hi
    (by positivity : 0 ≤ 2 * c9)
  nlinarith
theorem ugD
    (P : oY.ac5 F circumference) (t : ℝ) (gamma : ℝ → P.charts.Point)
    (kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    (p8 : Function.Periodic gamma c9) (a0y : aKM P gamma t)
    (sigma : aZI) {c1 : ℝ → P.charts.Point}
    (A : agw (P.flow.metric t) (gamma ∘ sigma.map) c1)
    (hA : Qj (𝓡 2) (𝓡 (n + 1)) 1 A.map Strip)
    {r : ℝ} (hr : 0 < r)
    (hE : IntegrableOn (fun p => (r * xZ (P.flow.metric t) A.map p 0 0 +
      r⁻¹ * xZ (P.flow.metric t) A.map p 1 1) / 2) pJ) :
    r * circumference ^ 2 / (2 * c9) ≤
      cav (P.flow.metric t) A r := by
  obtain ⟨lift⟩ := jq0 P gamma p8 kN a0y
  have hL0 : Continuous (lift.lift ∘ sigma.map) :=
    lift.regular.continuous.comp (k7K sigma)
  have hs (x : ℝ) : (lift.lift ∘ sigma.map) (x + c9) =
      (lift.lift ∘ sigma.map) x + (lift.degree : ℝ) * circumference := by
    simp only [Function.comp_apply, sigma.bz4, lift.bz4]
  have hh := uqo P t A hA
    (lift.lift ∘ sigma.map) hL0 (fun x => lift.fcu (sigma.map x)) hs hr hE
  have hdeg : (1 : ℝ) ≤ lift.degree := by exact_mod_cast lift.joR
  have a0x : 0 < circumference := P.circle.positive
  have hsq : circumference ^ 2 ≤ ((lift.degree : ℝ) * circumference) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hdeg a0x.le]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq hr.le) (by unfold c9; positivity)).trans hh
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "circleMu" => volume.restrict (Icc (0 : ℝ) c9)
theorem uqO
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {e : Q.charts.Point → E} (he : Continuous e)
    {R : E →L[ℝ] aW} (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {D : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) D)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKS : closedBall a rho ⊆ S) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      let r := rho * Real.exp (-s)
      ∀ gamma : ℝ → Q.charts.Point, Continuous gamma →
        Function.Periodic gamma c9 →
        gamma =ᵐ[circleMu]
          (fun x => A.annulus.map (aWn a rho (g8 x s))) →
        ∀ B : cfO (n := (n + 1) + 1) e (fun x => gamma (x + Real.pi)),
          ∃ C : ah9 (n := (n + 1) + 1)
              e R c0 c1 H0 H1 (c9 / circumference) D,
            C.arz = A.arz ∧ C.aBB = A.aBB ∧
            C.annulus.map = (ball a r).piecewise (B.affineMap a r) A.annulus.map ∧
            ∀ i, (C.annulus.column i : aW → E) =ᵐ[mu]
              (ball a r).piecewise (B.dmv a r i) (A.annulus.column i) := by
  have aQt := A.urn he a jD hKS
  have k9B := h7E isOpen_interior a jD hKS
    (e ∘ A.annulus.map) (fun i p => A.annulus.column i p) A.annulus.a5r
    (fun i => Lp.memLp (A.annulus.column i)) A.annulus.bIp
  filter_upwards [aQt, k9B, ae_restrict_mem measurableSet_Icc] with s hs hg hsI
  obtain ⟨L, hL, -, -, hLG, hLO⟩ := hs
  let r := rho * Real.exp (-s)
  have hr : 0 < r := mul_pos jD (Real.exp_pos _)
  have h7U : r ≤ rho := mul_le_of_le_one_right jD.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsI.1))
  have hball : ball a r ⊆ S :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall h7U).trans hKS)
  dsimp only
  intro gamma kN cQu dmE B
  have urs (x : ℝ) : P.circle.quotient (L x) = (gamma x).1.2 := by
    apply k7L P.circle
    rw [dmt, ← hR]
    exact (hLO gamma kN cQu dmE x).symm
  obtain ⟨u, V, hu, jvE, fq, bVV, hV, hw, -, -⟩ :=
    uqy P Q he R hR B
      (hL.comp (continuous_id.add continuous_const)) (fun x => urs (x + Real.pi))
  have aag := q6.cYd volume a r
  have h7V (phi : aW → ℝ) (jw : ContDiff ℝ 1 phi) (i : Fin 2) :
      (∫ p in ball a r, phi p • B.dmv a r i p) +
        (∫ p in ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) •
          e (B.affineMap a r p)) =
      (∫ p in ball a r, phi p • A.annulus.column i p) +
        (∫ p in ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) •
          e (A.annulus.map p)) := by
    have hB := B.uh6 a hr phi jw i
    rw [jvl] at hB
    simp only [sub_add_cancel] at hB
    have hA := hg phi jw i
    rw [← setIntegral_congr_set aag, ← setIntegral_congr_set aag] at hA
    refine hB.trans ((congrArg (fun z => r • z) (integral_congr_ae ?_)).trans hA.symm)
    filter_upwards [dmE] with x hx
    change gamma x = A.annulus.map (a + r • lO (x - Real.pi)) at hx
    rw [hx]
    rfl
  obtain ⟨W, hWm, hWc⟩ := A.annulus.replace measurableSet_ball hball
    (B.affineMap a r) (B.dmv a r) (B.ovT a hr)
    (B.ovU a hr) (B.uh5 a hr) h7V
  let f := u ∘ czV a r
  let Z := fun i p => r⁻¹ * V i (czV a r p)
  have hf : MemLp f 2 (volume.restrict (ball a r)) := juQ bVV a hr
  have hZ (i : Fin 2) : MemLp (Z i) 2 (volume.restrict (ball a r)) :=
    (juQ (hV i) a hr).const_mul r⁻¹
  have urt (phi : aW → ℝ) (jw : ContDiff ℝ 1 phi) (i : Fin 2) :
      (∫ p in ball a r, phi p * Z i p) +
        (∫ p in ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) * f p) =
      (∫ p in ball a r, phi p * A.azH i p) +
        (∫ p in ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) * A.phase p) := by
    have hB := uqU bVV hV hw hu a hr phi jw i
    simp only [fq] at hB
    rw [jvl] at hB
    simp only [Function.comp_apply, Pi.add_apply, id_eq, sub_add_cancel] at hB
    have hA := hLG phi jw i
    rw [← setIntegral_congr_set aag, ← setIntegral_congr_set aag] at hA
    exact hB.trans hA.symm
  have auN : (fun p => R (e (W.map p))) =ᵐ[mu]
      fun p => lO ((c9 / circumference) * (ball a r).piecewise f A.phase p) := by
    filter_upwards [A.cay] with p hp
    rw [hWm]
    by_cases hpr : p ∈ ball a r
    · rw [piecewise_eq_of_mem _ _ _ hpr, piecewise_eq_of_mem _ _ _ hpr,
        hR]
      change aSK (B.map (czV a r p)).1.2 = _
      rw [← jvE, dmt]
      rfl
    · rw [piecewise_eq_of_notMem _ _ _ hpr, piecewise_eq_of_notMem _ _ _ hpr]
      exact hp
  obtain ⟨C, hC0, hC1, hCm, hCc⟩ :=
    A.uq0 W measurableSet_ball hball hf hZ urt auN
  refine ⟨C, hC0, hC1, hCm.trans hWm, ?_⟩
  intro i
  rw [hCc]
  exact hWc i
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "E" => EuclideanSpace ℝ (Fin ((n + 1) + 1))
theorem upR
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e)
    (axK : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e axK c0 c1 H0 H1 (c9 / circumference) degree)
    (q : Q.charts.Point) {u : aW → E}
    {W : Fin 2 → aW → E} {p0 : aW} {R : ℝ}
    (hR : 0 < R) (hRS : closedBall p0 R ⊆ S)
    (hu : ContinuousOn u (closedBall p0 R))
    (huT : MapsTo u (closedBall p0 R) (extChartAt (𝓡 ((n + 1) + 1)) q).target)
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (ball p0 R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) (ball p0 R))
    (hmap : EqOn ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ u)
      A.annulus.map (closedBall p0 R)) :
    ∃ rho : ℝ, 0 < rho ∧ rho < R ∧
      ∀ phi : aW → E, ContDiff ℝ ∞ phi →
        tsupport phi ⊆ ball p0 ((rho / 4) * Real.exp (-1)) →
        ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ t : ℝ, |t| < epsilon →
          let c := extChartAt (𝓡 ((n + 1) + 1)) q
          let f := fun p => c.symm (u p + t • phi p)
          let V := fun i p => fderiv ℝ (e ∘ c.symm) (u p + t • phi p)
            (W i p + t • fderiv ℝ phi p (EuclideanSpace.single i 1))
          ∃ r : ℝ, 0 < r ∧ (rho / 4) * Real.exp (-1) ≤ r ∧ r ≤ rho / 4 ∧
            ∃ C : ah9 (n := (n + 1) + 1)
                e axK c0 c1 H0 H1 (c9 / circumference) degree,
              C.arz = A.arz ∧ C.aBB = A.aBB ∧
              C.annulus.map = (closedBall p0 r).piecewise f A.annulus.map ∧
              ∀ i, (C.annulus.column i : aW → EuclideanSpace ℝ (Fin m)) =ᵐ[mu]
                (closedBall p0 r).piecewise (V i) (A.annulus.column i) := by
  have hp0 : p0 ∈ closedBall p0 R := mem_closedBall_self hR.le
  obtain ⟨O, beta, hO, hzO, hOt, aam, hquot⟩ :=
    uqA P Q q (huT hp0)
  have hpre : u ⁻¹' O ∈ 𝓝 p0 :=
    (hu.continuousAt (closedBall_mem_nhds p0 hR)) (hO.mem_nhds hzO)
  obtain ⟨eta, jh, gno⟩ := Metric.mem_nhds_iff.mp hpre
  let rho := min (eta / 2) (R / 2)
  have jD : 0 < rho := lt_min (half_pos jh) (half_pos hR)
  have atx : rho < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have urc : rho < eta := (min_le_left _ _).trans_lt (half_lt_self jh)
  have cQ : closedBall p0 rho ⊆ closedBall p0 R := closedBall_subset_closedBall atx.le
  have urd : MapsTo u (closedBall p0 rho) O :=
    (closedBall_subset_ball urc).trans gno
  have jvz (i : Fin 2) : MemLp (W i) 2 (volume.restrict (ball p0 rho)) :=
    (hW i).mono_measure (Measure.restrict_mono (ball_subset_ball atx.le) le_rfl)
  have k9e (i : Fin 2) (j : Fin ((n + 1) + 1)) :
      aaK i (fun p => W i p j) (fun p => u p j) (ball p0 rho) :=
    (hw i j).restrict isOpen_ball (ball_subset_ball atx.le)
  refine ⟨rho, jD, atx, ?_⟩
  intro phi hp hs
  obtain ⟨epsilon, K, hepsilon, hK, hKO, hrange⟩ := oyO
    (isCompact_closedBall p0 rho) (hu.mono cQ) hp.continuous.continuousOn hO urd
  have cYo : MapsTo u (closedBall p0 rho) K := by
    simpa only [zero_smul, add_zero] using hrange 0 (by simpa using hepsilon)
  refine ⟨epsilon, hepsilon, ?_⟩
  intro t ht
  exact ure P Q e he axK bb9 A q
    jD (cQ.trans hRS) (hu.mono cQ) hp hs jvz k9e (hmap.mono cQ)
    hO hK hKO hOt (aam.of_le (by simp)) hquot t cYo (hrange t ht)
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ukW {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hdV : ∀ z ∈ ajY, Qr V (aVH D H z) z)
    {P : ℝ} (hP : P ≠ 0)
    (hinj : InjOn (a1C H V P) ajY)
    {z : Cover} (hz : z ∈ ajY) :
    ∃ (U : Set Plane) (W : Plane → ℝ), IsOpen U ∧ afM z ∈ U ∧
      U ⊆ aaP ∧ Ql ℝ ∞ W ∧
      (∀ x ∈ U, Qr W (bqy D H x) x) ∧
      InjOn (bSB H W) U := by
  obtain ⟨r, W, hr, aq5, hWs, hdW⟩ :=
    juZ D hHs ab7 (bWw hz)
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (bO2.mem_nhds hz)
    (bfx.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (afM z) hr)))
  let Q : Cover → ℝ := fun y => V y - W (afM y)
  have hQ (y : Cover) (hy : y ∈ Metric.ball z s) :
      Qr Q (0 : Cover →L[ℝ] ℝ) y := by
    have h := (hdV y (hball hy).1).sub ((hdW _ (hball hy).2).comp y
      (bfx.differentiable (by simp) y).hasFDerivAt)
    simpa only [Q, Function.comp_def, aVH, sub_self] using! h
  obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball z s).isPreconnected
    (fun y hy => (hQ y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hQ y hy).fderiv)
  let T := jve P c hP
  have heq (y : Cover) (hy : y ∈ Metric.ball z s) :
      a1C H V P y = T (bSB H W (afM y)) := by
    have hyc : V y - W (afM y) = c := hc y hy
    have hv : V y = W (afM y) + c := by linarith
    ext <;> simp [a1C, T, jve,
      bSB, hv]
  have himage : afM '' Metric.ball z s ∈ 𝓝 (afM z) := by
    rw [← oxr (ne_of_gt (lt_trans zero_lt_one hz.1))]
    exact Filter.image_mem_map (Metric.ball_mem_nhds z hs)
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.mp himage
  have bCl : U ⊆ Metric.ball (afM z) r := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hUsub hx
    exact (hball hy).2
  refine ⟨U, W, hUo, hpU, bCl.trans aq5, hWs,
    fun x hx => hdW x (bCl hx), ?_⟩
  intro x hx y hy hpair
  obtain ⟨a, ha, rfl⟩ := hUsub hx
  obtain ⟨b, hb, rfl⟩ := hUsub hy
  have hab : a = b := hinj (hball ha).1 (hball hb).1 (by rw [heq a ha, heq b hb, hpair])
  exact congrArg afM hab
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix ENNReal
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem oDO
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : Ql ℝ ∞ alpha)
    (hb : Ql ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0)
    (hind : Qs ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    {W U V : Set d6} (hW : Qf W) (hpW : alpha 0 ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ W)
    (hfV : frontier V = frontier U)
    (hnorm : ‖alpha 0‖ = 1) (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    {gamma : ℝ → d6} {L : ℝ}
    (hc : Qo gamma (Icc 0 L))
    (abP : MapsTo gamma (Icc 0 L) (closure U))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      ∀ tau : ℝ → d6, Qo tau (Icc 0 1) →
        tau 0 = gamma a → tau 1 = gamma b → MapsTo tau (Icc 0 1) (closure U) →
        ENNReal.ofReal (b - a) ≤ a7Q G tau 0 1)
    {u : ℝ} (hu : u ∈ Ioo 0 L) : gamma u ≠ alpha 0 := by
  obtain ⟨H, h0, bWF, hH, hHi, wD⟩ :=
    uC5 ha hb hA hB hai hbi hbase hind
      hW hpW hU hV hdisj hfU hfV hnorm as2 hsub
  let e := m8
  let C := (ConvexCone.positive ℝ (ℝ × ℝ)).comap e.toLinearEquiv.toLinearMap
  have hC : IsClosed (C : Set d6) :=
    isClosed_le continuous_const e.continuous
  have hzero : (0 : d6) ∈ C := by change 0 ≤ e 0; simp
  have h8I : C.Salient := by
    intro z hz hne hnz
    have hpos : (0 : ℝ × ℝ) ≤ e z := hz
    have hneg : (0 : ℝ × ℝ) ≤ e (-z) := hnz
    rw [map_neg, neg_nonneg] at hneg
    apply hne
    apply e.injective
    rw [map_zero]
    exact le_antisymm hneg hpos
  have lcw : ∀ᶠ z in 𝓝 (0 : d6), H z ∈ closure U ↔ z ∈ C := by
    filter_upwards [wD] with z hz
    exact hz
  simpa only [bWF] using
    uDE G hc abP hlip hmin
      H h0 hH hHi C hC hzero h8I lcw hu
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
private theorem uPj {i j : Bool × Bool} (hij : i ≠ j)
    {q : ℝ × ℝ}
    (hi : q ∈ (aey 0 i) '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2})
    (hj : q ∈ (aey 0 j) '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) :
    q.1 = 0 ∨ q.2 = 0 := by
  obtain ⟨p, hp, rfl⟩ := hi
  obtain ⟨w, hw, heq⟩ := hj
  have heq1 := congrArg Prod.fst heq
  have heq2 := congrArg Prod.snd heq
  rcases i with ⟨i, k⟩
  rcases j with ⟨j, l⟩
  cases i <;> cases k <;> cases j <;> cases l <;>
    simp only [awP, Bool.false_eq_true, ↓reduceIte]
      at heq1 heq2 ⊢ <;> dsimp at heq1 heq2 ⊢
  all_goals first | exact (hij rfl).elim | (left; linarith [hp.1, hw.1]) |
    (right; linarith [hp.2, hw.2])
theorem oIq
    (H : Qk (ℝ × ℝ) d6) {r : ℝ}
    (C : Bool × Bool → Set d6)
    (aus : ∀ i, C i ⊆ H '' (H.source ∩ (aey 0 i) ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (aQm : ∀ i, C i ∩ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
      H '' ((aey 0 i) ''
        ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))))
    {i j : Bool × Bool} (hij : i ≠ j) :
    C i ∩ C j =
      (H '' ((aey 0 i) ''
        ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)))) ∩
      (H '' ((aey 0 j) ''
        ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)))) := by
  ext z
  constructor
  · rintro ⟨hzi, hzj⟩
    obtain ⟨p, hp, hpz⟩ := aus i hzi
    obtain ⟨q, hq, hqz⟩ := aus j hzj
    have hpq := H.injOn hp.1 hq.1 (hpz.trans hqz.symm)
    have uPk := uPj hij hp.2 (hpq.symm ▸ hq.2)
    have gv6 : z ∈ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) :=
      ⟨p, ⟨hp.1, uPk⟩, hpz⟩
    exact ⟨(aQm i).subset ⟨hzi, gv6⟩, (aQm j).subset ⟨hzj, gv6⟩⟩
  · rintro ⟨hzi, hzj⟩
    exact ⟨((aQm i).superset hzi).1, ((aQm j).superset hzj).1⟩
private theorem uPl {r : ℝ} (hr : 0 ≤ r) (i : Bool) :
    ((aey 0 (i, false)) ''
      ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))) ∩
    ((aey 0 (i, true)) ''
      ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))) =
    (aey 0 (i, false)) '' (Icc (0 : ℝ) r ×ˢ {0}) := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, hpq⟩, ⟨w, hw, hwq⟩⟩
    rcases hp with hp | hp
    · exact ⟨p, hp, hpq⟩
    · have hp0 : p.1 = 0 := hp.1
      have erZ : p.1 ∈ Icc (0 : ℝ) r := by
        rw [hp0]
        exact ⟨le_rfl, hr⟩
      rcases hw with hw | hw
      · have hp2 : p.2 = 0 := by
          have heq := congrArg Prod.snd (hpq.trans hwq.symm)
          simp [awP] at heq
          linarith [show w.2 = 0 from hw.2]
        exact ⟨p, ⟨erZ, hp2⟩, hpq⟩
      · have hp2 : p.2 = 0 := by
          have heq := congrArg Prod.snd (hpq.trans hwq.symm)
          simp [awP] at heq
          linarith [hp.2.1, hw.2.1]
        exact ⟨p, ⟨erZ, hp2⟩, hpq⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, Or.inl hp, rfl⟩, ⟨p, Or.inl hp, ?_⟩⟩
    have hp0 : p.2 = 0 := hp.2
    simp [awP, hp0]
theorem uPm
    (H : Qk (ℝ × ℝ) d6) {r : ℝ} (hr : 0 ≤ r)
    (C : Bool × Bool → Set d6)
    (aus : ∀ i, C i ⊆ H '' (H.source ∩ (aey 0 i) ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (aQm : ∀ i, C i ∩ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
      H '' ((aey 0 i) ''
        ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))))
    (cQ : ∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) r,
      aey 0 i (s, 0) ∈ H.source ∧
      aey 0 i (0, s) ∈ H.source) (i : Bool) :
    C (i, false) ∩ C (i, true) =
      H '' ((aey 0 (i, false)) '' (Icc (0 : ℝ) r ×ˢ {0})) := by
  have hsource (j : Bool × Bool) :
      (aey 0 j) ''
        ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)) ⊆ H.source := by
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with hp | hp
    · have heq : p = (p.1, 0) := Prod.ext rfl hp.2
      rw [heq]
      exact (cQ j p.1 hp.1).1
    · have heq : p = (0, p.2) := Prod.ext hp.1 rfl
      rw [heq]
      exact (cQ j p.2 hp.2).2
  rw [oIq H C aus aQm (by simp),
    ← Set.InjOn.image_inter H.injOn (hsource _) (hsource _),
    uPl hr i]
private theorem uPn {r : ℝ} (hr : 0 ≤ r) (j : Bool) :
    ((aey 0 (false, j)) ''
      ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))) ∩
    ((aey 0 (true, j)) ''
      ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))) =
    (aey 0 (false, j)) '' ({0} ×ˢ Icc (0 : ℝ) r) := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, hpq⟩, ⟨w, hw, hwq⟩⟩
    rcases hp with hp | hp
    · have hp0 : p.2 = 0 := hp.2
      have oIr : p.2 ∈ Icc (0 : ℝ) r := by
        rw [hp0]
        exact ⟨le_rfl, hr⟩
      rcases hw with hw | hw
      · have hp1 : p.1 = 0 := by
          have heq := congrArg Prod.fst (hpq.trans hwq.symm)
          simp [awP] at heq
          linarith [hp.1.1, hw.1.1]
        exact ⟨p, ⟨hp1, oIr⟩, hpq⟩
      · have hp1 : p.1 = 0 := by
          have heq := congrArg Prod.fst (hpq.trans hwq.symm)
          simp [awP] at heq
          linarith [show w.1 = 0 from hw.1]
        exact ⟨p, ⟨hp1, oIr⟩, hpq⟩
    · exact ⟨p, hp, hpq⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, Or.inr hp, rfl⟩, ⟨p, Or.inr hp, ?_⟩⟩
    have hp0 : p.1 = 0 := hp.1
    simp [awP, hp0]
theorem uPo
    (H : Qk (ℝ × ℝ) d6) {r : ℝ} (hr : 0 ≤ r)
    (C : Bool × Bool → Set d6)
    (aus : ∀ i, C i ⊆ H '' (H.source ∩ (aey 0 i) ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (aQm : ∀ i, C i ∩ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
      H '' ((aey 0 i) ''
        ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))))
    (cQ : ∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) r,
      aey 0 i (s, 0) ∈ H.source ∧
      aey 0 i (0, s) ∈ H.source) (j : Bool) :
    C (false, j) ∩ C (true, j) =
      H '' ((aey 0 (false, j)) '' ({0} ×ˢ Icc (0 : ℝ) r)) := by
  have hsource (i : Bool × Bool) :
      (aey 0 i) ''
        ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)) ⊆ H.source := by
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with hp | hp
    · have heq : p = (p.1, 0) := Prod.ext rfl hp.2
      rw [heq]
      exact (cQ i p.1 hp.1).1
    · have heq : p = (0, p.2) := Prod.ext hp.1 rfl
      rw [heq]
      exact (cQ i p.2 hp.2).2
  rw [oIq H C aus aQm (by simp),
    ← Set.InjOn.image_inter H.injOn (hsource _) (hsource _),
    uPn hr j]
private theorem uPp {i : Bool × Bool} {q : ℝ × ℝ}
    (hi : q ∈ (aey 0 i) '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2})
    (hj : q ∈ (aey 0 (!i.1, !i.2)) ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) : q = 0 := by
  obtain ⟨p, hp, rfl⟩ := hi
  obtain ⟨w, hw, heq⟩ := hj
  have heq1 := congrArg Prod.fst heq
  have heq2 := congrArg Prod.snd heq
  rcases i with ⟨i, j⟩
  cases i <;> cases j <;> apply Prod.ext <;>
    simp only [awP, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at heq1 heq2 ⊢ <;> dsimp at heq1 heq2 ⊢ <;>
    linarith [hp.1, hp.2, hw.1, hw.2]
theorem uPq
    (H : Qk (ℝ × ℝ) d6) {r : ℝ} (hr : 0 ≤ r)
    (C : Bool × Bool → Set d6)
    (aus : ∀ i, C i ⊆ H '' (H.source ∩ (aey 0 i) ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (aQm : ∀ i, C i ∩ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
      H '' ((aey 0 i) ''
        ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)))) (i : Bool × Bool) :
    C i ∩ C (!i.1, !i.2) = {H 0} := by
  have hbase (j : Bool × Bool) : H 0 ∈ C j := by
    apply ((aQm j).superset ?_).1
    refine ⟨0, ⟨0, Or.inl ⟨⟨le_rfl, hr⟩, rfl⟩, ?_⟩, rfl⟩
    exact feY 0 j
  ext z
  constructor
  · rintro ⟨hzi, hzj⟩
    obtain ⟨p, hp, hpz⟩ := aus i hzi
    obtain ⟨q, hq, hqz⟩ := aus (!i.1, !i.2) hzj
    have hpq := H.injOn hp.1 hq.1 (hpz.trans hqz.symm)
    have hp0 := uPp hp.2 (hpq.symm ▸ hq.2)
    exact (hpz.symm.trans (congrArg H hp0) : z = H 0)
  · rintro rfl
    exact ⟨hbase i, hbase _⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem d6Y
    (F : Qk (ℝ × ℝ) d6) {r : ℝ}
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source) :
    Qf (F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}) := by
  have hclosed : IsClosed {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hsub : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
      Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r := by
    intro q hq
    exact ⟨⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩,
      ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩⟩
  exact ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub).image_of_continuousOn
    (F.continuousOn.mono hsource)
theorem oDX
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma)
    {T r : ℝ} (hr : 0 < r) (hrT : r < T) (hinj : InjOn gamma (Ico 0 T))
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (hbase : H 0 = gamma 0)
    (mJ : ∀ s : ℝ, H (s, 0) = gamma s)
    (aEv : ∀ s : ℝ, H (0, s) = gamma (T - s))
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r, F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r, F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i, ∀ t : ℝ, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (positive terminal : Bool) :
    let selected := if terminal then (positive, true) else (true, positive)
    let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
    let A := ⋃ i, ⋃ (_ : occupied i),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    ∃ (ell : d6 →L[ℝ] ℝ) (W : Set d6),
      IsOpen W ∧ gamma (if terminal then T - r else r) ∈ W ∧
      ell (deriv gamma (if terminal then T - r else r)) = (if terminal then -1 else 1) ∧
      ell (if terminal then F selected (r, 0) - F selected (0, r)
        else F selected (0, r) - F selected (r, 0)) = 0 ∧
      ∀ z ∈ W ∩ A, ell (z - gamma (if terminal then T - r else r)) ≤ 0 := by
  classical
  let selected := if terminal then (positive, true) else (true, positive)
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let C (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  have hclosed (i : Bool × Bool) : IsClosed (C i) :=
    (d6Y (F i) (hsource i)).isClosed
  have aeG : ∀ s ∈ Icc (0 : ℝ) r,
      F selected (if terminal then (0, s) else (s, 0)) =
        gamma (if terminal then T - s else s) := by
    intro s hs
    cases terminal
    · simpa [selected, awP, mJ] using fO (true, positive) s hs
    · simpa [selected, awP, aEv] using kJ (positive, true) s hs
  obtain ⟨ell, W0, hW0, ffa, hnorm, hker, hsep⟩ :=
    oG9 hg hr (F selected) (hsource selected)
      (hF selected) (hFi selected) (ahd selected) terminal terminal aeG
  let O : Set d6 := ⋂ i : Bool × Bool,
    if occupied i ∧ i ≠ selected then (C i)ᶜ else univ
  have hO : IsOpen O := by
    apply isOpen_iInter_of_finite
    intro i
    split_ifs
    · exact (hclosed i).isOpen_compl
    · exact isOpen_univ
  have hpO : gamma (if terminal then T - r else r) ∈ O := by
    apply mem_iInter.mpr
    intro i
    by_cases hi : occupied i ∧ i ≠ selected
    · rw [if_pos hi]
      intro hmem
      exact hi.2 (oIb hr hrT hinj H hbase mJ aEv
        F fO kJ aus positive terminal i hi.1 hmem)
    · rw [if_neg hi]
      exact mem_univ _
  refine ⟨ell, W0 ∩ O, hW0.inter hO, ⟨ffa, hpO⟩, hnorm, hker, ?_⟩
  rintro z ⟨⟨hzW, hzO⟩, hzA⟩
  obtain ⟨i, hzA⟩ := mem_iUnion.mp hzA
  obtain ⟨hi, hzC⟩ := mem_iUnion.mp hzA
  have heq : i = selected := by
    by_contra hne
    have hnot := mem_iInter.mp hzO i
    rw [if_pos ⟨hi, hne⟩] at hnot
    exact hnot hzC
  apply hsep z
  exact ⟨hzW, heq ▸ hzC⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem oEv
    {eta : ℝ → d6} {T : ℝ}
    (he : Ql ℝ ∞ eta) (hT : 0 < T)
    {S : Set d6} (abP : MapsTo eta (Ioo 0 T) S)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : Qr phi L.toContinuousLinearMap (eta 0)) (hzero : phi (eta 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (eta 0), z ∈ S → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    (0 : ℝ × ℝ) ≤ L (deriv eta 0) := by
  have hd : Qm (phi ∘ eta) (L (deriv eta 0)) 0 :=
    jw.comp_hasDerivAt 0 ((he.differentiable (by simp) 0).hasDerivAt)
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), eta t ∈ S →
      0 ≤ (phi (eta t)).1 ∧ 0 ≤ (phi (eta t)).2 :=
    (he.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually aij
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [hn, Ioo_mem_nhdsGT hT] with t ht htI
  have hq := ht (abP htI)
  change (0 : ℝ × ℝ) ≤ (t - 0)⁻¹ • (phi (eta t) - phi (eta 0))
  rw [hzero, sub_zero, sub_zero]
  exact ⟨mul_nonneg (inv_pos.mpr htI.1).le hq.1,
    mul_nonneg (inv_pos.mpr htI.1).le hq.2⟩
theorem oEt
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (aVI : G.og alpha (Icc 0 A))
    (aVJ : G.og beta (Icc 0 B)) (hbase : beta 0 = alpha 0)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B)) :
    deriv alpha 0 ≠ deriv beta 0 := by
  intro abx
  have ha : G.og alpha ({0} : Set ℝ) := by
    intro t ht
    rcases mem_singleton_iff.mp ht with rfl
    exact aVI 0 ⟨le_rfl, hA.le⟩
  have hb : G.og beta ({0} : Set ℝ) := by
    intro t ht
    rcases mem_singleton_iff.mp ht with rfl
    exact aVJ 0 ⟨le_rfl, hB.le⟩
  have heq := ha.dNj hb (mem_singleton 0) (alpha 0) (by simp)
    hbase.symm (by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using abx)
  have cQ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min A B) :=
    Ioo_mem_nhdsGT (lt_min hA hB)
  have hagree : ∀ᶠ t in 𝓝[>] (0 : ℝ), alpha t = beta t :=
    heq.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, cZp⟩ := (cQ.and hagree).exists
  have htA : t < A := ht.2.trans_le (min_le_left A B)
  have htB : t < B := ht.2.trans_le (min_le_right A B)
  rcases nZ t ⟨ht.1.le, htA.le⟩ t ⟨ht.1.le, htB.le⟩ cZp with h | h
  · exact ht.1.ne' h.1
  · exact htA.ne h.1
theorem uE3
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : Ql ℝ ∞ alpha)
    (hb : Ql ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (aVI : G.og alpha (Icc 0 A))
    (aVJ : G.og beta (Icc 0 B)) (hbase : beta 0 = alpha 0)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (aUs : G.inner (alpha 0) (deriv alpha 0) (deriv alpha 0) = 1)
    (aXb : G.inner (beta 0) (deriv beta 0) (deriv beta 0) = 1)
    {S : Set d6} (cZ6 : MapsTo alpha (Ioo 0 A) S)
    (cZ7 : MapsTo beta (Ioo 0 B) S)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : Qr phi L.toContinuousLinearMap (alpha 0)) (hzero : phi (alpha 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (alpha 0), z ∈ S → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    Qs ℝ (![deriv alpha 0, deriv beta 0] : Fin 2 → d6) := by
  have uE4 := oEv ha hA cZ6 L jw hzero aij
  have h9p := oEv hb hB cZ7 L
    (hbase.symm ▸ jw) (hbase.symm ▸ hzero) (hbase.symm ▸ aij)
  have a7r : deriv alpha 0 ≠ -deriv beta 0 := by
    intro heq
    have atw : L (deriv alpha 0) ≤ (0 : ℝ × ℝ) := by
      rw [heq, map_neg]
      exact neg_nonpos.mpr h9p
    have hz : deriv alpha 0 = 0 := by
      apply L.injective
      simpa only [map_zero] using le_antisymm atw uE4
    simp only [hz, map_zero] at aUs
    exact zero_ne_one aUs
  have huB : G.inner (alpha 0) (deriv beta 0 : d6)
      (deriv beta 0 : d6) = 1 := by
    rw [← hbase]
    exact aXb
  exact oDH G (alpha 0) (deriv alpha 0) (deriv beta 0)
    aUs huB (oEt G hA hB aVI aVJ hbase nZ) a7r
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem lcB
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (r : ℝ)
    (F : Bool × Bool → auq d6) (positive : Bool)
    (hsub : ∀ i, (F i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((F i).boundary 1).map t =
      H (aey 0 i (0, t * r)))
    (fO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((F i).boundary 2).map t =
      H (aey 0 i (t * r, 0)))
    (ahd : ∀ i t, ((F i).boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)))
    (aM4 : ∀ i, ∃ (C : OpenPartialHomeomorph d6 d6)
      (b : AffineBasis (Fin 3) ℝ d6),
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      convexHull ℝ (range b) ⊆ C.source ∧
      (F i).carrier = C '' convexHull ℝ (range b) ∧
      ∀ k, ((F i).boundary k).map = C ∘
        adz (b (k.succAbove 0)) (b (k.succAbove 1))) :
    let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
    let A := ⋃ i, ⋃ (_ : occupied i), (F i).carrier
    ∀ i, occupied i → frontier A ∩ (F i).carrier ⊆
      ((fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
        (fun t : ℝ => H (t * r, 0)) '' Icc 0 1) ∪
      ((F i).boundary 0).map '' Icc (0 : ℝ) 1 := by
  classical
  dsimp only
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let A := ⋃ i, ⋃ (_ : occupied i), (F i).carrier
  have az2 (i : Bool × Bool) (hi : occupied i) : (F i).carrier ⊆ A :=
    fun _ hz => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hz⟩⟩
  have aLO (i j : Bool × Bool) (hi : occupied i) (hj : occupied j)
      (hij : i ≠ j) (k : Fin 3)
      (heq : EqOn ((F i).boundary k).map ((F j).boundary k).map (Icc (0 : ℝ) 1))
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      ((F i).boundary k).map t ∈ interior A := by
    obtain ⟨C, b, _, _, hb, hfc, hfb⟩ := aM4 i
    obtain ⟨D, c, _, _, hc, hgc, hgb⟩ := aM4 j
    apply interior_mono (union_subset (az2 i hi) (az2 j hj))
    exact oDP H (F i) (F j) C D b c
      hb hc hfc hgc hfb hgb hij (hsub i) (hsub j) k k heq ht
  intro i hi z hz
  have cW : z ∈ frontier (F i).carrier :=
    ⟨subset_closure hz.2, fun h => hz.1.2 (interior_mono (az2 i hi) h)⟩
  rw [(F i).bLg] at cW
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp cW
  have hzero : H 0 ∈ (fun t : ℝ => H (0, t * r)) '' Icc 0 1 :=
    ⟨0, by simp, by dsimp only; rw [zero_mul]; rfl⟩
  fin_cases k
  · exact Or.inr ⟨t, ht, rfl⟩
  · change ((F i).boundary 1).map t ∈ _
    by_cases ht0 : t = 0
    · subst t
      rw [kJ i 0 (by simp), zero_mul]
      change H (aey 0 i 0) ∈ _
      rw [feY]
      exact Or.inl (Or.inl hzero)
    by_cases ht1 : t = 1
    · subst t
      right
      refine ⟨1, by simp, ?_⟩
      simp [kJ i 1 (by simp), ahd]
    have hti : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    rcases i with ⟨i, j⟩
    cases j
    · have mo : positive = false := by
        cases positive
        · rfl
        · simp at hi
      have abZ : occupied (!i, false) := by simp [occupied, mo]
      have hne : (i, false) ≠ (!i, false) := by cases i <;> decide
      apply False.elim (hz.1.2 (aLO (i, false) (!i, false) hi abZ hne 1 ?_ hti))
      intro s hs
      rw [kJ _ s hs, kJ _ s hs]
      simp [awP]
    · left
      left
      refine ⟨t, ht, ?_⟩
      simpa [awP] using (kJ (i, true) t ht).symm
  · change ((F i).boundary 2).map t ∈ _
    by_cases ht0 : t = 0
    · subst t
      rw [fO i 0 (by simp), zero_mul]
      change H (aey 0 i 0) ∈ _
      rw [feY]
      exact Or.inl (Or.inl hzero)
    by_cases ht1 : t = 1
    · subst t
      right
      refine ⟨0, by simp, ?_⟩
      simp [fO i 1 (by simp), ahd]
    have hti : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    rcases i with ⟨i, j⟩
    cases i
    · have mo : positive = false := by
        cases positive
        · rfl
        · simp at hi
      have abZ : occupied (false, !j) := by simp [occupied, mo]
      have hne : (false, j) ≠ (false, !j) := by cases j <;> decide
      apply False.elim (hz.1.2 (aLO (false, j) (false, !j) hi abZ hne 2 ?_ hti))
      intro s hs
      rw [fO _ s hs, fO _ s hs]
      simp [awP]
    · left
      right
      refine ⟨t, ht, ?_⟩
      simpa [awP] using (fO (true, j) t ht).symm
theorem uD1
    (H : Qk (ℝ × ℝ) d6) (r : ℝ)
    (F : Bool × Bool → auq d6) (positive : Bool)
    (hsub : ∀ i, (F i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((F i).boundary 1).map t =
      H (aey 0 i (0, t * r)))
    (fO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((F i).boundary 2).map t =
      H (aey 0 i (t * r, 0)))
    (ahd : ∀ i t, ((F i).boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)))
    (aM4 : ∀ i, ∃ (C : Qk d6 d6)
      (b : AffineBasis (Fin 3) ℝ d6),
      Qj (𝓡 2) (𝓡 2) ∞ C C.source ∧
      Qj (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      convexHull ℝ (range b) ⊆ C.source ∧
      (F i).carrier = C '' convexHull ℝ (range b) ∧
      ∀ k, ((F i).boundary k).map = C ∘
        adz (b (k.succAbove 0)) (b (k.succAbove 1)))
    {U K R : Set d6}
    (aQm : (fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
      (fun t : ℝ => H (t * r, 0)) '' Icc 0 1 ⊆ K)
    (hremove : (⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      (F i).carrier) ⊆ R)
    (hcover : ∀ p ∈ closure U ∩ K, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ R) :
    ∀ i, (if positive then i = (true, true) else i ≠ (true, true)) →
      closure (U \ R) ∩ (F i).carrier ⊆ ((F i).boundary 0).map '' Icc (0 : ℝ) 1 := by
  have lcC := lcB H r F positive
    hsub kJ fO ahd aM4
  have kO := Poincare.Topology.h9i hcover
  intro i hi z hz
  have hcap : z ∈ ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      (F i).carrier := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hz.2⟩⟩
  have cW := Poincare.Topology.jw1 hremove ⟨hz.1, hcap⟩
  exact (lcC i hi ⟨cW, hz.2⟩).resolve_left
    (fun hk => disjoint_left.mp kO hz.1 (aQm hk))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uFC
    (G : RiemannianMetric 2 d6)
    {alpha beta eta : ℝ → d6} {A B u T : ℝ}
    (ha : Ql ℝ ∞ alpha) (hb : Ql ℝ ∞ beta) (he : Ql ℝ ∞ eta)
    (hA : 0 < A) (hB : 0 < B) (huT : u < T)
    (eNJ : G.og alpha (Icc 0 A))
    (iaY : G.og beta (Icc 0 B))
    (bPc : G.og eta (Icc u T))
    (lgs : eta T = alpha A) (lgt : eta T = beta B)
    {U : Set d6} (hU : IsOpen U)
    (dai : MapsTo alpha (Icc 0 A) (frontier U))
    (dmO : MapsTo beta (Icc 0 B) (frontier U))
    (lU : MapsTo eta (Ioo u T) U) (gvx : deriv eta T ≠ 0)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : Qr phi L.toContinuousLinearMap (eta T))
    (hzero : phi (eta T) = 0)
    (c0g : L.symm (1, 0) = -deriv alpha A)
    (c0h : L.symm (0, 1) = -deriv beta B)
    (aij : ∀ᶠ z in 𝓝 (eta T), z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    0 < (L (-deriv eta T)).1 ∧ 0 < (L (-deriv eta T)).2 ∧
      Qs ℝ (![-deriv alpha A, -deriv eta T] :
        Fin 2 → d6) ∧
      Qs ℝ (![-deriv beta B, -deriv eta T] :
        Fin 2 → d6) := by
  let w := -deriv eta T
  have hw : w ≠ 0 := neg_ne_zero.mpr gvx
  have hnonneg : 0 ≤ (L w).1 ∧ 0 ≤ (L w).2 :=
    uGF he huT
      (fun t ht => subset_closure (lU ht)) L jw hzero aij
  have eN5 : ¬ ((L w).1 = 0 ∧ (L w).2 = 0) := by
    rintro ⟨h1, h2⟩
    apply hw
    apply L.injective
    ext <;> simp [h1, h2]
  have c8y : 0 < (L w).1 := by
    by_contra hn
    have hz1 : (L w).1 = 0 := le_antisymm (le_of_not_gt hn) hnonneg.1
    have hp2 : 0 < (L w).2 := lt_of_le_of_ne hnonneg.2
      (fun hz2 => eN5 ⟨hz1, hz2.symm⟩)
    have hcoeff : w = (L w).2 • (-deriv beta B) := by
      apply L.injective
      rw [← c0h, map_smul, L.apply_symm_apply]
      ext <;> simp [hz1]
    have abx : deriv eta T = (L w).2 • deriv beta B := by
      simpa only [w, smul_neg, neg_neg] using congrArg Neg.neg hcoeff
    exact oFa G hb hB huT hp2
      iaY bPc lgt hU dmO lU abx
  have dlf : 0 < (L w).2 := by
    by_contra hn
    have hz2 : (L w).2 = 0 := le_antisymm (le_of_not_gt hn) hnonneg.2
    have hcoeff : w = (L w).1 • (-deriv alpha A) := by
      apply L.injective
      rw [← c0g, map_smul, L.apply_symm_apply]
      ext <;> simp [hz2]
    have abx : deriv eta T = (L w).1 • deriv alpha A := by
      simpa only [w, smul_neg, neg_neg] using congrArg Neg.neg hcoeff
    exact oFa G ha hA huT c8y
      eNJ bPc lgs hU dai lU abx
  refine ⟨c8y, dlf, ?_, ?_⟩
  · rw [linearIndependent_fin2]
    refine ⟨hw, ?_⟩
    intro c hc
    change c • w = -deriv alpha A at hc
    have jU : c * (L w).2 = 0 := by
      have h : c • L w = (1, 0) := by
        rw [← map_smul, hc, ← c0g, L.apply_symm_apply]
      exact congrArg Prod.snd h
    have hc0 := (mul_eq_zero.mp jU).resolve_right dlf.ne'
    have h := congrArg (fun v : d6 => (L v).1) hc
    simp [hc0, ← c0g] at h
  · rw [linearIndependent_fin2]
    refine ⟨hw, ?_⟩
    intro c hc
    change c • w = -deriv beta B at hc
    have jU : c * (L w).1 = 0 := by
      have h : c • L w = (0, 1) := by
        rw [← map_smul, hc, ← c0h, L.apply_symm_apply]
      exact congrArg Prod.fst h
    have hc0 := (mul_eq_zero.mp jU).resolve_right c8y.ne'
    have h := congrArg (fun v : d6 => (L v).2) hc
    simp [hc0, ← c0h] at h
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
theorem uFT
    (G : RiemannianMetric 2 d6) (p v w : d6)
    (hangle : G.agT p v w < Real.pi / 2) : 0 < G.inner p v w := by
  have h := Real.arccos_lt_pi_div_two.mp hangle
  change 0 < G.inner p ((Real.sqrt (G.inner p v v))⁻¹ • v)
    ((Real.sqrt (G.inner p w w))⁻¹ • w) at h
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_right h (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
theorem uFU
    (N : ajz)
    {e : d6 → d6} {u beta : ℝ → d6}
    {s : ℝ} {du db : d6}
    (he : DifferentiableAt ℝ e (u s)) (hu : Qm u du s) (hb : Qm beta db s)
    (hlift : (fun a => e (u a)) =ᶠ[𝓝 s] beta)
    (afr : ∀ w : d6,
      N.metric.c7 e (u s) (u s) w = inner ℝ (u s) w) :
    Qm (fun a => ‖u a‖ ^ 2)
      (2 * N.metric.inner (e (u s)) (fderiv ℝ e (u s) (u s)) db) s := by
  have hd : fderiv ℝ e (u s) du = db :=
    ((he.hasFDerivAt.comp_hasDerivAt s hu).congr_of_eventuallyEq hlift.symm).unique hb
  have hpair : N.metric.jd (e (u s))
      (fderiv ℝ e (u s) (u s)) db = inner ℝ (u s) du := by
    rw [← hd]
    simpa only [RiemannianMetric.jd,
      RiemannianMetric.c7, ContinuousLinearMap.bilinearComp_apply,
      mfderiv_eq_fderiv] using! afr du
  change HasDerivAt (fun a => ‖u a‖ ^ 2)
    (2 * N.metric.jd (e (u s)) (fderiv ℝ e (u s) (u s)) db) s
  rw [hpair]
  exact hu.norm_sq
theorem uFV
    (N : ajz)
    {e : d6 → d6} {u beta : ℝ → d6}
    {s : ℝ} {du db : d6}
    (he : DifferentiableAt ℝ e (u s)) (hu : Qm u du s) (hb : Qm beta db s)
    (hlift : (fun a => e (u a)) =ᶠ[𝓝 s] beta)
    (afr : ∀ w : d6,
      N.metric.c7 e (u s) (u s) w = inner ℝ (u s) w)
    (hangle : N.metric.agT (e (u s))
      (fderiv ℝ e (u s) (u s)) db < Real.pi / 2) :
    ∀ᶠ a in 𝓝[<] s, ‖u a‖ < ‖u s‖ := by
  have hd := uFU N he hu hb hlift afr
  have hpos : 0 < 2 * N.metric.inner (e (u s)) (fderiv ℝ e (u s) (u s)) db :=
    mul_pos (by norm_num) (uFT N.metric
      (e (u s)) (fderiv ℝ e (u s) (u s)) db hangle)
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with a ha has
  have hsq : ‖u a‖ ^ 2 < ‖u s‖ ^ 2 := (slope_pos_iff_gt has).mp ha
  nlinarith only [hsq, norm_nonneg (u a), norm_nonneg (u s)]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uL9
    (N : ajz) (e : d6 → d6)
    (he : Ql ℝ ∞ e) {height : ℝ → ℝ} (hh : Measurable height)
    {S : Set ℝ} (hS : MeasurableSet S) {l u : ℝ} (hSsub : S ⊆ Icc l u)
    (hinj : InjOn (fun a => e !₂[a, height a]) S)
    (l7 : ∀ a ∈ S, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, height a]))
    {target₁ target₂ : ℝ → d6}
    (dQB : Ql ℝ ∞ target₁) (lf6 : Ql ℝ ∞ target₂)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    (b5E : InjOn target₁ (Icc a₁ b₁)) (fK4 : InjOn target₂ (Icc a₂ b₂))
    (a6p : ∀ t ∈ Icc a₁ b₁,
      N.metric.inner (target₁ t) (deriv target₁ t) (deriv target₁ t) = 1)
    (a8I : ∀ t ∈ Icc a₂ b₂,
      N.metric.inner (target₂ t) (deriv target₂ t) (deriv target₂ t) = 1)
    (j6 : ∀ s ∈ S, e !₂[s, height s] ∈ target₁ '' Icc a₁ b₁ ∪ target₂ '' Icc a₂ b₂)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ s ∈ S, ∀ v : d6,
      c ^ 2 * (aot N.metric 1 s ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e !₂[s, height s])
          (fderiv ℝ e !₂[s, height s] v) (fderiv ℝ e !₂[s, height s] v)) :
    c * (∫ s in S, aot N.metric 1 s) ≤ (b₁ - a₁) + (b₂ - a₂) := by
  let C := (fun s => e !₂[s, height s]) ⁻¹' (target₁ '' Icc a₁ b₁)
  have r7 : Measurable (fun s => (!₂[s, height s] : d6)) := by fun_prop
  have hC : MeasurableSet C :=
    (isCompact_Icc.image dQB.continuous).isClosed.measurableSet.preimage
      (he.continuous.measurable.comp r7)
  have fO := lcv N e he hh
    (hS.inter hC) (inter_subset_left.trans hSsub) (hinj.mono inter_subset_left)
    (fun s hs => l7 s hs.1) dQB hab₁ b5E a6p
    (fun _ hs => hs.2) hc (fun s hs => hbound s hs.1)
  have kJ := lcv N e he hh
    (hS.diff hC) (sdiff_subset.trans hSsub) (hinj.mono sdiff_subset)
    (fun s hs => l7 s hs.1) lf6 hab₂ fK4 a8I
    (fun s hs => (j6 s hs.1).resolve_left hs.2) hc (fun s hs => hbound s hs.1)
  have hs := (bWE N one_ne_zero).continuous
  have hadd := integral_inter_add_sdiff (μ := volume) hC (hs.integrableOn_Icc.mono_set hSsub)
  calc
    _ = c * ((∫ s in S ∩ C, aot N.metric 1 s) +
        ∫ s in S \ C, aot N.metric 1 s) := by rw [hadd]
    _ = _ + _ := mul_add _ _ _
    _ ≤ _ := add_le_add fO kJ
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap ENNReal LineDeriv
namespace PoincareMT.avb
theorem t5y {M : Type*} {N : ℕ}
    (e : M → Qa ℝ (Fin N)) (value : aW → M)
    (D : Fin 2 → aW → Qa ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (hu : MemLp (fun z => e (value z)) 2
      (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hd : ∀ i, MemLp (D i) 2
      (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (v b : ℝ → Qa ℝ (Fin N))
    (alh : ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        D i z j * test z + e (value z) j *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        r * (∫ θ in (0 : ℝ)..Real.pi,
          v θ j * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i) -
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
          ∫ s in (-r)..r, b s j * test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) :
    ∃ G : atO e (ball (0 : aW) r ∩ {z | 0 < z 1}),
      G.value = value ∧ G.derivative = D := by
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let U := ball (0 : aW) r ∩ {z | 0 < z 1}
  have hUS : U ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have aaj (test : 𝓢(aW, ℝ)) (hs : tsupport test ⊆ U) (i : Fin 2) (j : Fin N) :
      (∫ z in U, test z * D i z j) =
        -(∫ z in U, fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (value z) j) := by
    let basis := EuclideanSpace.basisFun (Fin 2) ℝ
    have agL (θ : ℝ) : test (r • Proofs.lT.lO θ) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hn := mem_ball_zero_iff.mp (hs hm).1
      rw [norm_smul, Proofs.lT.amC, mul_one,
        Real.norm_eq_abs, abs_of_pos hr] at hn
      exact (lt_irrefl r) hn
    have bs4 (s : ℝ) : test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hn := (hs hm).2
      change 0 < (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 at hn
      norm_num [EuclideanSpace.basisFun_apply] at hn
    have hg := alh test i j
    change (∫ z in S, D i z j * test z + e (value z) j * fderiv ℝ test z (basis i)) = _ at hg
    simp only [agL, bs4, mul_zero, zero_mul, intervalIntegral.integral_zero,
      sub_zero] at hg
    have hDI : IntegrableOn (fun z => D i z j * test z) S := by
      simpa +instances only [Pi.mul_apply, IntegrableOn, S] using!
        (hd i).eval_piLp j |>.integrable_mul ((test.memLp 2 volume).restrict S)
    have hVI : IntegrableOn (fun z => e (value z) j * fderiv ℝ test z (basis i)) S := by
      simpa +instances only [Pi.mul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        IntegrableOn, S, basis] using!
        (hu.eval_piLp j).integrable_mul
          (((∂_{basis i} test).memLp 2 volume).restrict S)
    rw [integral_add hDI hVI] at hg
    have hL (T : Set aW) (hT : tsupport test ⊆ T) :
        (∫ z in T, D i z j * test z) = ∫ z, D i z j * test z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hT hm)), mul_zero]
    have hV (T : Set aW) (hT : tsupport test ⊆ T) :
        (∫ z in T, e (value z) j * fderiv ℝ test z (basis i)) =
          ∫ z, e (value z) j * fderiv ℝ test z (basis i) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun hm => hz (hT hm)), zero_apply, mul_zero]
    rw [hL S (hs.trans hUS), hV S (hs.trans hUS)] at hg
    simp_rw [mul_comm (test _) _, mul_comm (fderiv ℝ test _ _) _]
    rw [hL U hs, hV U hs]
    linarith only [hg]
  refine ⟨{
    value := value
    derivative := D
    bmw := fun K _hK hKU => hu.mono_measure
      (Measure.restrict_mono_set volume (hKU.trans hUS))
    a0B := fun i K _hK hKU => (hd i).mono_measure
      (Measure.restrict_mono_set volume (hKU.trans hUS))
    aUg := fun test _hc hs i j => aaj test hs i j
  }, rfl, rfl⟩
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem tX3 {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : h5l g := by
  intro b u V center radius hr hmap hc hu hV hw aRK
  apply q6.g8R g b u V center radius
  refine
    { radius_pos := hr
      b9b := hmap
      a8N := hc
      bHT := by simpa using hu
      bgN := fun i => by simpa using hV i
      aUg := ?_
      gnk := ?_
      variation_zero := ?_ }
  · intro i a φ hφ hcomp hs
    exact (hw i a φ hφ hcomp hs).2.2
  · intro φ hφ hcomp hs
    change IntegrableOn (fun z => q6.a6l g b 1 u V φ z)
      (Metric.ball center radius)
    simpa only [q6.a6l, sub_self, Real.rpow_zero, mul_one, one_mul]
      using (aRK φ hφ hcomp hs).1
  · intro φ hφ hcomp hs
    simpa only [q6.a6l, sub_self, Real.rpow_zero, mul_one, one_mul]
      using (aRK φ hφ hcomp hs).2
theorem tX4 {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {N : ℕ} {g : RiemannianMetric 3 M} (D : aO g)
    (e : M → Qa ℝ (Fin N)) (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (γ : yW (M := M)) (a b c : q9) :
    k3w g D e γ a b c :=
  aLT.tWY D e he hinj hemb compact
    (fun gE => tX3 gE) γ a b c
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.aKP
variable {N : ℕ} {M : Type*} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M] [T2Space M] {a b : ℝ} {J : Set ℝ}
theorem t89 (F : bY 3 M (Icc a b))
    (hJ : IsOpen J) (hJF : J ⊆ Ioo a b) (C : bFj F J)
    (Gamma : (Fin N → ℝ) → ℝ → yW (M := M))
    (delta : ℝ) (hdelta : 0 < delta) (Bad : Set (Fin N → ℝ)) (cQm : volume Bad = 0)
    (ahj : Qj 𝓘(ℝ, (Fin N → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z => qo (Gamma z.1 z.2.2) z.2.1) (ball 0 delta ×ˢ (univ ×ˢ J)))
    (ajq : ∀ p ∈ ball 0 delta, ∀ q ∈ J, ∀ x,
      jV (n := 3) (qo (Gamma p q)) x ≠ 0)
    (hbase : ∀ q ∈ J, ∀ x, qo (Gamma 0 q) x = qo (C.loops q) x)
    (eMz : ∀ q ∈ J, ∀ x,
      jV (n := 3) (fun t => qo (C.loops t) x) q =
        adK F (fun y t => qo (C.loops t) y) q x)
    (K : Set ℝ) (hK : Qf K) (hKJ : K ⊆ J) :
    ∃ (p : ℕ → (Fin N → ℝ)) (L : ℝ), Tendsto p atTop (𝓝 0) ∧ 0 ≤ L ∧
      ∀ n, p n ∈ ball 0 delta ∧ p n ∉ Bad ∧
        (∀ q ∈ K, ∀ x,
          (F.metric q).cV (qo (Gamma (p n) q) x)
            (jV (n := 3) (fun t => qo (Gamma (p n) t) x) q -
              adK F (fun y t => qo (Gamma (p n) t) y) q x) ≤
                1 / ((n : ℝ) + 1)) ∧
        ∀ q ∈ K, ayZ (F.metric q) (Gamma (p n) q) ≤ L := by
  obtain ⟨oss, L, fJV, t9j, hL, uj⟩ := t9k F hJ hJF
    Gamma delta hdelta ahj ajq K hK hKJ
  have aao (n : ℕ) := t9l F hJ hJF C Gamma delta hdelta
    ahj ajq hbase eMz K hK hKJ (1 / ((n : ℝ) + 1)) (by positivity)
  choose eta jh d6l aVp using aao
  obtain ⟨p, hp, dlV⟩ := t8j Bad cQm oss fJV eta jh
  have hpL (n : ℕ) : p n ∈ ball 0 oss := by
    simpa only [mem_ball, dist_zero_right] using (hp n).1.trans_le (min_le_left _ _)
  have hpR (n : ℕ) : p n ∈ ball 0 (eta n) := by
    simpa only [mem_ball, dist_zero_right] using
      (hp n).1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨p, L, dlV, hL, ?_⟩
  intro n
  exact ⟨ball_subset_ball t9j (hpL n), (hp n).2,
    aVp n (p n) (hpR n), uj (p n) (hpL n)⟩
end PoincareMT.aKP
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz n M} {S : afq K}
theorem p4L
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qo l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    (x : G.limit.carrier.carrier) {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun t => l (x, t)) τ -
      (G.limit.flow.connection (-τ)).laplacian (fun y => l (y, τ)) x +
      (G.limit.flow.metric (-τ)).inner x
        ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x)
        ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x) -
      (G.limit.flow.connection (-τ)).aF x + (n : ℝ) / (2 * τ) = 0 := by
  apply bY.cbL.wmg
    G.limit.flow (G.jZQ P hl hl0 hlim) ?_ x hτ
  intro φ hφ hφc hφs
  exact G.p4K P hl hl0 hlim hφ hφc hφs
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric
open Poincare.Riemannian.ayY
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.bY.cn4
variable {M : Type} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M] [Qe M] [Qh M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {b κ : ℝ} {F : bY 3 M (Iic b)} {p : M}
  (S : cn4 F κ p)
omit [T2Space M] [SecondCountableTopology M] in
theorem p58
    (hc : mC (F.metric b))
    (hsec : (F.connection b).ahW) :
    letI := (F.metric b).toMetricSpace
    Tendsto (fun i => a7u p (S.center i)) atTop atTop := by
  let := (F.metric b).toMetricSpace
  apply Filter.tendsto_atTop.2
  intro r
  have hK := (F.metric b).fDn
    (F.connection b) hc hsec (fun _ _ => rfl) p (le_max_right r 0)
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    (continuous_const.dist continuous_id).continuousOn
  filter_upwards [S.iCL.eventually_gt_atTop B] with i hi
  by_contra! nW
  have hx : S.center i ∈ aDP p (max r 0) :=
    (ceu (le_max_right r 0)).mp (nW.le.trans (le_max_left r 0))
  exact (not_le_of_gt hi) (hB (mem_image_of_mem (fun x => dist p x) hx))
theorem yGW
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ N : d9 (F.metric b),
      N.epsilon = ε →
      N.scale = 1 / Real.sqrt ((F.connection b).aF (S.center (σ i))) →
      N.center = S.center (σ i) →
      p ∉ N.cO '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2)) := by
  have jg := S.j0m.comp hσ.tendsto_atTop
  have cQ : ∀ᶠ i in atTop,
      (2 * Real.pi + 2 * ε⁻¹) *
        (1 / Real.sqrt ((F.connection b).aF (S.center (σ i)))) < 1 := by
    exact (show Tendsto (fun i => (2 * Real.pi + 2 * ε⁻¹) *
      (1 / Real.sqrt ((F.connection b).aF (S.center (σ i)))))
        atTop (𝓝 0) by simpa only [mul_zero, Function.comp_apply] using
          jg.const_mul  (2 * Real.pi + 2 * ε⁻¹)).eventually_lt_const zero_lt_one
  filter_upwards [cQ, (S.iCL.comp hσ.tendsto_atTop).eventually_gt_atTop 1]
    with i hi hd N hNe hNs hNc hp
  obtain ⟨z, hz, bLH⟩ := hp
  have aVF : z ∈ N.acG := by
    change z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    rw [hNe]
    exact ⟨hz.1, by have := inv_pos.mpr hε; constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have yHc : p ∈ N.carrier := bLH ▸ N.acj aVF
  have hdist := N.eSf yHc
  rw [hNe, hNs, hNc] at hdist
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  let := (F.metric b).toMetricSpace
  change dist (S.center (σ i)) p ≤ _ at hreal
  rw [dist_comm] at hreal
  exact (not_lt_of_ge hreal) (hi.trans hd)
theorem yHd
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {ε : ℝ} (hε : 0 < ε)
    (Φ : ℕ → e8 → M) (q : aZ)
    (hΦ : ∀ᶠ i in atTop,
      Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Φ i)
        (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) ∧
      acF ε 0 (fun z v w =>
        (F.connection b).aF (S.center (σ i)) *
          oP (F.metric b) (Φ i) z v w) ∧
      Φ i (q, 0) = S.center (σ i)) :
    ∀ᶠ i in atTop, p ∉ Φ i '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2)) := by
  let C := Real.sqrt (1 + ε) * (ε⁻¹ / 2 + Real.sqrt 2 * (Real.pi + 1))
  have cQ : ∀ᶠ i in atTop,
      C * (1 / Real.sqrt ((F.connection b).aF (S.center (σ i)))) < 1 := by
    exact (show Tendsto (fun i => C *
      (1 / Real.sqrt ((F.connection b).aF (S.center (σ i)))))
        atTop (𝓝 0) by simpa only [mul_zero, Function.comp_apply] using
          (S.j0m.comp   hσ.tendsto_atTop).const_mul C).eventually_lt_const zero_lt_one
  filter_upwards [hΦ, cQ,
    (S.iCL.comp hσ.tendsto_atTop).eventually_gt_atTop 1] with i hi hs hd hp
  obtain ⟨z, hz, bLH⟩ := hp
  have hzi : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ := by
    have := inv_pos.mpr hε
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hzero : (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ := ⟨neg_neg_of_pos (inv_pos.mpr hε), inv_pos.mpr hε⟩
  have hdist := ((F.metric b).bqQ _ (Φ i z) (Φ i (q, 0))).trans
    (md4 (F.metric b) (Φ i) hε
      (S.ahx (σ i)) hi.1 hi.2.1 hzi hzero)
  rw [bLH, hi.2.2] at hdist
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have mJ : |(q, (0 : ℝ)).2 - z.2| ≤ ε⁻¹ / 2 := by
    simp only [zero_sub, abs_neg]
    exact abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
  have hbound : Real.sqrt ((1 + ε) /
      (F.connection b).aF (S.center (σ i))) *
        (|(q, (0 : ℝ)).2 - z.2| + Real.sqrt 2 * (Real.pi + 1)) ≤
      C * (1 / Real.sqrt ((F.connection b).aF (S.center (σ i)))) := by
    calc
      _ ≤ Real.sqrt ((1 + ε) /
          (F.connection b).aF (S.center (σ i))) *
            (ε⁻¹ / 2 + Real.sqrt 2 * (Real.pi + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add mJ le_rfl) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_div (by positivity)]; dsimp [C]; ring
  exact (not_lt_of_ge (hreal.trans hbound)) (hs.trans hd)
end PoincareMT.bY.cn4
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoH {n : ℕ} (C : d5 n) :
    Qg C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {M : Type} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M] [Qe M] [Qh M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
namespace cn4
variable {b κ : ℝ} {F : bY 3 M (Iic b)} {p : M}
  (S : cn4 F κ p)
theorem mei
    (P : auG)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ η →
      ∀ B : j0o S δ,
      ∀ (Φ : e8 → B.convergence.f9.carrier) (x : aZ),
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ →
        Φ (x, 0) = B.convergence.base →
        (∀ z w, Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) →
        (fun z v w => (B.convergence.m4.connection 0).aF B.convergence.base *
          oP (B.convergence.m4.metric 0) Φ z v w) =
            ada 0 →
        ∀ᶠ i in atTop,
          IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
            (B.convergence.embedding i ∘ Φ) (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) ∧
          (∀ z ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹, ∀ w ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹,
            B.convergence.embedding i (Φ z) = B.convergence.embedding i (Φ w) ↔
              w = z ∨ w = (-z.1, z.2)) ∧
          B.convergence.embedding i (Φ (x, 0)) = S.center (B.convergence.subsequence i) ∧
          acF ε 0 (fun z v w =>
            (F.connection b).aF (S.center (B.convergence.subsequence i)) *
              oP (F.metric b) (B.convergence.embedding i ∘ Φ) z v w) ∧
          ∃ e : aSh ≃ₜ Set.range (fun q : aZ =>
              B.convergence.embedding i (Φ (q, 0))),
            ∀ q : aZ, (e (Quotient.mk cSk q)).val =
              B.convergence.embedding i (Φ (q, 0)) := by
  obtain ⟨η, hη, yP⟩ := bGs.mei
    (fun _ => d5.btL 3 M) S.flow S.center P
    S.complete S.nonnegative
    (fun i => S.radius i * Real.sqrt ((F.connection b).aF (S.center i)))
    S.iCN S.apC S.normalized S.j0n hε
  refine ⟨η, hη, ?_⟩
  intro δ hδ aBe hδη B Φ x hΦ hx aiS aeV
  filter_upwards [yP hδ aBe hδη B.convergence (B.complete 0 hδ)
    B.md7 Φ x hΦ hx aiS aeV,
    B.convergence.yIB Φ hΦ aiS]
    with i ach htop
  refine ⟨ach.1, ach.2.1, ach.2.2.1, ?_, htop⟩
  have hcl := ach.2.2.2
  rw [S.p6i] at hcl
  exact hcl
end cn4
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yQM
    (S : aew.{u}) {kappa r₀ : ℝ} {T₀ : ℝ≥0∞}
    (dqV : ab9 S (acV T₀))
    (aUG : gLq dqV.limit kappa r₀)
    (inp : ∀ h : T₀ = ⊤,
      Nonempty (cS4 (h ▸ dqV.limit) kappa)) :
    Nonempty (ewi S kappa r₀ T₀) := by
  exact ⟨{
    convergence := dqV
    asd := aUG
    fU1 := inp }⟩
theorem yQN
    (hC : kD.{u})
    (S : aew.{u}) {kappa r₀ : ℝ} {T₀ : ℝ≥0∞}
    (aaS : 0 < kappa)
    (dqV : ab9 S (acV T₀))
    (aUG : gLq dqV.limit kappa r₀)
    (hall : ∀ h : T₀ = ⊤,
      cCy (h ▸ dqV.limit) kappa) :
    Nonempty (ewi S kappa r₀ T₀) := by
  apply yQM S dqV aUG
  intro h
  subst h
  exact ⟨yNB hC dqV.limit aaS
    (hall rfl)⟩
theorem yQL
    (P : b6R.{u})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (S : aew.{u})
    {epsilon aQJ kappa r₀ mu : ℝ} {T₀ : ℝ≥0∞}
    (H : cS5 S epsilon aQJ kappa r₀ mu T₀)
    (hbound : bDu S)
    (gLP : ed0 S kappa r₀ T₀)
    (aUG : ∀ L : ab9 S
      (acV T₀),
      gLq L.limit kappa r₀)
    (hall : ∀ (L : ab9 S
      (acV T₀)) (h : T₀ = ⊤),
      cCy (h ▸ L.limit) kappa) :
    Nonempty (ewi S kappa r₀ T₀) := by
  obtain ⟨L⟩ := yQE
    P bPi bJI bFE S H hbound gLP
  exact yQN P.m04 S H.aqS L
    (aUG L) (hall L)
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
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
theorem p9z
    {S : aew.{u}} {T0 : ℝ≥0∞} {kappa r0 : ℝ}
    (G : ab9 S (acV T0))
    (H : ed0 S kappa r0 T0)
    (hr0 : 0 < r0) :
    cCy G.limit kappa := by
  intro t ht p r hr htime kq
  obtain ⟨N, hNt⟩ := p9w G ht
  apply yRH G ht N hNt p hr kappa
  intro rho jD bQk
  obtain ⟨a, p9V, har⟩ := exists_between bQk
  obtain ⟨b, hab, hbr⟩ := exists_between har
  have ha : 0 < a := jD.trans p9V
  have hb : 0 < b := ha.trans hab
  let g := G.limit.flow.metric t
  let : MetricSpace G.limit.carrier.carrier := G.limit.carrier.aTE g
  let K := closure (g.ball p b)
  have aB9 : K ⊆ {x | g.edist p x ≤ ENNReal.ofReal b} := by
    apply closure_minimal
      (fun x (hx : g.edist p x < ENNReal.ofReal b) => hx.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hK : Qf K := IsCompact.of_isClosed_subset
    (g.aEl (G.limit.complete t ht) p b)
    isClosed_closure aB9
  have hKr : K ⊆ g.ball p r := fun x hx =>
    (aB9 hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hbr)
  have haK : g.ball p a ⊆ K := by
    intro x hx
    exact subset_closure (hx.trans_le (ENNReal.ofReal_le_ofReal hab.le))
  let I := Icc (t - rho ^ 2) t
  have hsq : rho ^ 2 < r ^ 2 := (sq_lt_sq₀ jD.le hr.le).mpr bQk
  have p9W : I ⊆ Ioc (t - r ^ 2) t := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  have hIJ : I ⊆ acV T0 := p9W.trans htime
  have hdelta : 0 < rho⁻¹ ^ 2 - r⁻¹ ^ 2 := by
    apply sub_pos.mpr
    rw [inv_pow, inv_pow]
    exact (inv_lt_inv₀ (sq_pos_of_pos hr) (sq_pos_of_pos jD)).mpr hsq
  let C := a / rho
  have hC : 1 < C := (one_lt_div jD).mpr p9V
  have p9X : C * rho = a := div_mul_cancel₀ a jD.ne'
  have yJ := (tendsto_add_atTop_nat N).eventually
    (yRy G (I := I) isCompact_Icc hIJ hK hdelta)
  have hpoint := (tendsto_add_atTop_nat N).eventually
    (yRv G H ht p)
  have abo := (S.bts.comp
    (G.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat N))).eventually_ge_atTop
      ((rho / r0) ^ 2)
  filter_upwards [iDz G ht N hNt hK hC,
    yJ, hpoint, abo] with k acM zL hnon jg
  let e := bX8 G (k + N) t (hNt k)
  let h := b69 S (G.subsequence (k + N)) t
  have he : e.MDifferentiable (𝓡 3) (𝓡 3) := by
    constructor
    · intro x hx
      exact ((dGb G (k + N) t (hNt k) hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    · intro y hy
      exact ((fpI G (k + N) t (hNt k) hy).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
  have yQ := g.cGW h e he acM.1
    (fun x hx v => (acM.2 x hx v).2)
  have w7 : h.ball (e p) rho ⊆ e '' g.ball p a := by
    have hh := g.dcr h e p hb
      (zero_lt_one.trans hC) (p9X.trans_lt hab) hK acM.1
      (fun y hy => (fpI G (k + N) t (hNt k) hy).of_le
        (by simp)) yQ
    simpa only [p9X] using hh
  have yT : 0 < Real.sqrt (S.scale (G.subsequence (k + N))) :=
    Real.sqrt_pos.mpr (S.aez (G.subsequence (k + N)))
  have aix : rho / Real.sqrt (S.scale (G.subsequence (k + N))) ≤ r0 := by
    apply (div_le_iff₀ yT).mpr
    have hh := (div_le_iff₀ hr0).mp (Real.le_sqrt_of_sq_le jg)
    simpa only [aew.scale, Function.comp_apply, mul_comm] using hh
  let W : mO := {
    domain := Icc (-G.exhaustion.time (k + N)) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-G.exhaustion.time (k + N),
      ⟨le_rfl, neg_nonpos.mpr (G.exhaustion.af7 (k + N)).le⟩,
      0, ⟨neg_nonpos.mpr (G.exhaustion.af7 (k + N)).le, le_rfl⟩,
      (neg_lt_zero.mpr (G.exhaustion.af7 (k + N))).ne⟩ }
  let U : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space (k + N), G.exhaustion.ak0 (k + N)⟩
  have wL : Icc (-rho ^ 2) 0 ⊆ (fun s : ℝ => t + s) ⁻¹' W.domain := by
    intro s hs
    apply zL.1
    constructor <;> linarith [hs.1, hs.2]
  have hball : h.ball (e p) rho ⊆
      (G.embedding (k + N)).forward t (hNt k) '' G.exhaustion.space (k + N) :=
    w7.trans (image_mono (haK.trans acM.1))
  have af3 : ∀ s (hs : s ∈ Ioc (-rho ^ 2) 0), ∀ y ∈ h.ball (e p) rho,
      |(S.flow (G.subsequence (k + N))).aPX
        ((G.embedding (k + N)).aaF (t + s)
          (wL (Ioc_subset_Icc_self hs)) ((G.embedding (k + N)).inverse t (hNt k) y))| /
        S.scale (G.subsequence (k + N)) ≤ rho⁻¹ ^ 2 := by
    intro s hs y hy
    obtain ⟨x, hx, hxy⟩ := w7 hy
    have hxK := haK hx
    have hinv : (G.embedding (k + N)).inverse t (hNt k) y = x := by
      change e.symm y = x
      rw [← hxy, e.left_inv (acM.1 hxK)]
    have hts : t + s ∈ I := by constructor <;> linarith [hs.1, hs.2]
    have hbound := kq (t + s) (p9W hts) x (hKr hxK)
    have lZ := (abs_lt.mp (zL.2.2 (t + s) hts
      (wL (Ioc_subset_Icc_self hs)) x hxK)).2
    rw [hinv]
    have hnorm : 0 ≤ (S.flow (G.subsequence (k + N))).aPX
        ((G.embedding (k + N)).aaF (t + s) (wL (Ioc_subset_Icc_self hs)) x) :=
      Real.sqrt_nonneg _
    rw [abs_of_nonneg hnorm]
    have htarget := (le_abs_self _).trans hbound
    linarith
  exact Cylinder.yNT
    (J := W) (U := U) (G.embedding (k + N)) ⟨t, hNt k⟩ (e p)
    jD aix wL (hnon (hNt k)) hball af3
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local notation "GeneralizedBoundedDistanceHypotheses" =>
  PoincareMT.fYP
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem yNV
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ (S : aew.{u})
        (epsilon C kappa r0 mu : ℝ),
        epsilon ≤ oB →
      ∀ _H : bf6 S epsilon C kappa r0 mu,
      ∀ (T aHx : ℝ), 0 < T → T < aHx →
      ∀ G : ab9 S (Ioc (-T) 0),
        (∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
          Nonempty (bAW S k A aHx kappa r0)) →
      ∀ A : ℝ, 0 < A →
        ∃ delta : ℝ, 0 < delta ∧ T + delta < aHx ∧
          ∃ B : ℝ, 0 ≤ B ∧
            ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
              Nonempty (iDg S
                (G.subsequence k) A (T + delta) B eta kappa r0) := by
  obtain ⟨oB, aQs, eW4, yNW⟩ :=
    yNX P
  refine ⟨oB, aQs, eW4, ?_⟩
  intro S epsilon C kappa r0 mu cn2 _H T aHx hT bQj G aJO A hA
  have yNY : GeneralizedBoundedDistanceHypotheses S epsilon C :=
    ⟨_H.branch, _H.canonical⟩
  obtain ⟨B0, hB0, hscalar⟩ := yNW S epsilon C _H.epsilon_pos
    cn2 _H.C_pos yNY T hT G (2 * A) (by linarith)
  let D : ℝ := max 4 (B0 + 1)
  have hD : 4 ≤ D := by
    exact le_max_left _ _
  have aNG : 0 < D := lt_of_lt_of_le (by norm_num) hD
  let S' : aew :=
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
  let H' : bf6 S' epsilon C kappa r0 mu :=
    gLz _H G.subsequence G.ahP
  have iDi : ∀ᶠ k : ℕ in atTop,
      Nonempty (bAW S' k A aHx kappa r0) := by
    filter_upwards [G.ahP.tendsto_atTop.eventually
      (aJO A hA)] with k hk
    obtain ⟨e⟩ := hk
    refine ⟨{
      embedding := e.embedding
      aL2 := e.aL2
      asd := e.asd }⟩
  have hprefix : ∀ t : ℝ, 0 < t → ∀ htT : t < T,
      ∀ᶠ k : ℕ in atTop,
        ∃ e : bAW S' k A aHx kappa r0,
          ∀ s (hs : s ∈ Icc (-t) 0)
            (x : ((S'.flow k).slice (S'.base k).1).carrier),
            x ∈ S'.aj2 k A →
              (S'.flow k).scalar
                ((bDy.bMU e
                  (htT.trans bQj)).aaF s hs x) ≤
                D * S'.scale k := by
    intro t ht htT
    have mgd := p8u
      (S := S') (T := T) G' hA bQj iDi (by
        simpa only [G', S', bGt,
          aew.scale, aew.aj2] using hscalar)
        t ht htT
    filter_upwards [mgd] with k hk
    obtain ⟨e, he⟩ := hk
    refine ⟨e, ?_⟩
    intro s hs x hx
    simpa only [D, G', S', bGt, Function.id_def,
      aew.scale, aew.aj2] using he s hs x hx
  obtain ⟨hdelta, adr, acg⟩ :=
    p8q
      P.m04 H' A T aHx D hA hT bQj hD hprefix
  refine ⟨_, hdelta, adr, 26 * D, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (le_trans (by norm_num) hD)
  · intro eta jh
    filter_upwards [acg eta jh] with k hk
    obtain ⟨e, kq, aDz⟩ := hk
    refine ⟨by
      let e' := mf7 e adr
        (fun s hs x _hx => kq s hs x)
        (fun s hs x _hx => aDz s hs x)
      exact {
        embedding := e'.embedding
        aL2 := e'.aL2
        apC := e'.apC
        bA1 := e'.bA1
        asd := e'.asd }
      ⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
private theorem pcC {q : ℝ} (hq : 0 < q) :
    Real.sqrt q * q ^ (-1 / 2 : ℝ) = 1 := by
  rw [neg_div, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hq).ne'
section Transport
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
omit [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M] in
private theorem wba (g : RiemannianMetric 3 M)
    (x : M) (a b : Qi (𝓡 3) x)
    (ha : g.inner x a a = 1) (hb : g.inner x b b = 1)
    (hab : g.inner x a b = 0) : Qs ℝ ![a, b] := by
  let : Bundle.RiemannianBundle (Qi (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hna : ‖a‖ = 1 := by
    have h : inner ℝ a a = 1 := ha
    nlinarith [real_inner_self_eq_norm_sq a, norm_nonneg a]
  have hnb : ‖b‖ = 1 := by
    have h : inner ℝ b b = 1 := hb
    nlinarith [real_inner_self_eq_norm_sq b, norm_nonneg b]
  have horth : Orthonormal ℝ (![a, b] : Fin 2 → Qi (𝓡 3) x) := by
    constructor
    · intro i
      fin_cases i
      · exact hna
      · exact hnb
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hab
      · change inner ℝ b a = 0
        rw [real_inner_comm]
        exact hab
      · exact (hij rfl).elim
  exact horth.linearIndependent
theorem aFS.pcD
    {K : oz 3 M} {p : M}
    (A : aFS K p 0) :
    m7 (K.flow.metric 0) univ =
      ENNReal.ofReal (A.scale ^ (-3 / 2 : ℝ)) *
        m7 (A.target.flow.metric 0) univ := by
  have d7 : ame (A.target.flow.metric 0) (K.flow.metric 0)
      (Diffeomorph.refl (𝓡 3) M ∞) A.scale⁻¹ := by
    intro x v w
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rw [A.ahN, zero_div, zero_add, inv_mul_cancel_left₀ A.iO.ne']
    rfl
  have h := Homothety.homothety_volume_image
    (A.target.flow.metric 0) (K.flow.metric 0)
    (Diffeomorph.refl (𝓡 3) M ∞) A.scale⁻¹ (inv_pos.mpr A.iO) d7 univ
  simp only [Diffeomorph.coe_refl, image_id, Nat.cast_ofNat] at h
  change m7 (K.flow.metric 0) univ =
    ENNReal.ofReal ((A.scale⁻¹) ^ (3 / 2 : ℝ)) *
      m7 (A.target.flow.metric 0) univ at h
  rw [← Real.rpow_neg_eq_inv_rpow] at h
  simpa only [neg_div] using h
end Transport
theorem wa7
    (P : aXn.{u}) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
        (K : oz 3 M),
        ¬ aWx K →
        Qf (univ : Set M) →
        (Nonempty (aDp .bFK (univ : Set M)) ∨
          Nonempty (aDp .boG (univ : Set M))) →
        (∀ x : M, au4 (K.flow.metric 0) univ <
          D * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)) →
        Nonempty (fjE K C) := by
  obtain ⟨kappa, aaS, hnc⟩ := P.boU
  obtain ⟨c, hc, b1Q⟩ :=
    wbb P aaS hD.le
  obtain ⟨d, v, V, hd, hv, hV, z9⟩ :=
    wa8 P aaS hD.le
  obtain ⟨L, hL, hscalar⟩ := lDX P aaS hD.le
  let C : ℝ := 1 + D + V + L + c⁻¹ + v⁻¹ + (d⁻¹) ^ 2
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hvi : 0 < v⁻¹ := inv_pos.mpr hv
  have hdi : 0 < d⁻¹ := inv_pos.mpr hd
  have hC : 0 < C := by dsimp [C]; positivity
  have hDC : D ≤ C := by dsimp [C]; nlinarith [sq_nonneg d⁻¹]
  have hVC : V ≤ C := by dsimp [C]; nlinarith [sq_nonneg d⁻¹]
  have hLC : L < C := by dsimp [C]; nlinarith [sq_nonneg d⁻¹]
  have hic : C⁻¹ ≤ c := by
    have h : c⁻¹ ≤ C := by dsimp [C]; nlinarith [sq_nonneg d⁻¹]
    simpa only [inv_inv] using inv_anti₀ hci h
  have hiv : C⁻¹ ≤ v := by
    have h : v⁻¹ ≤ C := by dsimp [C]; nlinarith [sq_nonneg d⁻¹]
    simpa only [inv_inv] using inv_anti₀ hvi h
  have hCd : C ^ (-1 / 2 : ℝ) ≤ d := by
    have h : (d⁻¹) ^ 2 ≤ C := by dsimp [C]; linarith
    have hroot : d⁻¹ ≤ Real.sqrt C := Real.le_sqrt_of_sq_le h
    rw [neg_div, Real.rpow_neg hC.le, ← Real.sqrt_eq_rpow]
    simpa only [inv_inv] using inv_anti₀ hdi hroot
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aeV hcompact htop hdiam
  let K' : oz 3 M :=
    { K with kappa := kappa, aqS := aaS, asd := hnc K aeV }
  have hbounds (x : M) :
      C ^ (-1 / 2 : ℝ) * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ) <
          au4 (K.flow.metric 0) univ ∧
      ENNReal.ofReal (C⁻¹ * (K.flow.connection 0).aF x ^ (-3 / 2 : ℝ)) <
          m7 (K.flow.metric 0) univ ∧
      m7 (K.flow.metric 0) univ <
          ENNReal.ofReal (C * (K.flow.connection 0).aF x ^ (-3 / 2 : ℝ)) ∧
      0 < (K.flow.connection 0).aF x ∧
      ∀ y (a b : Qi (𝓡 3) y),
        (K.flow.metric 0).inner y a a = 1 →
        (K.flow.metric 0).inner y b b = 1 →
        (K.flow.metric 0).inner y a b = 0 →
        C⁻¹ * (K.flow.connection 0).aF x <
            (K.flow.connection 0).oH y a b ∧
        (K.flow.connection 0).oH y a b <
            C * (K.flow.connection 0).aF x := by
    obtain ⟨A⟩ := P.normalization M K' x 0 le_rfl
    have jg : A.scale = (K.flow.connection 0).aF x := A.baS
    have hq : 0 < A.scale := A.iO
    have hs : 0 < Real.sqrt A.scale := Real.sqrt_pos.mpr hq
    have kF : 0 < A.scale ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hq _
    have jKP : 0 < A.scale ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hq _
    have lD0 : aBl A.target.flow kappa := by
      have heq : A.target.kappa = kappa := A.dTi
      simpa only [heq] using A.target.asd
    have lD1 : au4 (A.target.flow.metric 0) univ ≤ D := by
      rw [A.jJP]
      have hx : au4 (K'.flow.metric 0) univ <
          D * A.scale ^ (-1 / 2 : ℝ) := by simpa only [jg] using hdiam x
      apply le_of_lt
      calc
        Real.sqrt A.scale * au4 (K'.flow.metric 0) univ <
            Real.sqrt A.scale * (D * A.scale ^ (-1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_left hx hs
        _ = D := by rw [mul_left_comm, pcC hq, mul_one]
    obtain ⟨pcE, wbd, wbe⟩ := z9 A.target x lD0
      A.bk0 hcompact lD1
    have wbf := hscalar A.target x lD0
      A.bk0 hcompact lD1
    rw [A.jJP] at pcE
    rw [← jg]
    refine ⟨?_, ?_, ?_, hq, ?_⟩
    · apply (mul_lt_mul_iff_right₀ hs).mp
      calc
        Real.sqrt A.scale * (C ^ (-1 / 2 : ℝ) * A.scale ^ (-1 / 2 : ℝ)) =
            C ^ (-1 / 2 : ℝ) := by
          rw [mul_left_comm, pcC hq, mul_one]
        _ ≤ d := hCd
        _ < Real.sqrt A.scale * au4 (K.flow.metric 0) univ := pcE
    · change ENNReal.ofReal (C⁻¹ * A.scale ^ (-3 / 2 : ℝ)) <
        m7 (K'.flow.metric 0) univ
      rw [A.pcD]
      calc
        ENNReal.ofReal (C⁻¹ * A.scale ^ (-3 / 2 : ℝ)) ≤
            ENNReal.ofReal (v * A.scale ^ (-3 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hiv jKP.le)
        _ = ENNReal.ofReal (A.scale ^ (-3 / 2 : ℝ)) * ENNReal.ofReal v := by
          rw [ENNReal.ofReal_mul hv.le, mul_comm]
        _ < _ := ENNReal.mul_lt_mul_right
          (ENNReal.ofReal_pos.mpr jKP).ne' ENNReal.ofReal_ne_top wbd
    · change m7 (K'.flow.metric 0) univ <
        ENNReal.ofReal (C * A.scale ^ (-3 / 2 : ℝ))
      rw [A.pcD]
      calc
        ENNReal.ofReal (A.scale ^ (-3 / 2 : ℝ)) *
            m7 (A.target.flow.metric 0) univ <
            ENNReal.ofReal (A.scale ^ (-3 / 2 : ℝ)) * ENNReal.ofReal V :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr jKP).ne'
            ENNReal.ofReal_ne_top wbe
        _ = ENNReal.ofReal (V * A.scale ^ (-3 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_mul hV.le, mul_comm]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hVC jKP.le)
    · intro y a b ha hb hab
      let a' := (Real.sqrt A.scale)⁻¹ • a
      let b' := (Real.sqrt A.scale)⁻¹ • b
      have ha' : (A.target.flow.metric 0).inner y a' a' = 1 :=
        (A.dS4 y a a).trans ha
      have hb' : (A.target.flow.metric 0).inner y b' b' = 1 :=
        (A.dS4 y b b).trans hb
      have hab' : (A.target.flow.metric 0).inner y a' b' = 0 :=
        (A.dS4 y a b).trans hab
      have hlo := b1Q A.target x lD0 A.bk0
        hcompact lD1 y a' b'
        (wba _ y a' b' ha' hb' hab')
      have hhi : (A.target.flow.connection 0).oH y a' b' ≤ L :=
        (le_abs_self _).trans
          (((A.target.flow.connection 0).dMz
            y a' b').trans ((P.bmQ M A.target 0 0 le_rfl le_rfl y).trans
              (wbf y)))
      change c < (A.target.flow.connection 0).oH y
        ((Real.sqrt A.scale)⁻¹ • a) ((Real.sqrt A.scale)⁻¹ • b) at hlo
      change (A.target.flow.connection 0).oH y
        ((Real.sqrt A.scale)⁻¹ • a) ((Real.sqrt A.scale)⁻¹ • b) ≤ L at hhi
      rw [A.jJQ] at hlo hhi
      constructor
      · exact (lt_div_iff₀ hq).mp (hic.trans_lt hlo)
      · exact (div_lt_iff₀ hq).mp (hhi.trans_lt hLC)
  refine ⟨{
    compact := hcompact
    positive := ?_
    topology := htop
    bIJ := fun x => (hbounds x).1
    bvH := ?_
    lB7 := fun x => (hbounds x).2.1
    lB8 := fun x => (hbounds x).2.2.1
    fSh := fun x => (hbounds x).2.2.2.2 }⟩
  · intro y a b ha hb hab
    exact (mul_pos (inv_pos.mpr hC) (hbounds y).2.2.2.1).trans
      ((hbounds y).2.2.2.2 y a b ha hb hab).1
  · intro x
    exact (hdiam x).trans_le (mul_le_mul_of_nonneg_right hDC
      (Real.rpow_nonneg (hbounds x).2.2.2.1.le _))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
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
theorem pdm
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    {Q : Set G.limit.carrier.carrier} (hQ : Qf Q)
    {δ ε : ℝ} (hδε : δ < ε) (au7 : ε < 1 / 200)
    (ach : ∀ x ∈ Q, ∃ N : amh G.limit.flow 0 δ, N.center = x) :
    ∀ᶠ k in atTop, ∀ x ∈ Q,
      ∃ N : amh (S.term (G.subsequence k)).flow 0 ε,
        N.center = ((e k).toFun (0, x)).2 := by
  classical
  have hlocal (x : Q) : ∃ U : Set G.limit.carrier.carrier,
      IsOpen U ∧ (x : G.limit.carrier.carrier) ∈ U ∧
        ∀ᶠ k in atTop, ∀ y ∈ U,
          ∃ N : amh (S.term (G.subsequence k)).flow 0 ε,
            N.center = ((e k).toFun (0, y)).2 := by
    obtain ⟨N, hN⟩ := ach x x.property
    obtain ⟨U, hU, hcenter, hsource⟩ :=
      hconv.we6 nT N hδε au7
    exact ⟨U, hU, hN ▸ hcenter, hsource⟩
  choose U hU hcenter hsource using hlocal
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hcenter ⟨x, hx⟩⟩)
  filter_upwards [t.eventually_all.mpr (fun x _ => hsource x)] with k hk x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
  exact hk y hyt x hxy
end aqw
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem jKa
    (P : a6Q.{u}) :
    imT.{u} := by
  exact v9j P
    (v9p P.dDf.gCA)
theorem v9q
    (P : aJL.{u}) :
    pbk P := by
  exact jKa P.fjP
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem eac {α : ℝ} (hα : 0 < α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (D : aO g), N.epsilon ≤ ε₀ →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        |N.scale ^ 2 * D.aF (N.cO (q, s)) - 1| < α ∧
        ∀ i j : Fin 3,
          |D.e4 (N.bmV q s 0)
              (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0
                (afE i))
              (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0
                (afE j)) -
            (if i = j ∧ i ≠ 2 then 1 else 0)| < α := by
  obtain ⟨ε₀, hε₀, bvP, adh⟩ :=
    wgH.{u} hα
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hε q s hs
  obtain ⟨h, Dh, heq, hscalar, asQ⟩ := adh N hε q hs
  obtain ⟨kPU, wgI⟩ := N.iob D q hs Dh heq
  refine ⟨?_, fun i j => ?_⟩
  · simpa only [kPU, jLd] using hscalar
  · simpa only [wgI, lFu] using asQ i j
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
private theorem vbZ {H t τ : ℝ}
    (hτ : 0 < τ) (hcap : τ ≤ 1 / 200) (hH : 0 ≤ H) (hHτ : H ≤ 6 * τ)
    (d7 : |2 * H + t ^ 2 - 1| ≤ 3 * τ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 2 * (2 * H + (t - σ) ^ 2) ≤ 27 * τ := by
  have ht : |t ^ 2 - 1| ≤ 15 * τ := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp d7).1, (abs_le.mp d7).2]
  have hroot (z : ℝ) (hz : 0 ≤ z) : |z - 1| ≤ |z ^ 2 - 1| := by
    have heq : |z ^ 2 - 1| = |z - 1| * (z + 1) := by
      rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring,
        abs_mul, abs_of_nonneg (by linarith : 0 ≤ z + 1)]
    rw [heq]
    nlinarith [abs_nonneg (z - 1)]
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |t - σ| ≤ 15 * τ := by
    by_cases hpos : 0 ≤ t
    · exact ⟨1, Or.inl rfl, (hroot t hpos).trans ht⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h := (hroot (-t) (by linarith)).trans (by simpa only [neg_sq] using ht)
      simpa only [show -t - 1 = -(t - -1) by ring, abs_neg] using h
  obtain ⟨σ, hσ, yJ⟩ := hsign
  have hsq : (t - σ) ^ 2 ≤ (15 * τ) ^ 2 := by
    simpa only [← pow_two, sq_abs] using mul_self_le_mul_self (abs_nonneg (t - σ)) yJ
  refine ⟨σ, hσ, ?_⟩
  nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hcap)]
theorem vbl {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qh M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ (q q' : aZ) {s s' : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      s' ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
      N.cO (q, s) = N'.cO (q', s') →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        g.cV (N.cO (q, s))
          ((show TangentSpace (𝓡 3) (N.cO (q, s)) from
              N'.dnC q' s' (baC 2)) -
            σ • N.dnC q s (baC 2)) < α := by
  let τ : ℝ := min (1 / 200) (α ^ 2 / 100)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have lm9 : τ ≤ 1 / 200 := min_le_left _ _
  have hτα : τ ≤ α ^ 2 / 100 := min_le_right _ _
  obtain ⟨εR, hεR, _, asq⟩ := vaR.{u} hτ
  obtain ⟨εS, hεS, _, jg⟩ := b1i.{u} (by norm_num : (0 : ℝ) < 1)
  refine ⟨min τ (min εR εS), lt_min hτ (lt_min hεR hεS),
    (min_le_left _ _).trans lm9, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' q q' s s' hs hs' hx
  have hNτ := hN.trans (min_le_left _ _)
  have hN'τ := hN'.trans (min_le_left _ _)
  have hNR := hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have vb0 := hN'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNS := hN.trans ((min_le_right _ _).trans (min_le_right _ _))
  have lna := hN'.trans ((min_le_right _ _).trans (min_le_right _ _))
  let x := N.cO (q, s)
  let e := baC 2
  let T := (RiemannianMetric.alu 2).symm
  let G := fun v : Qa ℝ (Fin 3) => ctH 0 v v
  let A : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
    N.dnC q s
  let A' : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
    N'.dnC q' s'
  let F : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0
  let F' : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N'.bCL q' s') 0
  let R : Qa ℝ (Fin 3) →ₗ[ℝ] Qa ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    bY.Splitting.cgk N.connection x
  have hTe : T e = (0, 1) := jB2 2
  have oQW (v w : Qa ℝ (Fin 3)) : R v w = N.connection.e4 x v w :=
    bY.Splitting.bS8 _ _ v w
  have hGe : G e = 1 := by
    dsimp only [G]
    rw [jB1]
    change 2 * ‖(T e).1‖ ^ 2 + (T e).2 ^ 2 = 1
    rw [hTe]
    norm_num
  have hne : ‖e‖ ^ 2 = 1 := by
    rw [RiemannianMetric.oQP]
    change ‖(T e).1‖ ^ 2 + (T e).2 ^ 2 = 1
    rw [hTe]
    norm_num
  have d7 (v : Qa ℝ (Fin 3)) :
      |g.inner x (A v) (A v) - G v| ≤ N.epsilon * G v := by
    change |g.inner (N.cO (q, s))
      (N.dnC q s v) (N.dnC q s v) - G v| ≤ _
    rw [N.oQS q hs]
    exact N.oQR q hs v
  have aMg (v : Qa ℝ (Fin 3)) :
      |g.inner x (A' v) (A' v) - G v| ≤ N'.epsilon * G v := by
    change |g.inner (N.cO (q, s)) (A' v) (A' v) - G v| ≤ _
    rw [hx]
    change |g.inner (N'.cO (q', s'))
      (N'.dnC q' s' v) (N'.dnC q' s' v) - G v| ≤ _
    rw [N'.oQS q' hs']
    exact N'.oQR q' hs' v
  obtain ⟨v, hv⟩ := (N.vbX q hs).2 (A' e)
  change A v = A' e at hv
  have gm8 : 0 ≤ G v :=
    (sq_nonneg ‖v‖).trans (oQQ v)
  have hm := d7 v
  rw [hv] at hm
  have hm' := aMg e
  rw [hGe, mul_one] at hm'
  have hG : G v ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hNτ gm8
    have ae2j := mul_le_mul_of_nonneg_right lm9 gm8
    nlinarith [(abs_le.mp hm).1, (abs_le.mp hm').2]
  have hnv : ‖v‖ ^ 2 ≤ 2 := (oQQ v).trans hG
  have oQX : |G v - 1| ≤ 3 * τ := by
    have hmul := mul_le_mul hNτ hG gm8 hτ.le
    have adp := abs_sub_le (G v) (g.inner x (A' e) (A' e)) 1
    rw [abs_sub_comm (G v) (g.inner x (A' e) (A' e))] at adp
    linarith
  let r := N.scale / N'.scale
  have hrpos : 0 < r := div_pos N.iO N'.iO
  have hr : r < 2 := by
    have hi : (N'.carrier ∩ N.carrier).Nonempty := by
      refine ⟨x, ?_, ?_⟩
      · change N.cO (q, s) ∈ N'.carrier
        rw [hx]
        exact N'.acj ⟨mem_univ _, hs'⟩
      · exact N.acj ⟨mem_univ _, hs⟩
    have h := (jg N' N lna hNS hi).2
    change |r - 1| < 1 at h
    linarith [(abs_lt.mp h).2]
  have hFv : F v = r • F' e := by
    have h := congrArg (fun w : Qa ℝ (Fin 3) => N.scale • w) hv
    change N.scale • (N.scale⁻¹ • F v) = N.scale • (N'.scale⁻¹ • F' e) at h
    simpa only [smul_smul, mul_inv_cancel₀ N.iO.ne', one_smul, r,
      div_eq_mul_inv] using h
  have hRu : |R (F v) (F v) - ‖(T v).1‖ ^ 2| ≤ τ * ‖v‖ ^ 2 := by
    rw [oQW]
    exact asq N hNR q hs v
  have vb1 : |R (F' e) (F' e)| ≤ τ := by
    have h := asq N' vb0 q' hs' e
    change |N'.connection.e4 (N'.cO (q', s')) (F' e) (F' e) -
      ‖(T e).1‖ ^ 2| ≤ τ * ‖e‖ ^ 2 at h
    rw [hTe, hne] at h
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one] at h
    rw [← hx] at h
    have hR : N'.connection.e4 x (F' e) (F' e) = N.connection.e4 x (F' e) (F' e) := by
      unfold aO.e4
      simp_rw [N'.connection.eO5 N.connection x]
    exact (congrArg abs ((oQW _ _).trans hR.symm)).trans_le h
  have hRv : |R (F v) (F v)| ≤ 4 * τ := by
    have heq : R (F v) (F v) = r ^ 2 * R (F' e) (F' e) := by
      rw [hFv]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left vb1 (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith : r ^ 2 ≤ 4) hτ.le)
  have hH : ‖(T v).1‖ ^ 2 ≤ 6 * τ := by
    have hmul := mul_le_mul_of_nonneg_left hnv hτ.le
    linarith [(abs_le.mp hRu).1, (abs_le.mp hRv).2]
  have d79 : G v = 2 * ‖(T v).1‖ ^ 2 + (T v).2 ^ 2 :=
    jB1 v
  rw [d79] at oQX
  obtain ⟨σ, hσ, yJ⟩ := vbZ hτ lm9
    (sq_nonneg ‖(T v).1‖) hH oQX
  refine ⟨σ, hσ, ?_⟩
  have cgl : G (v - σ • e) = 2 * ‖(T v).1‖ ^ 2 + ((T v).2 - σ) ^ 2 := by
    dsimp only [G]
    rw [jB1]
    change 2 * ‖(T (v - σ • e)).1‖ ^ 2 + (T (v - σ • e)).2 ^ 2 = _
    simp [map_sub, map_smul, hTe]
  have bj6 : A (v - σ • e) = A' e - σ • A e := by rw [map_sub, map_smul, hv]
  have hbound : g.inner x (A' e - σ • A e) (A' e - σ • A e) ≤ 27 * τ := by
    have hm := (abs_le.mp (d7 (v - σ • e))).2
    rw [bj6] at hm
    have hnonneg : 0 ≤ G (v - σ • e) := by rw [cgl]; positivity
    have hmul := mul_le_mul_of_nonneg_right (show N.epsilon ≤ 1 by linarith) hnonneg
    rw [← cgl] at yJ
    linarith
  change Real.sqrt (g.inner x (A' e - σ • A e) (A' e - σ • A e)) < α
  exact (Real.sqrt_lt' hα).mpr (hbound.trans_lt (by nlinarith [sq_pos_of_pos hα]))
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
  (Q : ℝ) (hQ : 0 < Q)
def zS.fhf (tau : ℝ)
    (ko : tau ≤ Q * S.scale ^ 2 / 4) (s : ℝ) (hs : s ∈ Icc (-tau) 0)
    (x : ak9 S) : F.point :=
  ⟨t + (s / (Q * S.scale ^ 2)) / (S.scale⁻¹ ^ 2),
    zS.etp S Q hQ tau ko s hs x⟩
theorem zS.oSM (tau : ℝ)
    (ko : tau ≤ Q * S.scale ^ 2 / 4) (s : ℝ) (hs : s ∈ Icc (-tau) 0)
    (x : ak9 S) :
    (zS.fhf S Q hQ tau ko s hs x).1 ∈
      F.interval :=
  S.oSN (zS.lov S Q hQ ko hs)
theorem zS.oSO
    (P : kD.{u})
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4)
    (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : ak9 S)
    (v w : TangentSpace (𝓡 3) x) :
    let p := zS.fhf S Q hQ tau ko s hs x;
    -((F.connection p.1).agn p.2 / Q) *
        M04.aj1
          ((zS.bye S H Q hQ tau kB ko).metric s) x v w ≤
      ((zS.bye S H Q hQ tau kB ko).connection s).jW
        x v w v w := by
  let p := zS.fhf S Q hQ tau ko s hs x
  let f := zS.etp S Q hQ tau ko s hs
  let dv := mfderiv (𝓡 3) (𝓡 3) f x v
  let dw := mfderiv (𝓡 3) (𝓡 3) f x w
  let g := (zS.bye S H Q hQ tau kB ko).metric s
  have acN : M04.aj1 g x v w = Q ^ 2 * M04.aj1 (F.metric p.1) p.2 dv dw := by
    unfold M04.aj1
    dsimp only [g]
    rw [zS.ifv S H Q hQ tau kB ko s hs,
      zS.ifv S H Q hQ tau kB ko s hs,
      zS.ifv S H Q hQ tau kB ko s hs]
    dsimp only [p, zS.fhf, dv, dw, f]
    ring
  have hbase := (F.connection p.1).oSv
    (P.acO 3 (F.slice p.1).carrier (F.metric p.1) (F.connection p.1)) p.2 dv dw
  calc
    -((F.connection p.1).agn p.2 / Q) * M04.aj1 g x v w =
        Q * (-(F.connection p.1).agn p.2 *
          M04.aj1 (F.metric p.1) p.2 dv dw) := by
      rw [acN]
      field_simp [hQ.ne']
    _ ≤ Q * (F.connection p.1).jW p.2 dv dw dv dw :=
      mul_le_mul_of_nonneg_left hbase hQ.le
    _ = _ := (zS.vgh S H Q hQ
      tau kB ko s hs x v w v w).symm
theorem zS.oSP
    (P : kD.{u})
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4)
    (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : ak9 S) {K : ℝ}
    (kq : aO.iQ
      ((zS.bye S H Q hQ tau kB ko).connection s) x ≤ K) :
    F.scalar (zS.fhf S Q hQ tau ko s hs x) ≤
      (9 * K) * Q := by
  let p := zS.fhf S Q hQ tau ko s hs x
  let g := (zS.bye S H Q hQ tau kB ko).metric s
  let D := (zS.bye S H Q hQ tau kB ko).connection s
  have hscalar : D.aF x ≤ 9 * K := by
    calc
      D.aF x ≤ |D.aF x| := le_abs_self _
      _ ≤ (3 : ℝ) ^ 2 * D.iQ x :=
        Proofs.M09.jCN P g D x
      _ ≤ (3 : ℝ) ^ 2 * K := mul_le_mul_of_nonneg_left kq (sq_nonneg _)
      _ = 9 * K := by norm_num
  have yA := zS.vgi S H Q hQ
    tau kB ko s hs x
  change D.aF x = F.scalar p / Q at yA
  exact (div_le_iff₀ hQ).mp (yA ▸ hscalar)
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem vgF
    (axL : bvE.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∃ K R rho : ℝ, 0 < K ∧
        R = RiemannianMetric.bz2 3 K (1 / 8)
          (dnP * (1 / 8 : ℝ) ^ 3) ∧
        0 < R ∧ R < 1 / 8 ∧ 0 < rho ∧ 2 * rho < R ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
          ∃ B : ℕ → ℝ, (∀ m, 0 < B m) ∧
            ∀ (F : uO.{u}) (t : ℝ)
              (S : zS F t epsilon)
              (H : btv (C := F.slice t)
                (U := ak9 S) (J := bfO)
                (a7Y S) (zS.bqX S)),
              let G := zS.aRk S H
              let p : ak9 S := baF S
              (∀ s ∈ Icc (-(1 / 2 : ℝ)) 0, ∀ x : ak9 S,
                (G.connection s).iQ x ≤ K) ∧
              ∃ L : E ≃L[ℝ] E,
              ∃ dQ : PartialDiffeomorph (𝓡 3) (𝓡 3) E (ak9 S) ∞,
                dQ.source = Metric.ball 0 R ∧
                dQ.target = (G.metric 0).ball p R ∧
                dQ 0 = p ∧
                (∀ v w, (G.metric 0).c7 (extChartAt (𝓡 3) p).symm
                  (extChartAt (𝓡 3) p p) (L v) (L w) = inner ℝ v w) ∧
                HasFDerivAt (fun w => extChartAt (𝓡 3) p (dQ w))
                  L.toContinuousLinearMap 0 ∧
                (∀ v w, (G.metric 0).c7 dQ 0 v w = inner ℝ v w) ∧
                (∀ w ∈ Metric.ball 0 R,
                  (G.metric 0).og (fun s : ℝ => dQ (s • w))
                    {s : ℝ | s • w ∈ Metric.ball 0 R}) ∧
                (∀ w ∈ Metric.ball 0 R, ∀ s ∈ Icc (0 : ℝ) 1,
                  (G.metric 0).cV (dQ (s • w))
                    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun a : ℝ => dQ (a • w)) s 1) = ‖w‖) ∧
                (∀ w ∈ Metric.ball 0 R,
                  (G.metric 0).edist p (dQ w) = ENNReal.ofReal ‖w‖) ∧
                (∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
                  (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (G.metric 0).c7 dQ x v v ∧
                    (G.metric 0).c7 dQ x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
                (∀ m : ℕ, ∀ s ∈ Icc (-(1 / 4 : ℝ)) 0, ∀ x ∈ Metric.ball (0 : E) R,
                  (G.connection s).aah m (dQ x) ≤ B m) ∧
                (G.connection 0).aF (dQ 0) = 1 := by
  classical
  obtain ⟨l8, aIk, ap3, K, hK, hsource⟩ :=
    oSU axL
  let v : ℝ := dnP * (1 / 8 : ℝ) ^ 3
  have hv : 0 < v :=
    mul_pos loE (pow_pos (by norm_num) 3)
  let R : ℝ := RiemannianMetric.bz2 3 K (1 / 8) v
  have hR : 0 < R :=
    RiemannianMetric.dyU 3 K (by norm_num) v
  have a2H : R < 1 / 8 :=
    RiemannianMetric.dOe 3 K (by norm_num) v
  obtain ⟨rho, jD, atx, mK⟩ :=
    RiemannianMetric.fa7 hR K
  refine ⟨l8, aIk, ap3, K, R, rho, hK, rfl,
    hR, a2H, jD, atx, ?_⟩
  intro epsilon hepsilon cQ
  obtain ⟨B, hB, acg⟩ := hsource epsilon hepsilon cQ
  refine ⟨B, hB, ?_⟩
  intro F t S H
  let G := zS.aRk S H
  let p : ak9 S := baF S
  have loF : epsilon ≤ (1 / 200 : ℝ) := cQ.trans ap3
  have kF : epsilon < 1 / 2 := loF.trans_lt (by norm_num)
  let N := zS.dRz S H kF
  obtain ⟨kq, hderiv⟩ := acg F t S H
  have hinv : (200 : ℝ) ≤ epsilon⁻¹ := by
    have h := one_div_le_one_div_of_le hepsilon loF
    norm_num at h
    exact h
  have adr : (1 : ℝ) ≤ epsilon⁻¹ / 16 := by linarith only [hinv]
  have o9 : (1 : ℝ) ≤ epsilon⁻¹ / 8 := by linarith only [hinv]
  have aPA : IsCompact (closure ((G.metric 0).ball p (epsilon⁻¹ / 8))) :=
    (zS.vgt S H kF).2.1
  have hcompact : IsCompact (closure ((G.metric 0).ball p 1)) :=
    aPA.of_isClosed_subset isClosed_closure (closure_mono
      (fun x hx => hx.trans_le (ENNReal.ofReal_le_ofReal o9)))
  have z9 (q : ak9 S) (hq : q ∈ (G.metric 0).ball p (1 / 8)) :
      ENNReal.ofReal v ≤ (G.metric 0).e6 ((G.metric 0).ball q (1 / 8)) := by
    exact oS1 N rfl rfl loF
      (by norm_num : (0 : ℝ) < 1) adr
      (hq.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 8 : ℝ) ≤ 1)))
      (by norm_num : (0 : ℝ) < 1 / 8) le_rfl
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : ak9 S → Type _) :=
    ⟨(G.metric 0).toRiemannianMetric⟩
  have hp : p ∈ (G.metric 0).ball p (1 / 8) := by
    change (G.metric 0).edist p p < ENNReal.ofReal (1 / 8 : ℝ)
    rw [show (G.metric 0).edist p p = 0 from Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨L, dQ, loG, oS2, hzero, hL, hd, ow, hdist, hell⟩ :=
    llu (G.metric 0) (G.connection 0) p
      (n := 3) (K := K) (δ := (1 / 8 : ℝ)) (v := v)
      (r := (1 / 8 : ℝ)) (S := (1 : ℝ)) (R := R) (ρ := rho)
      (by norm_num) hK.le (by norm_num) hv (by norm_num) (by norm_num)
      rfl atx mK hcompact
      (fun x _ => kq 0 (by norm_num) x) z9 p hp
  have hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ dQ (Metric.ball 0 R) := by
    simpa only [loG] using dQ.contMDiffOn
  have aiA : ∀ v w, (G.metric 0).c7 dQ 0 v w = inner ℝ v w :=
    (G.metric 0).bZM p
      (hsmooth.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)))
      hzero hd hL
  have oM : ∀ w ∈ Metric.ball 0 R, ∀ s ∈ Icc (0 : ℝ) 1,
      (G.metric 0).cV (dQ (s • w))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun a : ℝ => dQ (a • w)) s 1) = ‖w‖ := by
    intro w hw s hs
    exact (G.metric 0).esR p L
      hzero hL hd ow hw hs
  refine ⟨kq, L, dQ, loG, oS2, hzero, hL, hd,
    aiA, ow, oM, hdist, hell, ?_, ?_⟩
  · intro m s hs x hx
    apply hderiv m s hs (dQ x)
    have hmem : dQ x ∈ (G.metric 0).ball p R := by
      rw [← oS2]
      exact dQ.map_source (loG.symm ▸ hx)
    exact hmem.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [a2H, adr]))
  · rw [hzero]
    exact zS.oSY S H
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
private theorem vgM {Q : ℝ} (hQ : 0 < Q) (m : ℕ) :
    Q * (Real.sqrt Q)⁻¹ ^ (4 + m) = (Real.sqrt Q)⁻¹ ^ (m + 2) := by
  have hs : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  rw [show 4 + m = 2 + (m + 2) by omega, pow_add]
  have hcancel : Q * (Real.sqrt Q)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hQ.le, mul_inv_cancel₀ hQ.ne']
  rw [← mul_assoc, hcancel, one_mul]
theorem zS.vgN
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (H : btv (C := F.slice t)
      (U := ak9 S) (J := bfO)
      (a7Y S) (zS.bqX S))
    (Q : ℝ) (hQ : 0 < Q)
    (D : aO (M13.ado (F.metric t) Q hQ))
    (m : ℕ) (x : ak9 S) :
    D.aah m x.val =
      (Real.sqrt (Q * S.scale ^ 2))⁻¹ ^ (m + 2) *
        (H.rescaling.flow.connection 0).aah m x := by
  let G := H.rescaling.flow.metric 0
  let DG := H.rescaling.flow.connection 0
  let a := Q * S.scale ^ 2
  have ha : 0 < a := mul_pos hQ (sq_pos_of_pos S.iO)
  let DA := M13.aol DG a ha
  have hinv : ∀ y : ak9 S, y ∈ (univ : Set (ak9 S)) →
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : ak9 S → (F.slice t).carrier) y).IsInvertible := by
    intro y _
    rw [Poincare.Geometry.Manifold.ahV.a6g]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have d7 : ∀ y : ak9 S, y ∈ (univ : Set (ak9 S)) →
      ∀ v w : Qi (𝓡 3) y,
      (M13.ado G a ha).inner y v w =
        (M13.ado (F.metric t) Q hQ).inner y.val
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) y v)
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) y w) := by
    intro y _ v w
    rw [M13.bHZ, M13.bHZ]
    dsimp only [G]
    rw [zS.fOD S H]
    dsimp only [a]
    have hs : S.scale ≠ 0 := S.iO.ne'
    field_simp
  have hlocal := DA.ckG D isOpen_univ
    contMDiff_subtype_val.contMDiffOn hinv d7 m (mem_univ x)
  rw [← hlocal, oS4 G DG a ha m x,
    vgM ha m]
theorem vgO
    {a R K : ℝ} (ha : 0 < a) (aiA : a * R = 1) (hR : R ≤ K) :
    (Real.sqrt a)⁻¹ ≤ max K 1 := by
  have hsq : ((Real.sqrt a)⁻¹) ^ 2 = R := by
    rw [inv_pow, Real.sq_sqrt ha.le]
    exact inv_eq_of_mul_eq_one_right (by simpa only [mul_comm] using aiA)
  have hbound : ((Real.sqrt a)⁻¹) ^ 2 ≤ max K 1 :=
    (hsq ▸ hR).trans (le_max_left _ _)
  have hone : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  nlinarith [sq_nonneg ((Real.sqrt a)⁻¹ - max K 1)]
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
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
  (Q : ℝ) (hQ : 0 < Q) (tau : ℝ) (kB : 0 < tau)
  (ko : tau ≤ Q * S.scale ^ 2 / 4)
theorem zS.vg7
    (s : ℝ) (x : ak9 S) :
    ((zS.bye S H Q hQ tau kB ko).connection
      s).iQ x =
      ((zS.aRk S H).connection
        (s / (Q * S.scale ^ 2))).iQ x / (Q * S.scale ^ 2) := by
  have h := ((zS.fOI S H Q hQ).ctA s).bEU
      ((zS.aRk S H).connection
        (am6 (Q * S.scale ^ 2) 0 s))
      ((zS.fOI S H Q hQ).flow.connection s) x
  have htime : am6 (Q * S.scale ^ 2) 0 s = s / (Q * S.scale ^ 2) := by
    simp only [am6, zero_add]
  rw [htime] at h
  exact h
theorem zS.vg8
    (s : ℝ) (m : ℕ) (x : ak9 S) :
    ((zS.bye S H Q hQ tau kB ko).connection
      s).aah m x =
      (Real.sqrt (Q * S.scale ^ 2))⁻¹ ^ (m + 2) *
        ((zS.aRk S H).connection
          (s / (Q * S.scale ^ 2))).aah m x := by
  have h := vg9
    (zS.fOI S H Q hQ) s m x
  have htime : am6 (Q * S.scale ^ 2) 0 s = s / (Q * S.scale ^ 2) := by
    simp only [am6, zero_add]
  rw [htime] at h
  exact h
theorem vha
    (axL : bvE.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
          ∃ B : ℕ → ℝ, (∀ m, 0 < B m) ∧
            ∀ (F : uO.{u}) (t : ℝ)
              (S : zS F t epsilon)
              (H : btv (C := F.slice t)
                (U := ak9 S) (J := bfO)
                (a7Y S) (zS.bqX S))
              (Q : ℝ) (hQ : 0 < Q) (b : ℝ), 0 < b → b ≤ Q * S.scale ^ 2 →
              ∀ (tau : ℝ) (kB : 0 < tau)
                (ko : tau ≤ Q * S.scale ^ 2 / 4),
                let G := zS.bye S H Q hQ tau kB ko
                (∀ s ∈ Icc (-tau) 0, ∀ x : ak9 S,
                  (G.connection s).iQ x ≤ K / b) ∧
                ∀ m : ℕ, ∀ s ∈ Icc (-tau) 0, ∀ x : ak9 S,
                  x.val ∈ (F.metric t).ball S.center (S.scale * (epsilon⁻¹ / 16)) →
                    (G.connection s).aah m x ≤
                      (Real.sqrt b)⁻¹ ^ (m + 2) * B m := by
  obtain ⟨l8, aIk, ap3, K, hK, hsource⟩ :=
    oSU axL
  refine ⟨l8, aIk, ap3, K, hK, ?_⟩
  intro epsilon hepsilon cQ
  obtain ⟨B, hB, hbound⟩ := hsource epsilon hepsilon cQ
  refine ⟨B, hB, ?_⟩
  intro F t S H Q hQ b hb jG tau kB ko
  obtain ⟨kq, hderiv⟩ := hbound F t S H
  have ha := zS.ifA S Q hQ
  constructor
  · intro s hs x
    have aiw := zS.jCS S Q hQ ko hs
    have kF : s / (Q * S.scale ^ 2) ∈ Icc (-(1 / 2 : ℝ)) 0 :=
      ⟨by linarith [aiw.1], aiw.2⟩
    rw [zS.vg7]
    exact (div_le_div_of_nonneg_right (kq _ kF x) ha.le).trans
      (div_le_div_of_nonneg_left hK.le hb jG)
  · intro m s hs x hx
    have aiw := zS.jCS S Q hQ ko hs
    have hZ8 : epsilon < 1 / 2 :=
      lt_of_le_of_lt (cQ.trans ap3) (by norm_num)
    have hball : x ∈ ((zS.aRk S H).metric 0).ball
        (baF S) (epsilon⁻¹ / 16) := by
      rw [zS.vgj S H hZ8
        (by nlinarith [inv_pos.mpr hepsilon] : epsilon⁻¹ / 16 ≤ epsilon⁻¹ / 8)]
      exact hx
    have xg : (Real.sqrt (Q * S.scale ^ 2))⁻¹ ^ (m + 2) ≤
        (Real.sqrt b)⁻¹ ^ (m + 2) := by
      apply pow_le_pow_left₀ (by positivity)
      exact (inv_le_inv₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)).2
        (Real.sqrt_le_sqrt jG)
    rw [zS.vg8]
    exact (mul_le_mul_of_nonneg_left (hderiv m _ aiw x hball)
      (by positivity)).trans (mul_le_mul_of_nonneg_right xg (hB m).le)
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vFk
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z W : G.Horizontal x)
    {b c : ℝ} (hb : (Z, b) ∈ E.domain) (hc : c ∈ Ioo 0 b)
    (hmin : ajV (E.path Z b hb (hc.1.trans hc.2)))
    (hZ : (Z, c) ∈ E.domain) (hker : E.differential Z c hZ W = 0)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) {V : Set G.Point} (hV : IsOpen V)
    (hlift : Qj (gI n) (gI n) ∞ lift V)
    (hright : ∀ q ∈ V, (G.jN.cylinder j).tol9 (lift q) = q)
    (hcenter : E.gamma Z c ∈ V) :
    deriv (fun r : ℝ => deriv (fun s => (lift (E.gamma (Z + r • W) s)).2.val) c) 0 = 0 := by
  obtain ⟨U, hU, hzero, akt, ⟨D⟩⟩ :=
    o0o jo j5 E Z W hb hc j lift hV hlift hright hcenter
  let f := fun z : ℝ × ℝ => E.gamma (Z + z.2 • W) z.1
  let ξ := fun r : ℝ => deriv (fun s => (lift (f (s, r))).2.val) c
  let t₀ := (lift (f (c, 0))).1
  let q₀ := (lift (f (c, 0))).2
  let g := fun y => Proofs.M11.bTp (G.jN.metric j).metric q₀ (t₀.val, y)
  have o0p := (hlift _ hcenter).contMDiffAt (hV.mem_nhds hcenter)
  have vFl : ContMDiffAt (gI n) (gI n) ∞ lift
      (E.gamma (Z + (0 : ℝ) • W) c) := by
    simpa only [zero_smul, add_zero] using o0p
  have hξ : ContDiffAt ℝ ∞ ξ 0 :=
    (vFm E Z W hU akt hc hzero j lift vFl).2
  have ha0 := o0q E Z W hU hzero akt hc hZ hker j lift o0p
  have vFo := vFp v8 j5 E Z W hU akt hc
    j lift D hV hlift hright hcenter
  have hprefix : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ d : ℝ × Qa ℝ (Fin n),
      fderiv ℝ D.cue (r, (lift (f (c, r))).2.val) d =
        g (lift (f (c, r))).2.val (ξ r) d.2 := by
    filter_upwards [vFo] with r hr
    intro d
    exact (hr d).trans (dSa (G.jN.wA j)
      (G.jN.metric j).metric q₀ (lift (f (c, r))).2 t₀.val (ξ r) d.2).symm
  have hpos (v : Qa ℝ (Fin n)) (hv : v ≠ 0) : 0 < g q₀.val v v := by
    rw [show g q₀.val v v = ((G.jN.metric j).metric t₀.val).inner q₀ v v from
      dSa (G.jN.wA j)
        (G.jN.metric j).metric q₀ q₀ t₀.val v v]
    exact ((G.jN.metric j).metric t₀.val).pos q₀ v hv
  let m := E.path Z b hb (hc.1.trans hc.2)
  have heq : EqOn (fun t => f (Real.sqrt t, 0)) m.curve (Icc 0 (b ^ 2)) := by
    intro t ht
    simpa only [f, zero_smul, add_zero] using (E.cH8 Z b hb (hc.1.trans hc.2) t ht).symm
  exact D.vFq j5 hc m hmin heq
    (fun r _ => E.bfQ (Z + r • W))
    (by simp only [zero_smul, add_zero]) ξ g hξ (vFr j t₀ q₀) hpos ha0 hprefix
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x y : G.Point} {p : zH G T 0 τ x y}
private theorem jGC {q r : G.Point} (h : q = r)
    {v w : G.Horizontal q} {v' w' : G.Horizontal r}
    (hv : HEq v v') (hw : HEq w w') :
    G.e9.q8.inner q v w =
      G.e9.q8.inner r v' w' := by
  cases h
  cases hv
  cases hw
  rfl
theorem vKN
    (j5 : aaM.{u} n) (R : agU G p)
    (Q₁ Q₂ : cbg G R.curve (nU 0 τ))
    (hz₁ : Q₁.field 0 = 0) (hz₂ : Q₂.field 0 = 0) :
    Tendsto (fun s : ℝ => (s⁻¹) ^ 2 * G.e9.q8.inner (R.curve s)
        (Q₁.field s) (Q₂.field s)) (𝓝[>] (0 : ℝ))
      (𝓝 (G.e9.q8.inner (R.curve 0)
        (bjg Q₁ 0) (bjg Q₂ 0))) := by
  have hS : 0 < Real.sqrt τ := Real.sqrt_pos.mpr p.ad4
  have hC : nU 0 τ = Icc 0 (Real.sqrt τ) := by
    simp only [nU, Real.sqrt_zero]
  have h0C : (0 : ℝ) ∈ nU 0 τ := by
    rw [hC]
    exact ⟨le_rfl, hS.le⟩
  obtain ⟨b, N, β, hN, h0N, hβ, hrec, lB⟩ :=
    gz3 R h0C
  obtain ⟨l, d, hl, hld, hdS, hl0, h0d, cZx, _⟩ :=
    M08.eue hS le_rfl le_rfl hS.le hN
      (by simpa only [Icc_self, singleton_subset_iff] using h0N)
  have hlzero : l = 0 := le_antisymm hl0 hl
  subst l
  have hsub : Icc 0 d ⊆ nU 0 τ := by
    rw [hC]
    exact Icc_subset_Icc le_rfl hdS
  have hsub' : Icc 0 d ⊆ nU 0 τ ∩ N :=
    fun _ hr => ⟨hsub hr, cZx hr⟩
  have hβ' := hβ.mono hsub'
  have et8 := fun r hr => hrec r (hsub' hr)
  have cui := fun r hr => lB r (hsub' hr)
  have hR := R.smooth.mono R.adn
  obtain ⟨f, hf, hfQ⟩ := dR8 b hβ' et8 Q₁.field
    ((dR1 Q₁.extension hR).mono hsub)
  obtain ⟨g, hg, hgQ⟩ := dR8 b hβ' et8 Q₂.field
    ((dR1 Q₂.extension hR).mono hsub)
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  obtain ⟨F⟩ := cmy b v8
  obtain ⟨v, hv, b5s⟩ := o2u R v8 b F hld hsub
    hβ' et8 cui Q₁ hz₁ f hf hfQ
  obtain ⟨w, hw, d6i⟩ := o2u R v8 b F hld hsub
    hβ' et8 cui Q₂ hz₂ g hg hgQ
  let A := fun r => M08.ac9 F.flow T (β 0).2 (r, (β r).2.val)
  have htime (r : ℝ) (hr : r ∈ Icc 0 d) :
      T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← cui r hr]
    exact (β r).1.property
  have hpoint := contDiffOn_id.prodMk (dou b hβ')
  have hmap : MapsTo (fun r => (r, (β r).2.val)) (Icc 0 d)
      (Icc 0 d ×ˢ (extChartAt (𝓡 n) (β 0).2).target) := by
    intro r hr
    refine ⟨hr, ?_⟩
    have hsrc : (β r).2 ∈ (extChartAt (𝓡 n) (β 0).2).source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have he : extChartAt (𝓡 n) (β 0).2 (β r).2 = (β r).2.val := by
      rw [extChartAt_coe]
      rfl
    simpa only [he] using (extChartAt (𝓡 n) (β 0).2).map_source hsrc
  have hA : Qq ℝ ∞ A (Icc 0 d) :=
    (M08.btE F.flow T (β 0).2 htime).comp hpoint hmap
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hld.le⟩
  have a0q := (hA.continuousOn 0 h0).mono Ioc_subset_Icc_self
  change Tendsto A (𝓝[Ioc 0 d] (0 : ℝ)) (𝓝 (A 0)) at a0q
  rw [nhdsWithin_Ioc_eq_nhdsGT hld] at a0q
  have hpair (r : ℝ) (hr : r ∈ Icc 0 d) :
      G.e9.q8.inner (R.curve r) (Q₁.field r) (Q₂.field r) =
        A r (f r) (g r) :=
    (jGC (et8 r hr).symm (hfQ r hr) (hgQ r hr)).trans
      (eua b F T (β 0).2 (β r).2 r (β r).1
        (cui r hr).symm (f r) (g r)).symm
  have hvalue : G.e9.q8.inner (R.curve 0)
      (bjg Q₁ 0) (bjg Q₂ 0) = A 0 v w :=
    (jGC (et8 0 h0).symm hv hw).trans
      (eua b F T (β 0).2 (β 0).2 0 (β 0).1
        (cui 0 h0).symm v w).symm
  have hleft := (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto (A 0, v)
  have hright := (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto (A 0 v, w)
  have hlim := hright.comp ((hleft.comp (a0q.prodMk_nhds b5s)).prodMk_nhds d6i)
  rw [← hvalue] at hlim
  apply hlim.congr'
  filter_upwards [Ioc_mem_nhdsGT hld] with r hr
  rw [hpair r (Ioc_subset_Icc_self hr)]
  change A r (r⁻¹ • f r) (r⁻¹ • g r) = (r⁻¹) ^ 2 * A r (f r) (g r)
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qc (Qa ℝ (Fin n)) C] [Qd (𝓡 n) ∞ C]
  [T3Space C] [Qg C] [SecondCountableTopology C]
  [Qe C] [Qh C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {iE : ℝ}
  (t₀ : (G.oZ.interval K).Point) (c₀ : C)
  (D : ctB G C K e g F t₀.val iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
  (bPC : d8V G)
include D v8 bPC
theorem vKh
    (hL : an6 F t₀.val iE)
    (akk : aKl F t₀.val iE)
    (ko : Icc (t₀.val - iE) t₀.val ⊆ K.domain)
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    {τ : ℝ} (H : alT G t₀.val τ (e.tol9 (t₀, c₀)) E)
    (hmax : τ < iE) :
    m7 (G.slices (t₀.val - τ)).abN
      ({q | q.val ∈ range e.tol9} \ (H.ahe '' H.carrier)) = 0 := by
  obtain ⟨A⟩ := akk.euq c₀
  have hvalid : t₀.val - τ ∈ K.domain :=
    ko ⟨sub_le_sub_left hmax.le t₀.val, sub_le_self t₀.val H.ai5.le⟩
  let t : (G.oZ.interval K).Point := ⟨t₀.val - τ, hvalid⟩
  let S : Set (G.slices (t₀.val - τ)).Point :=
    {q | q.val ∈ range e.tol9} \ (H.ahe '' H.carrier)
  have hS : MeasurableSet S :=
    (dCF D v8 t).open_target.measurableSet.diff
      (d9f H).open_target.measurableSet
  have a1K : (fun q => q.val) '' S ⊆ range e.tol9 := by
    rintro q ⟨r, hr, rfl⟩
    exact hr.1
  change m7 (G.slices (t₀.val - τ)).abN S = 0
  rw [lxR D v8 t hS a1K]
  apply measure_mono_null (t := {q | (q, τ) ∉ A.cBb}) ?_
    (M10.jGh hL akk ko A H.ai5 hmax)
  rintro c ⟨q, ⟨r, hr, rfl⟩, rfl⟩ hreg
  exact hr.2 (vJ6 t₀ c₀ D v8 bPC
    E H A r hr.1 hreg)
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
  {T : ℝ} {x : G.Point}
theorem ltR (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hz : (Z, s) ∈ aFx G E) :
    azw G T 0 x (E.gamma Z s) = E.action Z s / (2 * s) := by
  have hs := fP2 E hz
  have akt := dRZ E hz
  obtain ⟨_, _, _, _, _, uj⟩ := ihY E hz
  unfold azw
  rw [E.clock Z s akt, sub_sub_cancel, ← uj, E.c0M Z s akt hs]
theorem vyP (E : acB G T x) {q : G.Point}
    (hq : q ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) :
    azw G T 0 x q =
      E.action (cua E q).1 (cua E q).2 /
        (2 * (cua E q).2) := by
  obtain ⟨hmem, heq⟩ := fP3 E hq
  exact (congrArg (azw G T 0 x) heq).symm.trans
    (ltR E (Z := (cua E q).1)
      (s := (cua E q).2) hmem)
theorem fPO
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) :
    Qj (gI n) (𝓘(ℝ, ℝ)) ∞ (azw G T 0 x)
      (range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qn (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have hinv : Qj (gI n) (𝓘(ℝ, G.Horizontal x × ℝ)) ∞
      (cua E)
      (range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) :=
    luq E
  have ha : Qj ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      (fun z => E.action z.1 z.2) (E.domain ∩ {z | 0 < z.2}) :=
    ih8 jo j5 E
  have hinv' : Qj (gI n)
      ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) ∞ (cua E)
      (range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hinv
  have hmap : MapsTo (cua E)
      (range (fun z : aFx G E => E.gamma z.1.1 z.1.2))
      (E.domain ∩ {z | 0 < z.2}) := by
    intro q hq
    have hz := (fP3 E hq).1
    exact ⟨dRZ E hz, fP2 E hz⟩
  have afT := ha.comp hinv' hmap
  have htime := (ContinuousLinearMap.snd ℝ (G.Horizontal x) ℝ).contMDiff.comp_contMDiffOn hinv
  have hnorm := afT.div₀ ((contMDiffOn_const (c := (2 : ℝ))).mul htime)
    (fun q hq => mul_ne_zero (by norm_num) (fP2 E
      (fP3 E hq).1).ne')
  exact hnorm.congr (fun q hq => vyP E hq)
theorem ih0
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {t : ℝ} (q : (G.slices t).Point)
    (hq : q.val ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) :
    ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun r : (G.slices t).Point => azw G T 0 x r.val) q := by
  have h := ((fPO jo j5 E) q.val hq).contMDiffAt
    ((eQw E).mem_nhds hq)
  have hi : ContMDiff (𝓡 n) (gI n) ∞
      (fun r : (G.slices t).Point => r.val) := (G.slices t).aBh
  exact h.comp q hi.contMDiffAt
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (v8 : ao8.{0} n)
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
noncomputable def ijC (jo : kD.{0})
    {T : ℝ} {x : G.Point} (E : acB G T x) :
    acB (atR j5 acC G Q hQ a)
      (afw Q a T) x :=
  o0Z jo j5 (by
    change afw Q a (G.e9.rW x) = afw Q a T
    rw [E.a0H])
include v8 in
theorem lxb {T : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z : G.Horizontal x) (s : ℝ) :
    (Z, s) ∈ E.domain ↔
      (aX8 G.e9 Q hQ a x Z, Real.sqrt Q * s) ∈ E'.domain := by
  have hroot := Real.sqrt_pos.mpr hQ
  rcases lt_trichotomy s 0 with hneg | hzero | hpos
  · constructor
    · intro hs
      have hnonneg := (E.cII hs).1
      exact False.elim (not_le.mpr hneg hnonneg)
    · intro hs
      have hnonneg := (E'.cII hs).1
      exact False.elim (not_le.mpr (mul_neg_of_pos_of_neg hroot hneg) hnonneg)
  · subst s
    simp only [mul_zero]
    exact iff_of_true (E.bkW Z) (E'.bkW _)
  · have hpos' := mul_pos hroot hpos
    have hsq : (Real.sqrt Q * s) ^ 2 = Q * s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ.le]
    constructor
    · intro hs
      obtain ⟨y, ⟨P⟩⟩ := (E.dnr Z s hpos).mp hs
      apply (E'.dnr _ _ hpos').mpr
      refine ⟨y, ?_⟩
      rw [hsq]
      exact o06 v8 j5 acC G Q hQ a P
    · intro hs
      obtain ⟨y, hP⟩ := (E'.dnr _ _ hpos').mp hs
      rw [hsq] at hP
      obtain ⟨P⟩ := hP
      exact (E.dnr Z s hpos).mpr
        ⟨y, vHo v8 j5 acC G Q hQ a P⟩
include v8 in
theorem eQ1 {T : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z : G.Horizontal x) (s : ℝ) (hs : (Z, s) ∈ E.domain) :
    E'.gamma (aX8 G.e9 Q hQ a x Z) (Real.sqrt Q * s) =
      E.gamma Z s := by
  rcases eq_or_lt_of_le (E.cII hs).1 with hzero | hpos
  · change 0 = s at hzero
    subst s
    rw [mul_zero, E'.bfQ, E.bfQ]
  · have hpos' := mul_pos (Real.sqrt_pos.mpr hQ) hpos
    have hsq : (Real.sqrt Q * s) ^ 2 = Q * s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ.le]
    have ht : Nonempty (aIj (atR j5 acC G Q hQ a)
        (afw Q a T) ((Real.sqrt Q * s) ^ 2) x (E.gamma Z s)
        (aX8 G.e9 Q hQ a x Z)) := by
      rw [hsq]
      exact o06 v8 j5 acC G Q hQ a
        (cIP E Z s hs hpos)
    obtain ⟨P⟩ := ht
    have heq := E'.gzA
      (aX8 G.e9 Q hQ a x Z) (Real.sqrt Q * s) hpos' (E.gamma Z s) P
      ⟨(sq_pos_of_pos hpos').le, le_rfl⟩
    rw [P.path.aQy] at heq
    dsimp only at heq
    erw [Real.sqrt_sq hpos'.le] at heq
    exact heq.symm
include v8 in
theorem o07 {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z : G.Horizontal x)
    (hs : (Z, Real.sqrt τ) ∈ E.domain) {r : ℝ} (hr : r ∈ Icc 0 τ) :
    E'.gamma (aX8 G.e9 Q hQ a x Z) (Real.sqrt (Q * r)) =
      E.gamma Z (Real.sqrt r) := by
  have akt := (E.bIZ Z).out (E.bkW Z) hs
    ⟨Real.sqrt_nonneg r, Real.sqrt_le_sqrt hr.2⟩
  simpa only [Real.sqrt_mul hQ.le] using
    eQ1 v8 j5 acC G Q hQ a E E' Z (Real.sqrt r) akt
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter TopologicalSpace PoincareMT
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
theorem wrZ
    {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    {γ : ℝ → Qa ℝ (Fin n)} {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (d7 : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
      g.edist (γ s) (γ t) = ENNReal.ofReal (c * |s - t|)) :
    g.cV (γ 0) (deriv γ 0) = c := by
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η := fun t => γ (δ * t)
  have htime (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : δ * t ∈ Ioo (-ε) ε := by
    dsimp [δ]
    constructor <;> nlinarith [ht.1, ht.2]
  have jMf (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 2)
      (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
      g.edist (η s) (η t) = ENNReal.ofReal ((δ * c) * |s - t|) := by
    rw [d7 _ (htime s hs) _ (htime t ht)]
    congr 1
    rw [← mul_sub, abs_mul, abs_of_pos hδ]
    ring
  have ow : g.og η (Ioo (-1 : ℝ) (1 + 1)) := by
    norm_num
    exact (g.erI
      (mul_nonneg hδ.le hc) jMf).1
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hsmooth := (g.erI hc d7).2
  have hdiff : DifferentiableAt ℝ γ 0 :=
    (contMDiffAt_iff_contDiffAt.mp (hsmooth.contMDiffAt (isOpen_Ioo.mem_nhds hzero))).differentiableAt
      (by simp)
  have hderiv : Qm η (δ • deriv γ 0) 0 := by
    have hd : HasDerivAt γ (deriv γ 0) (δ * 0) := by simpa only [mul_zero] using hdiff.hasDerivAt
    convert! hd.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul δ) using 1
    simp only [mul_one]
  have hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist (η 0) (η 1) := by
    intro s hs t ht
    rw [jMf _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      jMf 0 (by norm_num) 1 (by norm_num)]
    norm_num only [zero_sub, abs_neg, abs_one, mul_one]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
  have wr0 : Qm (fun t => extChartAt (𝓡 n) (η 0) (η t))
      (δ • deriv γ 0) 0 := by simpa using hderiv
  have hs := ow.bxn zero_lt_one rfl wr0 hmin
  rw [jMf 0 (by norm_num) 1 (by norm_num)] at hs
  have hs' := congrArg ENNReal.toReal hs
  norm_num only [zero_sub, abs_neg, abs_one, mul_one] at hs'
  rw [ENNReal.toReal_ofReal (show 0 ≤ g.cV (η 0) (δ • deriv γ 0) from Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg hδ.le hc)] at hs'
  have hnorm : g.cV (η 0) (δ • deriv γ 0) =
      δ * g.cV (γ 0) (deriv γ 0) := by
    change g.cV (γ (δ * 0)) (δ • deriv γ 0) = _
    simp only [cV, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
    erw [mul_zero]
  rw [hnorm] at hs'
  exact mul_left_cancel₀ hδ.ne' hs'
end PoincareMT.RiemannianMetric
namespace Poincare.air.alU.ar7
variable {X : Type*} [MetricSpace X] {p : X} {mK : ap7 p} {n : ℕ}
def bAS (d : ar7 mK n) (x : avh n)
    (t : ℝ) : avh n :=
  d.ajB.symm (aGL mK (Real.toNNReal (1 + t)) (d.ajB x))
theorem io9 (d : ar7 mK n)
    {x : avh n} (hx : x ∈ d.ajB.source) : d.bAS x 0 = x := by
  simp only [bAS, add_zero, Real.toNNReal_one, c2g]
  exact d.ajB.left_inv hx
theorem wr1 (d : ar7 mK n)
    {x : avh n} (hx : x ∈ d.ajB.source) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ t ∈ Ioo (-ε) ε, d.bAS x t ∈ d.ajB.source) ∧
      d.metric.og (d.bAS x) (Ioo (-ε) ε) ∧
      Qj 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ (d.bAS x) (Ioo (-ε) ε) ∧
      (∀ t ∈ Ioo (-ε) ε, d.potential (d.bAS x t) = (1 + t) ^ 2 * d.potential x) ∧
      (∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε,
        d.metric.edist (d.bAS x s) (d.bAS x t) =
          ENNReal.ofReal ((alk mK (d.ajB x) : ℝ) * |s - t|)) := by
  have hcont : Continuous (fun t : ℝ =>
      aGL mK (Real.toNNReal (1 + t)) (d.ajB x)) :=
    (gDQ mK).comp
      ((continuous_real_toNNReal.comp (continuous_const.add continuous_id)).prodMk continuous_const)
  have iJ : ∀ᶠ t : ℝ in 𝓝 0,
      aGL mK (Real.toNNReal (1 + t)) (d.ajB x) ∈
        d.ajB.target := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa only [add_zero, Real.toNNReal_one, c2g] using
      d.ajB.open_target.mem_nhds (d.ajB.map_source hx)
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp iJ
  let ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have aHu : ε ≤ 1 / 2 := min_le_right _ _
  have htarget (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      aGL mK (Real.toNNReal (1 + t)) (d.ajB x) ∈
        d.ajB.target := by
    apply bxD
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hεδ : ε ≤ δ := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hpos (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : 0 ≤ 1 + t := by linarith [ht.1]
  have hsource (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : d.bAS x t ∈ d.ajB.source :=
    d.ajB.map_target (htarget t ht)
  have hvalue (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      d.ajB (d.bAS x t) =
        aGL mK (Real.toNNReal (1 + t)) (d.ajB x) :=
    d.ajB.right_inv (htarget t ht)
  have d7 (s : ℝ) (hs : s ∈ Ioo (-ε) ε) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      d.metric.edist (d.bAS x s) (d.bAS x t) =
        ENNReal.ofReal ((alk mK (d.ajB x) : ℝ) * |s - t|) := by
    rw [← ENNReal.ofReal_toReal (d.metric.edist_ne_top _ _),
      ← d.distance _ (hsource s hs) _ (hsource t ht), hvalue s hs, hvalue t ht,
      lIb, Real.coe_toNNReal _ (hpos s hs),
      Real.coe_toNNReal _ (hpos t ht), add_sub_add_left_eq_sub, mul_comm]
  obtain ⟨ow, hsmooth⟩ := d.metric.erI
    (alk mK (d.ajB x)).coe_nonneg d7
  refine ⟨ε, hε, aHu, hsource, ow, hsmooth, ?_, d7⟩
  intro t ht
  rw [← d.radial _ (hsource t ht), hvalue t ht, eaC,
    NNReal.coe_mul, Real.coe_toNNReal _ (hpos t ht), mul_pow, ← d.radial x hx]
  ring
theorem pjt (d : ar7 mK n)
    {x : avh n} (hx : x ∈ d.ajB.source) :
    Qm (d.bAS x) (d.connection.gradient d.potential x) 0 := by
  obtain ⟨ε, hε, _, _, _, hsmooth, aoS, d7⟩ := d.wr1 hx
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hdiff : DifferentiableAt ℝ (d.bAS x) 0 :=
    (contMDiffAt_iff_contDiffAt.mp (hsmooth.contMDiffAt (isOpen_Ioo.mem_nhds hzero))).differentiableAt
      (by simp)
  let v := deriv (d.bAS x) 0
  have oM : d.metric.cV x v =
      (alk mK (d.ajB x) : ℝ) := by
    have hh := d.metric.wrZ hε
      (alk mK (d.ajB x)).coe_nonneg d7
    rw [d.io9 hx] at hh
    exact hh
  have hself : d.metric.inner x v v = 2 * d.potential x := by
    have hnonneg : 0 ≤ d.metric.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (d.metric.pos x v hv).le
    have hh := congrArg (fun a : ℝ => a ^ 2) oM
    rw [RiemannianMetric.cV, Real.sq_sqrt hnonneg] at hh
    have hr := d.radial x hx
    linarith
  have heq : (fun t => d.potential (d.bAS x t)) =ᶠ[𝓝 0]
      fun t => (1 + t) ^ 2 * d.potential x := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with t ht
    exact aoS t ht
  have baf : Qm (fun t : ℝ => (1 + t) ^ 2 * d.potential x)
      (2 * d.potential x) 0 := by
    convert! ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (d.potential x)) using 1
    norm_num
  have hderiv : Qm (fun t => d.potential (d.bAS x t))
      (2 * d.potential x) 0 := baf.congr_of_eventuallyEq heq
  have hf : Qr d.potential (fderiv ℝ d.potential x) (d.bAS x 0) := by
    rw [d.io9 hx]
    exact ((contMDiffAt_iff_contDiffAt.mp (d.smooth x)).differentiableAt (by simp)).hasFDerivAt
  have mD : d.metric.inner x (d.connection.gradient d.potential x) v = 2 * d.potential x := by
    rw [d.connection.aha]
    simp only [mvfderiv, mfderiv_eq_fderiv]
    exact (hf.comp_hasDerivAt 0 hdiff.hasDerivAt).unique hderiv
  have oR : d.metric.inner x (d.connection.gradient d.potential x)
      (d.connection.gradient d.potential x) = 2 * d.potential x := d.fTK x hx
  have hv : v = d.connection.gradient d.potential x := by
    change TangentSpace (𝓡 (n + 1)) x at v
    by_contra hne
    have hpos := d.metric.pos x (v - d.connection.gradient d.potential x) (sub_ne_zero.mpr hne)
    simp only [map_sub, sub_apply] at hpos
    rw [d.metric.symm x v (d.connection.gradient d.potential x), mD, hself, oR] at hpos
    linarith
  rw [← hv]
  exact hdiff.hasDerivAt
end Poincare.air.alU.ar7
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter TopologicalSpace PoincareMT Manifold IsManifold
open scoped Manifold ContDiff Topology NNReal
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} (hc : ap7 p)
def pjZ : Opens (AsymptoticCone p hc) :=
  ⟨{a | 0 < alk hc a},
    isOpen_lt continuous_const (fkJ hc).continuous⟩
theorem ws5
    (hu : Nonempty (at4 p hc)) : Nonempty (aLt p hc) := by
  obtain ⟨a⟩ := hu
  exact ⟨⟨a.1, by rw [a.property]; exact zero_lt_one⟩⟩
variable {hc} {n : ℕ}
namespace ar7
theorem pj0 (d : ar7 hc n)
    {a : AsymptoticCone p hc} (ha : a ∈ d.ajB.target) :
    0 < alk hc a := by
  have hr := d.radial _ (d.ajB.map_target ha)
  rw [d.ajB.right_inv ha] at hr
  have hf := d.positive _ (d.ajB.map_target ha)
  have hnonneg := (alk hc a).coe_nonneg
  exact_mod_cast (show 0 < (alk hc a : ℝ) by nlinarith)
def a74 (d : ar7 hc n)
    (hne : Nonempty (aLt p hc)) :
    Qk (aLt p hc) (avh n) :=
  d.ajB.symm.subtypeRestr (s := pjZ hc) hne
@[simp] theorem pjY (d : ar7 hc n)
    (hne : Nonempty (aLt p hc)) :
    (d.a74 hne).source = {a | a.1 ∈ d.ajB.target} := by
  simp only [a74, OpenPartialHomeomorph.subtypeRestr_source,
    OpenPartialHomeomorph.symm_source]
  rfl
@[simp] theorem eSP (d : ar7 hc n)
    (hne : Nonempty (aLt p hc)) :
    (d.a74 hne).target = d.ajB.source := by
  apply subset_antisymm
  · exact d.ajB.symm.subtypeRestr_target_subset hne
  · intro x hx
    let a : aLt p hc :=
      ⟨d.ajB x, d.pj0 (d.ajB.map_source hx)⟩
    have h := d.ajB.symm.map_subtype_source (s := pjZ hc) hne
      (x := a) (d.ajB.map_source hx)
    simpa only [a, d.ajB.left_inv hx, a74] using h
theorem ipa (d : ar7 hc n)
    (hne : Nonempty (aLt p hc)) {x : avh n}
    (hx : x ∈ (d.a74 hne).target) :
    ((d.a74 hne).symm x).1 = d.ajB x :=
  d.ajB.symm.subtypeRestr_symm_apply hne hx
theorem jMo (d : ar7 hc n)
    (hne : Nonempty (aLt p hc))
    {x y : avh n} (hx : x ∈ (d.a74 hne).target)
    (hy : y ∈ (d.a74 hne).target) :
    dist ((d.a74 hne).symm x) ((d.a74 hne).symm y) =
      (d.metric.edist x y).toReal := by
  change dist (((d.a74 hne).symm x).1) (((d.a74 hne).symm y).1) = _
  rw [d.ipa hne hx, d.ipa hne hy]
  exact d.distance x (d.eSP hne ▸ hx) y (d.eSP hne ▸ hy)
theorem ws6 (d e : ar7 hc n)
    (hne : Nonempty (aLt p hc)) :
    Qq ℝ ∞ ((d.a74 hne).symm.trans (e.a74 hne))
      ((d.a74 hne).symm.trans (e.a74 hne)).source :=
  d.metric.pjV e.metric
    (d.a74 hne).symm (e.a74 hne).symm
    (fun _ hx _ hy => d.jMo hne hx hy)
    (fun _ hx _ hy => e.jMo hne hx hy)
end ar7
variable (hc) (n : ℕ) (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
include hcover in
theorem iph (a : aLt p hc) :
    ∃ d : ar7 hc n, a ∈ (d.a74 hne).source := by
  obtain ⟨d, x, _, _, ha⟩ := lIi hc hcover a
  exact ⟨d.dilate (alk hc a.1) a.property, by simpa using ha⟩
@[instance_reducible] def a6R :
    Qc (avh n) (aLt p hc) where
  atlas := {C | ∃ d : ar7 hc n, C = d.a74 hne}
  chartAt a := (iph hc n hne hcover a).choose.a74 hne
  mem_chart_source a := (iph hc n hne hcover a).choose_spec
  chart_mem_atlas _ := ⟨_, rfl⟩
theorem baU :
    letI := a6R hc n hne hcover
    IsManifold (𝓡 (n + 1)) ∞ (aLt p hc) := by
  let := a6R hc n hne hcover
  apply isManifold_of_contDiffOn (𝓡 (n + 1)) ∞ (aLt p hc)
  intro C C' hC hC'
  obtain ⟨d, rfl⟩ := hC
  obtain ⟨e, rfl⟩ := hC'
  simpa using d.ws6 e hne
namespace ar7
variable {hc n}
def bmY (d : ar7 hc n) : d.source → aLt p hc :=
  fun x => ⟨d.ajB x, d.pj0 (d.ajB.map_source x.property)⟩
theorem ipb (d : ar7 hc n) (x : d.source) :
    d.bmY x = (d.a74 hne).symm x := by
  apply Subtype.ext
  exact (d.ipa hne (by rw [d.eSP]; exact x.property)).symm
theorem lIs (d : ar7 hc n) :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ d.bmY := by
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  have hmax : d.a74 hne ∈ maximalAtlas (𝓡 (n + 1)) ∞ (aLt p hc) :=
    subset_maximalAtlas ⟨d, rfl⟩
  let C : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1))
      (aLt p hc) (avh n) ∞ := {
    toPartialEquiv := (d.a74 hne).toPartialEquiv
    open_source := (d.a74 hne).open_source
    open_target := (d.a74 hne).open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hmax
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hmax }
  intro x
  have hx : (x : avh n) ∈ C.target := by
    change (x : avh n) ∈ (d.a74 hne).target
    rw [d.eSP]
    exact x.property
  have hcomp := (Poincare.auM (𝓡 (n + 1)) d.source x).comp
    (𝓡 (n + 1)) (aLt p hc)
    (C.symm.isLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ hx)
  convert! hcomp using 1
  funext y
  exact d.ipb hne y
end ar7
end Poincare.air.alU
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter TopologicalSpace PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} {mK : ap7 p} {n : ℕ}
def ar7.eSQ (d : ar7 mK n) :
    RiemannianMetric n d.Level :=
  d.metric.arI d.smooth d.source d.regular (1 / 2)
theorem pjD
    (hcover : ∀ x : at4 p mK,
      ∃ (d : ar7 mK n) (z : d.Level),
        (d.aRo z).1 = x) :
    letI := aZX mK n hcover
    letI := a4t mK n hcover
    ∃! gL : RiemannianMetric n (at4 p mK),
      ∀ (d : ar7 mK n) (z : d.Level)
        (v w : TangentSpace (𝓡 n) z),
        d.eSQ.inner z v w = gL.inner (d.aRo z).1
          (mfderiv (𝓡 n) (𝓡 n) (fun y : d.Level => (d.aRo y).1) z v)
          (mfderiv (𝓡 n) (𝓡 n) (fun y : d.Level => (d.aRo y).1) z w) := by
  let := aZX mK n hcover
  let := a4t mK n hcover
  let q := fun (d : ar7 mK n) (z : d.Level) =>
    (d.aRo z).1
  have hq (d : ar7 mK n) :
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q d) :=
    d.gDR mK n hcover
  apply Poincare.Gluing.eoe
    (fun d : ar7 mK n => d.eSQ) q hq hcover
  intro d e z z' hzz a b a' b' ha hb
  let T := d.dDQ e z z'
  have hz : z ∈ T.source := by
    refine ⟨by simp, ?_⟩
    change d.cm3 z z ∈ (e.cm3 z').target
    rw [d.wsq, show (d.aRo z).1 = (e.aRo z').1 from hzz]
    exact (e.cm3 z').map_source (by simp)
  have hTz : T z = z' := by
    change (e.cm3 z').symm (d.cm3 z z) = z'
    rw [show d.cm3 z z = e.cm3 z' z' from hzz]
    exact (e.cm3 z').left_inv (by simp)
  have iJ : q e ∘ T =ᶠ[𝓝 z] q d := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    apply Subtype.ext
    exact d.lIj e z z' hy
  have hdt : MDifferentiableAt (𝓡 n) (𝓡 n) T z :=
    ((d.pjE e z z').contMDiffAt (T.open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hderiv : (mfderiv (𝓡 n) (𝓡 n) (q e) (T z)).comp
      (mfderiv (𝓡 n) (𝓡 n) T z) = mfderiv (𝓡 n) (𝓡 n) (q d) z := by
    rw [← mfderiv_comp z ((hq e).mdifferentiable (by simp) _) hdt]
    exact iJ.mfderiv_eq
  let L := (hq e).mfderivToContinuousLinearEquiv (by simp) z'
  have hda : mfderiv (𝓡 n) (𝓡 n) T z a = a' := by
    apply L.injective
    have hh := congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) => A a) hderiv
    rw [hTz] at hh
    exact hh.trans ha
  have hdb : mfderiv (𝓡 n) (𝓡 n) T z b = b' := by
    apply L.injective
    have hh := congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) => A b) hderiv
    rw [hTz] at hh
    exact hh.trans hb
  have hm := d.wsr e z z' hz a b
  change e.eSQ.inner (T z)
    (mfderiv (𝓡 n) (𝓡 n) T z a) (mfderiv (𝓡 n) (𝓡 n) T z b) =
      d.eSQ.inner z a b at hm
  rw [hda, hdb, hTz] at hm
  exact hm.symm
def btO
    (hcover : ∀ x : at4 p mK,
      ∃ (d : ar7 mK n) (z : d.Level),
        (d.aRo z).1 = x) :
    letI := aZX mK n hcover
    letI := a4t mK n hcover
    RiemannianMetric n (at4 p mK) :=
  (pjD hcover).exists.choose
theorem lIh
    (hcover : ∀ x : at4 p mK,
      ∃ (d : ar7 mK n) (z : d.Level),
        (d.aRo z).1 = x) :
    letI := aZX mK n hcover
    letI := a4t mK n hcover
    ∀ (d : ar7 mK n) (z : d.Level)
      (v w : TangentSpace (𝓡 n) z),
      d.eSQ.inner z v w = (btO hcover).inner (d.aRo z).1
        (mfderiv (𝓡 n) (𝓡 n) (fun y : d.Level => (d.aRo y).1) z v)
        (mfderiv (𝓡 n) (𝓡 n) (fun y : d.Level => (d.aRo y).1) z w) :=
  (pjD hcover).exists.choose_spec
end Poincare.air.alU
universe u
namespace PoincareMT.bY
open Poincare.air.alU
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
open Set Filter PoincareMT Poincare.Gluing Poincare.air.alU
open scoped Manifold ContDiff Topology ENNReal
universe u
private theorem wwI
    {n : ℕ} {X : Type*} [MetricSpace X]
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (ads : ∀ x, g.edist 0 x = ENNReal.ofReal ‖x‖)
    (e : RiemannianMetric.aWB g r → X) (he : Isometry e)
    (hcover : Metric.ball (e ⟨0, Metric.mem_closedBall_self (hρ.le.trans hρr)⟩) r ⊆
      range e) :
    let e' : RiemannianMetric.aWB g ρ → X := fun x =>
      e ⟨x.val, Metric.closedBall_subset_closedBall hρr x.property⟩
    Metric.ball (e' ⟨0, Metric.mem_closedBall_self hρ.le⟩) ρ ⊆ range e' := by
  intro e' z hz
  obtain ⟨y, hy⟩ := hcover (Metric.ball_subset_ball hρr hz)
  have hdist : dist (e ⟨0, Metric.mem_closedBall_self (hρ.le.trans hρr)⟩) (e y) < ρ := by
    rw [hy, dist_comm]
    exact hz
  rw [he.dist_eq, RiemannianMetric.aWB.dist_eq, ads,
    ENNReal.toReal_ofReal (norm_nonneg _)] at hdist
  refine ⟨⟨y.val, ?_⟩, hy⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hdist.le
theorem PoincareMT.bY.wvw
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    letI := (F.metric t₀).toMetricSpace
    let hsec : (F.connection t₀).ahW := fun x v w =>
      (F.connection t₀).aLF
        x (yZ t₀ ht₀ x) v w
    let hc := (F.metric t₀).a4u
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (h : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : ∀ j, aO (h j)),
      (∀ j (x v : EuclideanSpace ℝ (Fin n)), ‖v‖ / 2 ≤ (h j).cV x v ∧
        (h j).cV x v ≤ 3 * ‖v‖ / 2) ∧
      (∀ j x, x ∈ Metric.ball 0 r → (D j).iQ x = 0) ∧
      let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
      let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
      letI : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self hr⟩⟩
      ∃ O : avO (fun i => Piece U i),
      letI := atE U hU O
      (by exact IsManifold (𝓡 n) ∞ (Quotient O.setoid) ∧
      ∃ f : Quotient O.setoid → AsymptoticCone p hc,
        Topology.IsOpenEmbedding f ∧
        (∀ z, 0 < alk hc (f z)) ∧
        (∀ j (x y : Piece U j), dist (f (O.include j x)) (f (O.include j y)) =
          ((h j).edist x y).toReal) ∧
        {a : AsymptoticCone p hc | alk hc a = 1} ⊆ range f ∧
        IsCompact (f ⁻¹' {a : AsymptoticCone p hc | alk hc a = 1}) ∧
        ∃ V : Set (Quotient O.setoid), IsOpen V ∧ IsCompact (closure V) ∧
          f ⁻¹' {a : AsymptoticCone p hc | alk hc a = 1} ⊆ V ∧
        ∃ A : ℕ → Quotient O.setoid → M,
          (∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun x : V => A k x) ∧
            IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (A k) V) ∧
          let Q := fun k : ℕ => ((σ k : ℝ) + 1)⁻¹ ^ 2
          let hQ : ∀ k, 0 < Q k := fun k => by dsimp [Q]; positivity
          let G := fun k => F.aCg (Q k) (hQ k) t₀ ht₀
          (∀ z ∈ V, ∃ j, ∃ W : Set (Piece U j), IsOpen W ∧
            z ∈ O.include j '' W ∧ O.include j '' W ⊆ V ∧
            ∀ m C, IsCompact C → C ⊆ Subtype.val '' W → TendstoUniformlyOn
              (fun k (w : ℝ × EuclideanSpace ℝ (Fin n)) => iteratedFDeriv ℝ m
                (((G k).metric w.1).c7
                  (adN.aeT U hU (A k ∘ O.include j))) w.2)
              (fun w => iteratedFDeriv ℝ m (h j).jd w.2) atTop
              (Icc (-1) 0 ×ˢ C)) ∧
          (∀ C : Set (Quotient O.setoid), IsCompact C → C ⊆ V →
            TendstoUniformlyOn (fun k z => (((G k).metric 0).edist p (A k z)).toReal)
              (fun z => (alk hc (f z) : ℝ)) atTop C) ∧
          (∀ W : Set (Quotient O.setoid), IsOpen W → W ⊆ V →
            f ⁻¹' {a : AsymptoticCone p hc | alk hc a = 1} ⊆ W →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
              {x : M | |(((G k).metric 0).edist p x).toReal - 1| ≤ δ} ⊆ A k '' W) ∧
          ∀ C : Set (Quotient O.setoid), IsCompact C → C ⊆ V →
            TendstoUniformlyOn
              (fun k (z : Quotient O.setoid × Quotient O.setoid) =>
                (((G k).metric 0).edist (A k z.1) (A k z.2)).toReal)
              (fun z => dist (f z.1) (f z.2)) atTop (C ×ˢ C)) := by
  classical
  let := (F.metric t₀).toMetricSpace
  let := (F.metric t₀).a0j (hcomplete t₀ ht₀)
  let hsec : (F.connection t₀).ahW := fun x v w =>
    (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  let hc := (F.metric t₀).a4u
    (F.connection t₀) (hcomplete t₀ ht₀) hsec p
  obtain ⟨η, _, lIY, evJ, _, S, hS, cAS, σ, hσ, Φ, abp, _,
    h, D, r, hr, hrS, aBS, _, ahv, afr, qO, hflat, _, aEm,
    d, hd, _, T, _, _, _, _, _, _, _, e₀, he₀, lIZ, plc, wwJ, wwK⟩ :=
    F.wwL hC hcomplete yZ
      hK hbound hκ ark hn t₀ ht₀ p hzero
  obtain ⟨b, hb, _, _, aEm⟩ := aEm
  let Q := fun k : ℕ => ((σ k : ℝ) + 1)⁻¹ ^ 2
  have hQ : ∀ k, 0 < Q k := fun k => by dsimp [Q]; positivity
  let G := fun k => F.aCg (Q k) (hQ k) t₀ ht₀
  let ρ := min r b / 40
  have jnq : min r b ≤ r := min_le_left _ _
  have ae7l : min r b ≤ b := min_le_right _ _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρr : ρ ≤ r / 40 := by dsimp [ρ]; linarith
  have hρS : 3 * (ρ / 4) ≤ S := by dsimp [ρ]; linarith
  let e : ∀ j, RiemannianMetric.aWB (h j) ρ → AsymptoticCone p hc :=
    fun j x => e₀ j ⟨x.val, Metric.closedBall_subset_closedBall hρr x.property⟩
  have he : ∀ j, Isometry (e j) := by
    intro j
    apply Isometry.of_dist_eq
    intro x y
    exact (he₀ j).dist_eq _ _
  have bEB : ∀ j, e j ⟨0, Metric.mem_closedBall_self hρ.le⟩ =
      aZY hc (1, η j) := by
    intro j
    exact plc j
  have hcover : ∀ j, Metric.ball (e j ⟨0, Metric.mem_closedBall_self hρ.le⟩) ρ ⊆
      range (e j) := by
    intro j
    apply wwI (h j) hρ hρr
      ((h j).s0a (afr j)) (e₀ j) (he₀ j)
    rw [plc]
    exact wwJ j
  let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ / 4)
  let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self (by positivity)⟩⟩
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ / 4) ⊆
      Metric.ball 0 (r / 20) := Metric.ball_subset_ball (by dsimp [ρ]; linarith)
  let ι := Set.inclusion hsub
  have hι : Continuous ι := continuous_inclusion hsub
  let d' : ∀ i j, C(Piece U i × Piece U j, ℝ) := fun i j =>
    (d i j).comp ⟨fun z => (ι z.1, ι z.2), (hι.comp continuous_fst).prodMk (hι.comp continuous_snd)⟩
  let : ∀ k, MetricSpace M := fun k => ((G k).metric 0).toMetricSpace
  have hd' : ∀ i j, TendstoLocallyUniformly
      (fun k (z : Piece U i × Piece U j) =>
        (((G k).metric 0).edist (Φ k i z.1) (Φ k j z.2)).toReal) (d' i j) atTop := by
    intro i j
    exact (hd i j).comp (fun z : Piece U i × Piece U j => (ι z.1, ι z.2))
      ((hι.comp continuous_fst).prodMk (hι.comp continuous_snd))
  have hsource (k j : ℕ) : (Φ k j).source = Metric.ball 0 S := (abp k j).1
  have htarget (k j : ℕ) : (Φ k j).target =
      ((G k).metric 0).ball (ai6 (η j) ((σ k : ℝ) + 1)) S := (abp k j).2.1
  have ads (k j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 S) :
      ((G k).metric 0).edist (ai6 (η j) ((σ k : ℝ) + 1)) (Φ k j x) =
        ENNReal.ofReal ‖x‖ := (abp k j).2.2.2 x hx
  have plf : ∀ k j, ∀ x ∈ Metric.ball 0 (3 * (ρ / 4)), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ((G k).metric 0).c7 (Φ k j) x v v ∧
      ((G k).metric 0).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2 := by
    intro k j x hx v
    exact aBS k j x ((Metric.ball_subset_ball (by dsimp [ρ]; linarith :
      3 * (ρ / 4) ≤ 2 * r)).trans Metric.ball_subset_closedBall hx) v
  have wwM : ∀ j m C, IsCompact C → C ⊆ Metric.ball 0 (ρ / 4) → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k j)))
      (iteratedFDeriv ℝ m (h j).jd) atTop C := by
    intro j m C hC hCU
    exact qO j m C hC (hCU.trans
      ((Metric.ball_subset_ball (by dsimp [ρ]; linarith : ρ / 4 ≤ r)).trans Metric.ball_subset_closedBall))
  have wwN : ∀ j m C, IsCompact C → C ⊆ Metric.ball 0 (ρ / 4) → TendstoUniformlyOn
      (fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) => iteratedFDeriv ℝ m
        (((G k).metric z.1).c7 (Φ k j)) z.2)
      (fun z => iteratedFDeriv ℝ m (h j).jd z.2) atTop
      (Icc (-1) 0 ×ˢ C) := by
    intro j m C _ hCU
    apply (aEm j m).mono
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨ht, ?_⟩
    exact (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by dsimp [ρ]; linarith : ρ / 4 ≤ b))) (hCU hx)
  have mD : ∀ i j (x : Piece U i) (y : Piece U j),
      dist ((h i).cBD hρ (e i) x) ((h j).cBD hρ (e j) y) =
        d' i j (x, y) := by
    intro i j x y
    exact lIZ i j _ _
  have ad5 := RiemannianMetric.ipt
    (fun k => (G k).metric 0) (fun k j => ai6 (η j) ((σ k : ℝ) + 1)) Φ
    (by positivity : 0 < ρ / 4) hρS hsource htarget ads plf
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let hp := fun i j x y => (hd' i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := @adN.a7W ℕ (fun i => Piece U i) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ : ℕ => M)
    (fun k => ((G k).metric 0).toMetricSpace) (fun k i x => Φ k i x) d' hp
    (fun _ => 3 / 2) ad5.1
    (fun _ => 1 / 2) (fun _ => by norm_num) ad5.2.1 ad5.2.2.1 ad5.2.2.2.1
  let := atE U hU O
  obtain ⟨hO, f, hfopen, eaH, ckq, dwX, V, hV, cze, hKV,
      A, ayf, hA, _⟩ :=
    RiemannianMetric.wwq hc
      (fun k => (G k).metric 0) (fun k j => ai6 (η j) ((σ k : ℝ) + 1)) Φ h
      hρ hρS hsource htarget ads plf wwM ahv η lIY
      e he bEB hcover d' hd' mD
  have d7 := RiemannianMetric.wwy
    U hU O (fun k t => (G k).metric t) (Icc (-1) 0) Φ
    (fun k i => by rw [hsource]; exact Metric.ball_subset_ball (by dsimp [ρ]; linarith))
    h wwN ayf
  let : T2Space (Quotient O.setoid) := hfopen.isEmbedding.t2Space
  have hrel := @adN.lIX ℕ (fun i => Piece U i)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ : ℕ => M) (fun k => ((G k).metric 0).toMetricSpace)
    (fun k i x => Φ k i x) d' hp (fun _ => 3 / 2) ad5.1
    (fun _ => 1 / 2) (fun _ => by norm_num) ad5.2.1 ad5.2.2.1 ad5.2.2.2.1
  have aao : ∀ C : Set (Quotient O.setoid), IsCompact C → C ⊆ V →
      TendstoUniformlyOn (fun k z => (((G k).metric 0).edist p (A k z)).toReal)
        (fun z => (alk hc (f z) : ℝ)) atTop C := by
    intro C hC hCV
    apply @adN.bv5.wvZ
      ℕ n U hU (fun _ => inferInstance) O (fun _ : ℕ => M)
      (fun k => ((G k).metric 0).toMetricSpace) (fun k i x => Φ k i x) d'
      hd' hrel (fun _ => 3 / 2) ad5.1 A V ayf hV
      (fun _ => p) (fun z => (alk hc (f z) : ℝ))
      _ C hC hC.isClosed hCV
    intro j E _ _
    let inc : Piece U j → RiemannianMetric.aWB (h j) (r / 40) :=
      fun x => ⟨x.val, (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by dsimp [ρ]; linarith : ρ / 4 ≤ r / 40))) x.property⟩
    have hlim := (wwK j).comp inc
    dsimp only [Function.comp_def] at hlim
    have heq : (fun x : Piece U j => (alk hc (e₀ j (inc x)) : ℝ)) =
        fun x => (alk hc (f (O.include j x)) : ℝ) := by
      funext x
      rw [eaH]
      rfl
    rw [heq] at hlim
    exact hlim.tendstoUniformlyOn
  have aYz : ∀ W : Set (Quotient O.setoid), IsOpen W → W ⊆ V →
      f ⁻¹' {a : AsymptoticCone p hc | alk hc a = 1} ⊆ W →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
        {x : M | |(((G k).metric 0).edist p x).toReal - 1| ≤ δ} ⊆ A k '' W := by
    intro W hW hWV hKW
    let o : ∀ j, Piece U j := fun _ => ⟨0, Metric.mem_ball_self (by positivity)⟩
    have lC : ∀ j, LipschitzWith (3 / 2) (f ∘ O.include j) := by
      intro j
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (f (O.include j x)) (f (O.include j y)) ≤ (3 / 2 : ℝ) * dist x y
      rw [eaH, eaH, (h j).plg hρ (e j) (he j)]
      have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((h j).eKC (ahv j) x.val y.val).2
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * ‖y.val - x.val‖ / 2)] at hb
      simpa only [Subtype.dist_eq, dist_eq_norm, norm_sub_rev, div_mul_eq_mul_div] using hb
    have hAW : ∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun x : W => A k x) := by
      filter_upwards [hA] with k hk
      exact hk.1.comp (Topology.IsOpenEmbedding.inclusion hWV
        (hW.preimage continuous_subtype_val))
    apply @adN.bv5.wv1
      n U hU (fun _ => inferInstance) O (fun _ : ℕ => M)
      (fun k => ((G k).metric 0).toMetricSpace) (fun k i x => Φ k i x) d'
      hd' hrel (fun _ => 3 / 2) ad5.1 A W (ayf.restrict hW hWV)
      hW hAW _ _ f hfopen _ (pkv hc) ?_
      o (3 / 2) lC ?_ (ρ / 4) (1 / 2)
      (show 0 < ρ / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 2) ?_ ?_ ?_
      (fun _ => p) ?_
    · intro z hz
      obtain ⟨x, rfl⟩ := ckq hz
      exact ⟨x, hKW hz, rfl⟩
    · intro j
      change alk hc (f (O.include j (o j))) = 1
      rw [eaH]
      change alk hc (e j ⟨0, _⟩) = 1
      rw [bEB]
      rfl
    · intro s _ hs j
      apply Poincare.Topology.wwO
      exact Metric.closedBall_subset_ball hs
    · intro k j y _
      exact ad5.2.1 k j y (o j)
    · intro k j s
      exact ad5.2.2.2.1 k _ s
    · intro ε hε
      have hL : Tendsto (fun k : ℕ => (σ k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun k => by dsimp only [Function.comp_def]; linarith)
          (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop)
      obtain ⟨δ, hδ, _, N, d6k⟩ :=
        wuk η evJ hL hε
      refine ⟨δ, hδ, N, ?_⟩
      have jg (k : ℕ) (x y : M) :
          (((G k).metric 0).edist x y).toReal =
            ((F.metric t₀).edist x y).toReal / ((σ k : ℝ) + 1) := by
        rw [evB, Real.sqrt_sq (by positivity),
          div_eq_mul_inv, mul_comm]
      filter_upwards [d6k] with k hk x hx
      change |(((G k).metric 0).edist p x).toReal - 1| ≤ δ at hx
      have hx' : |((F.metric t₀).edist p x).toReal / ((σ k : ℝ) + 1) - 1| ≤ δ := by
        rwa [jg] at hx
      obtain ⟨j, hj, hdist⟩ := hk x hx'
      refine ⟨j, hj, ?_⟩
      change (((G k).metric 0).edist x (Φ k j 0)).toReal < ε
      rw [(abp k j).2.2.1, jg]
      exact hdist
  have aqI : ∀ C : Set (Quotient O.setoid), IsCompact C → C ⊆ V →
      TendstoUniformlyOn
        (fun k (z : Quotient O.setoid × Quotient O.setoid) =>
          (((G k).metric 0).edist (A k z.1) (A k z.2)).toReal)
        (fun z => dist (f z.1) (f z.2)) atTop (C ×ˢ C) := by
    intro C hC hCV
    exact @adN.bv5.wvU
      ℕ n U hU (fun _ => inferInstance) O (fun _ : ℕ => M)
      (fun k => ((G k).metric 0).toMetricSpace) (fun k i x => Φ k i x) d'
      hd' hrel (fun _ => 3 / 2) ad5.1 A V ayf hV
      (AsymptoticCone p hc) inferInstance f hfopen
      (fun i j x y => by rw [eaH, eaH]; exact mD i j x y) C hC hCV
  refine ⟨ρ / 4, by positivity, σ, hσ, h, D, ahv, ?_, O, hO,
    f, hfopen, ?_, ?_, ckq, dwX, V, hV, cze, hKV, A, hA,
    d7, aao, aYz, aqI⟩
  · intro j x hx
    exact hflat j x ((Metric.ball_subset_ball (by dsimp [ρ]; linarith : ρ / 4 ≤ r)).trans
      Metric.ball_subset_closedBall hx)
  · exact RiemannianMetric.wwl hc h hρ
      (by dsimp [ρ]; linarith : ρ < 1 / 8) ahv η e he bEB O f eaH
  · intro j x y
    rw [eaH, eaH]
    exact (h j).plg hρ (e j) (he j) x y
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa ezf
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz 3 M} {S : afq K}
theorem zgU
    (P : byO.{u})
    (L : awI S) (t : ℝ) (ht : t < 0) :
    BddAbove (range (L.convergence.limit.flow.connection t).aF) := by
  classical
  by_contra aFo
  let : Qg L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  let F := L.convergence.limit.flow
  let G : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  obtain ⟨ε, hε, aHu, jg⟩ :=
    RiemannianMetric.lFL.{u}
  obtain ⟨ρ, hρ, jG⟩ := jg _ (G.metric t) (G.connection t)
    ((F.daL t).mpr (L.convergence.limit.complete t ht))
    (L.zgV
      P.curvature t ht aFo) ε hε le_rfl
  obtain ⟨N, hepsilon, cQ⟩ :=
    L.zgW P ht aFo hε aHu hρ
  exact (not_lt_of_ge (jG N hepsilon)) cQ
theorem zgX
    (P : byO.{u})
    (L : awI S) (t : ℝ) (ht : t < 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.convergence.limit.carrier.carrier,
      |(L.convergence.limit.flow.connection t).iQ x| ≤ B := by
  exact (L.convergence.limit.mmT
    P.curvature t ht).mp (L.zgU P t ht)
end PoincareMT.awI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem qiw (D : aO g)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qj (𝓡 n) (𝓡 n) ∞ e U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U)
    {f : M → ℝ} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e x))
    (v w : Qa ℝ (Fin n)) :
    D.k8 f (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) =
      fderiv ℝ (fderiv ℝ (f ∘ e)) x v w - fderiv ℝ (f ∘ e) x
        (abq.aaZ (g.c7 e) x v w) := by
  have hcoeff : Qq ℝ ∞ (g.c7 e) U := by
    intro y hy
    exact (g.aii
      (he.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  obtain ⟨gE, DE, V, hVo, hxV, _, hE⟩ :=
    RiemannianMetric.aIZ hU hx
      (g.c7 e) hcoeff (fun y _ a b => g.symm _ _ _)
      (fun y hy a ha => by
        apply g.pos (e y)
        intro hzero
        apply ha
        apply (hi y hy).injective
        rw [map_zero]
        exact hzero)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 e := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible :=
    Filter.mem_of_superset (hU.mem_nhds hx) hi
  have d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qa ℝ (Fin n),
      gE.inner y a b = g.inner (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y a) (mfderiv (𝓡 n) (𝓡 n) e y b) := by
    filter_upwards [heq] with y hy a b
    exact congrArg (fun C => C a b) hy
  have hΓ : abq.aaZ gE.jd x =
      abq.aaZ (g.c7 e) x := by
    simp only [abq.aaZ, heq.self_of_nhds, heq.fderiv_eq]
  rw [← DE.cx3 D
    (he.contMDiffAt (hU.mem_nhds hx)) hinv d7 hf,
    DE.cOA
      (contMDiffAt_iff_contDiffAt.mp (hf.comp x (he.contMDiffAt (hU.mem_nhds hx)))), hΓ]
end PoincareMT.aO
namespace PoincareMT.apL
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {S : akq 3 M} (G : apL S)
omit [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M] in
private theorem dUb {g h : RiemannianMetric 3 M}
    (D : aO g) (D' : aO h) (heq : g = h)
    (x : M) (v w : Qi (𝓡 3) x) : D.e4 x v w = D'.e4 x v w := by
  subst h
  simp only [aO.e4, D.bHY D']
theorem zfU (q : M)
    {U : Set (Qa ℝ (Fin 3))} (hU : IsOpen U)
    {e : Qa ℝ (Fin 3) → M}
    (he : Qj (𝓡 3) (𝓡 3) ∞ e U)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ U)
    (v w : Qa ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (S.bYa q ∘ e)) x v w =
      fderiv ℝ (S.bYa q ∘ e) x
        (abq.aaZ
          (fun y => (G.aED.metric 0).c7 e y) x v w) +
      ((G.aED.metric 0).c7 e x v w +
        deriv (fun t => (G.aED.metric t).c7 e x) 0 v w) /
          (2 * S.bjD q) := by
  have cqT := S.connection.qiw hU he hi hx
    (S.j3R q _) v w
  rw [S.zfV] at cqT
  have an1 := G.aED.j3Y
    isOpen_Iio hU he (by norm_num : (0 : ℝ) ∈ Iio 1) hx v w
  rw [dUb (G.aED.connection 0) S.connection
    G.iFV] at an1
  have adR := S.bMT (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w)
  rw [G.iFV]
  rw [an1]
  have aze : S.connection.k8 S.potential (e x)
      (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) =
        (1 / 2 : ℝ) * S.metric.c7 e x v w -
          S.connection.e4 (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
            (mfderiv (𝓡 3) (𝓡 3) e x w) := by
    change _ = (1 / 2 : ℝ) * S.metric.inner _ _ _ - _
    exact eq_sub_of_add_eq' adR
  rw [aze] at cqT
  simp only [div_eq_mul_inv, mul_inv_rev] at *
  norm_num only [invOf_eq_inv, inv_inv, one_div, inv_pos] at *
  linear_combination -cqT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
theorem qit
    (z : L.f9.carrier) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ (extChartAt (𝓡 3) z).target)
    (hxk : (extChartAt (𝓡 3) z).symm x ∈ L.exhaustion k)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    let f := G.bDD L k ∘ (extChartAt (𝓡 3) z).symm
    let H := G.ccv L z k
    fderiv ℝ (fderiv ℝ f) x v w =
      fderiv ℝ f x (abq.aaZ (fun y => H (0, y)) x v w) +
        (H (0, x) v w + deriv (fun t => H (t, x)) 0 v w) /
          (2 * S.bjD (q (L.subsequence k))) := by
  let c := extChartAt (𝓡 3) z
  let U := c.target ∩ c.symm ⁻¹' L.exhaustion k
  let e := G.bwy L k ∘ c.symm
  let eS := L.embedding k ∘ c.symm
  let d := (Poincare.Manifold.buK (𝓡 3) M).symm
  let H := fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
    (G.aED.shrink.metric p.1).c7 eS p.2
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (n := ∞) z).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target z) (L.ae9 k)
  have hxU : x ∈ U := ⟨hx, hxk⟩
  have hc (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ c.target) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) z hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have cQ (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ U) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ eS y :=
    ((L.aRj k ⟨c.symm y, hy.2⟩).contMDiffAt).comp y (hc y hy.1)
  have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e U :=
    (G.gM0 L k).comp
      ((contMDiffOn_extChartAt_symm (n := ∞) z).mono inter_subset_left) inter_subset_right
  have hi (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible := by
    have hiE : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (G.bwy L k) (c.symm y) :=
      (L.aRj k ⟨c.symm y, hy.2⟩).comp (𝓡 3) M (d.isLocalDiffeomorph _)
    have hiC : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using
        (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hy.1)
    dsimp only [e]
    rw [mfderiv_comp y (hiE.contMDiffAt.mdifferentiableAt (by simp))
      ((hc y hy.1).mdifferentiableAt (by simp))]
    exact (show (mfderiv (𝓡 3) (𝓡 3) (G.bwy L k) (c.symm y)).IsInvertible
      from ⟨hiE.mfderivToContinuousLinearEquiv (by simp), rfl⟩).comp hiC
  have d7 (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ U) :
      (G.aED.metric t).c7 e y = H (t, y) := by
    ext a b
    change (G.aED.metric t).inner (d (eS y))
      (mfderiv (𝓡 3) (𝓡 3) (d ∘ eS) y a)
      (mfderiv (𝓡 3) (𝓡 3) (d ∘ eS) y b) = _
    rw [mfderiv_comp y (d.contMDiff.mdifferentiable (by simp) _)
      ((cQ y hy).mdifferentiableAt (by simp))]
    rfl
  have b88 : (G.aED.metric 0).c7 e =ᶠ[𝓝 x]
      (fun y => H (0, y)) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact d7 0 y hy
  have hΓ : abq.aaZ
      ((G.aED.metric 0).c7 e) x =
      abq.aaZ (fun y => H (0, y)) x := by
    simp only [abq.aaZ,
      b88.self_of_nhds, b88.fderiv_eq]
  have ht : (fun t => (G.aED.metric t).c7 e x) =
      (fun t => H (t, x)) := funext (fun t => d7 t x hxU)
  have h := G.zfU
    (q (L.subsequence k)) hU he hi hxU v w
  rw [hΓ, b88.self_of_nhds, ht] at h
  exact h
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
open Poincare.Analysis.Calculus
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => E →L[ℝ] E →L[ℝ] ℝ
def j3V (z : L.f9.carrier) (k : ℕ) (x : E) : T :=
  (2 * S.bjD (q (L.subsequence k)))⁻¹ •
    (G.ccv L z k (0, x) +
      fderiv ℝ (G.ccv L z k) (0, x) (1, 0))
theorem zfH
    (z : L.f9.carrier) :
    a2s (extChartAt (𝓡 3) z).target
      (fun k x => fderiv ℝ (G.ccv L z k) (0, x) (1, 0)) ∧
    ax4 (extChartAt (𝓡 3) z).target
      (fun k x => fderiv ℝ (G.ccv L z k) (0, x) (1, 0)) := by
  let Ω := (extChartAt (𝓡 3) z).target
  let U := Ioo (-1 : ℝ) (1 / 2) ×ˢ Ω
  let H₀ : ℝ × E → T := fun p =>
    (L.m4.metric p.1).c7 (extChartAt (𝓡 3) z).symm p.2
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_extChartAt_target z)
  have hs : Qq ℝ ∞ H₀ U := by
    intro p hp
    exact (L.m4.smooth.cbK isOpen_Iio
      ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
        ((isOpen_extChartAt_target z).mem_nhds hp.2))
      (hp.1.2.trans (by norm_num))).contDiffWithinAt
  have hlocal : ∀ p ∈ U, ∃ V, IsOpen V ∧ p ∈ V ∧ ∀ᶠ k in atTop,
      Qq ℝ ∞ (fderiv ℝ (G.ccv L z k)) V := by
    intro p hp
    obtain ⟨V, hV, hpV, hk⟩ := G.qiz L z p hp
    exact ⟨V, hV, hpV, hk.mono fun _ h => h.fderiv_of_isOpen hV (by simp)⟩
  obtain ⟨bbJ, nQ⟩ := j3U
    (ContinuousLinearMap.inr ℝ ℝ E) hU (hs.fderiv_of_isOpen hU (by simp)) hlocal
    (fun r K hK hKU => dj5 r
      (G.mmM L z (r + 1) hK hKU))
  have hpre : (ContinuousLinearMap.inr ℝ ℝ E) ⁻¹' U = Ω := by ext x; simp [U]
  rw [hpre] at bbJ nQ
  have hds : a2s Ω
      (fun k x => fderiv ℝ (G.ccv L z k) (0, x)) :=
    j0K bbJ
  have hd₀ : Qq ℝ ∞ (fun x => fderiv ℝ H₀ (0, x)) Ω := by
    simpa only [hpre, Function.comp_def, ContinuousLinearMap.inr_apply] using
      (hs.fderiv_of_isOpen hU (by simp)).comp_continuousLinearMap
      (ContinuousLinearMap.inr ℝ ℝ E)
  have hdb : ax4 Ω
      (fun k x => fderiv ℝ (G.ccv L z k) (0, x)) :=
    eaI (isOpen_extChartAt_target z) hd₀ nQ
  let ev : ((ℝ × E) →L[ℝ] T) →L[ℝ] T := ContinuousLinearMap.apply ℝ T (1, 0)
  exact ⟨hds.clm ev, hdb.clm hds ev⟩
theorem zfI
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (z : L.f9.carrier) :
    a2s (extChartAt (𝓡 3) z).target
      (G.j3V L z) ∧
    ax4 (extChartAt (𝓡 3) z).target
      (G.j3V L z) := by
  let Ω := (extChartAt (𝓡 3) z).target
  let P : ℕ → E → T := fun k x => G.ccv L z k (0, x)
  let Q : ℕ → E → T := fun k x =>
    fderiv ℝ (G.ccv L z k) (0, x) (1, 0)
  obtain ⟨hPs, b0y⟩ := G.j3P L z
  have hPb := eaI
    (isOpen_extChartAt_target z) ((L.m4.metric 0).apf z) b0y
  obtain ⟨hQs, hQb⟩ := G.zfH L z
  let j3W : T × T →L[ℝ] T := ContinuousLinearMap.fst ℝ T T + ContinuousLinearMap.snd ℝ T T
  have hab := (hPb.prodMk hQb hPs hQs).clm (hPs.prodMk hQs) j3W
  have has := (hPs.prodMk hQs).clm j3W
  have jg := G.iFZ L hD p alQ
  constructor
  · intro K hK hKΩ
    filter_upwards [has K hK hKΩ] with k ⟨V, hV, hKV, hks⟩
    exact ⟨V, hV, hKV, hks.const_smul _⟩
  · intro K hK hKΩ m
    obtain ⟨B, hB⟩ := hab K hK hKΩ m
    refine ⟨|B|, ?_⟩
    filter_upwards [hB, has K hK hKΩ, jg.eventually_gt_atTop 1]
      with k hkB ⟨V, hV, hKV, hks⟩ hk x hx
    change ContDiffOn ℝ ∞ (fun x => j3W (P k x, Q k x)) V at hks
    change ‖iteratedFDeriv ℝ m
      ((2 * S.bjD (q (L.subsequence k)))⁻¹ •
        fun y => j3W (P k y, Q k y)) x‖ ≤ |B|
    rw [iteratedFDeriv_const_smul_apply
      ((hks.contDiffAt (hV.mem_nhds (hKV hx))).of_le
        (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)), norm_smul]
    have hnorm : ‖(2 * S.bjD (q (L.subsequence k)))⁻¹‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
      exact (inv_le_one₀ (by linarith)).mpr (by linarith)
    exact (mul_le_mul hnorm ((hkB x hx).trans (le_abs_self B)) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.akq
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
theorem zep
    (S : akq 3 M)
    (hP : byO.{u})
    (m5 : ∀ x : M, ∀ v : Qi (𝓡 3) x, v ≠ 0 →
      0 < S.connection.e4 x v v) :
    ∃ a : ℝ, ∀ x : M, a ≤ S.potential x → S.connection.aF x < 1 := by
  let p : M := Classical.arbitrary M
  exact S.zfe
    (hP.curvature.acO 3 M S.metric S.connection) m5 p
    (S.mmI hP p)
end PoincareMT.akq
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.apL
open bY.Splitting RiemannianMetric
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qg M] [SecondCountableTopology M] [Qe M] [Qh M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {S : akq 3 M} (G : apL S)
set_option maxHeartbeats 4000000 in
theorem zhL
    (hP : byO.{u})
    (x : M) (v w : Qi (𝓡 3) x)
    (hv : S.metric.inner x v v = 1) (hw : S.metric.inner x w w = 1)
    (hvw : S.metric.inner x v w = 0)
    (hzero : S.connection.jW x v w v w = 0) :
    qjd S G := by
  classical
  obtain ⟨hc, hcard, bJL⟩ :=
    G.qje hP x v w hv hw hvw hzero
  obtain ⟨hc', _, ad5⟩ :=
    G.gM3 hP.curvature x v w hv hw hvw hzero
  letI := azN (G.amX.connection 0) hc
  letI := aEW (G.amX.connection 0) hc
  letI := gM2 hc
  letI := cuA (G.amX.connection 0) hc
  letI : Qe (auR (G.amX.connection 0)) :=
    borel (auR (G.amX.connection 0))
  letI : Qh (auR (G.amX.connection 0)) := ⟨rfl⟩
  obtain ⟨hcomplete, hr, hu, hz, ano⟩ := ad5
  have hnonempty : (am7 (G.amX.connection 0) ⁻¹'
      {x}).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    change Nat.card (am7 (G.amX.connection 0) ⁻¹'
      {x}) ≠ 0
    rw [hcard x]
    norm_num)
  obtain ⟨p, _⟩ := hnonempty
  let C := Poincare.atD (Qa ℝ (Fin 3)) p
  let F := (bDb G.amX hc).baq p
  letI : SecondCountableTopology C := (F.metric 0).secondCountableTopology
  let r : C → ℝ := bYc
    (G.amX.connection 0) S.potential ∘ Subtype.val
  let projection : C → M := fun q =>
    am7 (G.amX.connection 0) q.1
  obtain ⟨hsurj, hrC, huC, hprod⟩ := bJL p
  have aAx : ContMDiff (𝓡 3) (𝓡 3) ∞ projection :=
    (fj5
      (G.amX.connection 0) hc p).contMDiff
  have jg := G.zhJ hP.curvature hc
    x v w hv hw hvw hzero
    (G.zhM hP x v w hv hw hvw hzero)
    hcomplete hr hu hz p
  letI : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun q (_ : q ∈ (⊤ : Opens C)) => awM huC q
  letI := ahu hrC (⊤ : Opens C) hreg 2 0
  letI := alx hrC (⊤ : Opens C) hreg 2 0
  have zhN := hprod
  obtain ⟨hconn, A, _, hA, ⟨cert⟩, hφ, adR, e, he, jU⟩ := hprod
  letI : Qg (aty r) := hconn
  letI : CompactSpace (aty r) := cert.compact
  have z8 := zhO G.flow.metric (F.metric 0)
    (A.flow.metric 0) hrC e jU projection aAx (he 0 le_rfl) jg
  by_cases hp : bGC (G.amX.connection 0) p ∈
      connectedComponent p
  · let τ := f2k (G.amX.connection 0) hc p hp
    have hτ := zhP
      (G.amX.connection 0) hc p hp
    have hfree := zhQ
      (G.amX.connection 0) hc p hp
    have hrev : ∀ q : C, r (τ q) = -r q := fun q => ano q.1
    obtain ⟨s, hs⟩ := zhN.zhR τ hτ hfree hrev
      (zhS G.amX hc p hp 0)
    have hsA : ∀ (q : aty r) (a b : Qi (𝓡 2) q),
        (A.flow.metric 0).inner q a b = 2 * (ady 2).inner (s q)
          (mfderiv (𝓡 2) (𝓡 2) s q a) (mfderiv (𝓡 2) (𝓡 2) s q b) := by
      intro q a b
      exact (congrArg (fun g : RiemannianMetric 2 (aty r) => g.inner q a b) hA).trans
        (hs q a b)
    refine Or.inr ⟨mmx G s
      (brv.metric s) (brv.connection s)
      (fun t _ => brv.round s t) (brv.inner s)
      e τ hτ hfree projection aAx hsurj
      (zhT
        (G.amX.connection 0) hc p hp hcard) ?_⟩
    intro t ht z a b
    exact (z8 t ht z a b).trans (congrArg (fun c : ℝ => c + a.2 * b.2)
      ((brv.j3D s (A.flow.metric 0) hsA
        t ht z.1 a.1 b.1).symm.trans (brv.inner s t ht z.1 a.1 b.1)))
  · obtain ⟨f, hf⟩ := zhx
      (G.amX.connection 0) hc hcard p hp
    let eM := e.trans f
    have heM : (eM : aty r × ℝ → M) = projection ∘ e := by
      funext z
      exact hf (e z)
    have j36 : ∀ t, t < 0 → ∀ (z : aty r × ℝ)
        (a b : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
        (G.flow.metric t).inner (eM z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) eM z a)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) eM z b) =
            (-t) * (A.flow.metric 0).inner z.1 a.1 b.1 + a.2 * b.2 := by
      rw [heM]
      exact z8
    rcases zhU
        (A.flow.connection 0) hφ adR (cert.cSs 0 le_rfl) with
      ⟨s, hs⟩ | ⟨q, hq, bTD, _, _, eaj, ere⟩
    · refine Or.inl ⟨qhS G s
        (brv.metric s) (brv.connection s)
        (fun t _ => brv.round s t) (brv.inner s) eM ?_⟩
      intro t ht z a b
      exact (j36 t ht z a b).trans (congrArg (fun c : ℝ => c + a.2 * b.2)
        (brv.j3D s (A.flow.metric 0) hs
          t ht z.1 a.1 b.1).symm)
    · exact Or.inr ⟨zhV G
        (A.flow.metric 0) q hq bTD ere eaj eM j36⟩
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xBA
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {K aXv : ℝ} (hK : 0 < K) (cnI : 0 ≤ aXv) :
    ∃ azj aIQ aI8 : ℝ,
      1 / 2 < azj ∧ azj < aIQ ∧ aIQ < 1 ∧
      S.n5.s9.radius + 5 < aI8 ∧
      ∀ cnJ : ℝ, ∃ A adu : ℝ, cnJ < A ∧ aI8 < A ∧
      S.n5.s9.radius + 5 < A ∧ 0 < adu ∧ adu ≤ 1 / 2 ∧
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
          ∀ {base Q a : ℝ}, base ∈ Ico (wO p.i) O.H → 128 ≤ Q →
            apl F (abg O ∩ Iio base) nO →
          ∀ ha : a ∈ Ico (-1 : ℝ) 0, ∀ y : (F.slice base).carrier,
          ∀ E : rJ F (F.slice base) base Q (Icc a 0)
              ((F.metric base).ball y (aXv / Real.sqrt Q)),
            (∀ hs z, z ∈ (F.metric base).ball y (aXv / Real.sqrt Q) →
              HEq (E.forward 0 hs z) z) →
            (∀ s hs z, z ∈ (F.metric base).ball y (aXv / Real.sqrt Q) →
              (F.connection (base + s / Q)).aF (E.forward s hs z) ≤ K * Q) →
            let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
            let t := base + a / Q
            let d := (base - t) / (F.parameters.h t) ^ 2
            (∀ z ∈ (F.metric base).ball y (aXv / Real.sqrt Q),
              ∀ v : TangentSpace (𝓡 3) z,
              (F.metric t).inner (E.forward a bottom z)
                  (mfderiv (𝓡 3) (𝓡 3) (E.forward a bottom) z v)
                  (mfderiv (𝓡 3) (𝓡 3) (E.forward a bottom) z v) ≤
                2 * (F.metric base).inner z v v) →
            ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
            ∀ (i : Fin (F.event t hT).w6) (contact : (F.slice base).carrier),
              contact ∈ (F.metric base).ball y (aXv / Real.sqrt Q) →
              E.forward a bottom contact ∈ ((F.event t hT).caps i).carrier →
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
                    (∀ z ∈ (F.metric base).ball y (aXv / Real.sqrt Q),
                      E.forward a bottom z ∈ (F.metric t).ball
                        ((F.event t hT).caps i).tip (aI8 * F.parameters.h t)) ∧
                    (∀ z ∈ (F.metric base).ball y (aXv / Real.sqrt Q),
                      E.forward a bottom z ∈ (F.metric t).ball
                        ((F.event t hT).caps i).tip (A * F.parameters.h t)) ∧
                    ∀ htop z, z ∈ (F.metric base).ball y (aXv / Real.sqrt Q) →
                      HEq (closed.forward d htop (E.forward a bottom z)) z := by
  obtain ⟨c, hc, dE0⟩ := ivX S.apM
  let P44 : aqZ.{u} := ⟨P.m04, P.m13.a4h⟩
  obtain ⟨azj, aIQ, aI8, ht1, bA2, ht2, b0t, radii⟩ :=
    pKy P44 S.apM.agW cnI hK hc
  refine ⟨azj, aIQ, aI8, ht1, bA2, ht2, b0t, fun cnJ => ?_⟩
  obtain ⟨A, cTo, cCh, hRA, eVh, hA, cSW, a5R, dE1, included⟩ :=
    radii cnJ
  have agt : 0 < A := by linarith [S.n5.s9.radius_pos]
  obtain ⟨fm1, d8w, _hetaRHalf, cIr⟩ := dE0 A agt aIQ ht2
  refine ⟨A, min cTo fm1, hRA, eVh, hA, lt_min cSW d8w,
    (min_le_left _ _).trans a5R, ?_⟩
  intro eta jh auU nO aqL akr
  obtain ⟨cTp, eco, cCo, eUX⟩ :=
    ivY S p hp nO aqL akr A eta aIQ agt jh
      (by linarith only [ht1, bA2]) ht2
  let cutoff := min cTp (min cCh (1 / 2))
  have cCr : cutoff ≤ cTp := min_le_left _ _
  have fXy : cutoff ≤ cCh := (min_le_right _ _).trans (min_le_left _ _)
  have fXz : cutoff ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cutoff, lt_min eco (lt_min dE1 (by norm_num)),
    cCr.trans cCo, ?_⟩
  intro F O hH old aGd ab5 next overlap base Q a hBase cJ1 aXo
    ha y E agZ hscalar
  dsimp only
  intro d7 hT hn i contact kS hcap
  have hQ := E.iO
  have dbp : 0 < base :=
    (show 0 < wO p.i by unfold wO; positivity).trans_le hBase.1
  have z5 : F.n5 = S.n5 := by
    rw [old.alW, hp.ayk]
    exact S.brb
  let raw := O.ecp base dbp hBase.2.le
  let dqA : apF p F raw := old.cnD hBase.2.le
  let short := raw.aUS dqA.alW
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq short.anT S.apM.agW.flow :=
    (Proofs.wI.b2q raw dqA.alW).trans bjw
  let t := base + a / Q
  have ecD : t < base := add_lt_of_neg_right _ (div_neg_of_neg_of_pos ha.2 hQ)
  have iw1 : t ∈ Ico (base - 1 / Q) base := by
    refine ⟨?_, ecD⟩
    have hdiv := div_le_div_of_nonneg_right ha.1 hQ.le
    simp only [neg_div] at hdiv
    dsimp only [t]
    linarith only [hdiv]
  have bDs := iwL p hBase zero_le_one
    (by norm_num; exact cJ1) (le_refl Q) (by norm_num : (0 : ℝ) ≤ 1) iw1
    (show t ∈ Icc (t - 0 / Q) t by simp)
  have caps := eUX F O hH old aGd ab5 (next.bwg cCr)
    (fun t ht' => (overlap t ht').trans cCr) base dbp hBase.2.le aXo
  have fm2 : t ∈ abg raw := ⟨bDs.1.1, ecD⟩
  have aSc : bJn F short t hT i A eta aIQ :=
    caps t hT fm2 bDs.2.1 i
  have scales := old.eTx hH akr next overlap
  have ecq : F.parameters.delta t ≤ 1 / 2 :=
    (scales.bcC t ⟨bDs.1, bDs.2.1⟩).trans fXz
  have ecr : (F.parameters.delta t) ^ 2 ≤ 1 := by
    have dE8 : F.parameters.delta t ≤ 1 := by linarith only [ecq]
    simpa only [one_pow] using
      pow_le_pow_left₀ (F.parameters.avI t bDs.1.1).le dE8 2
  have hh : 0 < F.parameters.h t := F.parameters.h_pos t bDs.1.1
  have ju : (F.parameters.h t) ^ 2 ≤ 1 := by
    have ecs : F.parameters.r t ≤ 1 :=
      (F.parameters.bd5 t bDs.1.1).trans
        (by linarith [F.parameters.a3g])
    have iw2 : F.parameters.h t ≤ 1 := calc
      _ ≤ F.parameters.delta t ^ 2 * F.parameters.r t := F.parameters.h_le t bDs.1.1
      _ ≤ 1 * F.parameters.r t :=
        mul_le_mul_of_nonneg_right ecr (F.parameters.r_pos t bDs.1.1).le
      _ = F.parameters.r t := one_mul _
      _ ≤ 1 := ecs
    simpa only [one_pow] using pow_le_pow_left₀ hh.le iw2 2
  have ao4 : short.H ∈ abg O ∩
      Ici (wO (p.i - 1)) :=
    ⟨⟨dbp.le, hBase.2⟩, bDs.2.1.trans ecD.le⟩
  let _inst : Nonempty (F.slice (short.H + a / Q)).carrier := hn
  apply included F z5 short O oq ab5 p.setup scales fXy ao4
    ha y E agZ hscalar d7 hT i contact kS hcap ju eta jh
    (auU.trans (min_le_left _ _)) ?_ aSc
  intro J V f initial comparison s hs hst z hz
  exact cIr F z5 short oq t hT hn i J V f initial
    (Proofs.je.ivQ jh
      (auU.trans (min_le_right _ _)) comparison) hh s hs hst z hz
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
theorem pKr
    {g0 : k5} (standard : agj g0)
    {theta v gamma epsilon : ℝ} (C : ℝ) (lX : theta < 1)
    (hv : v ∈ Icc 0 theta) {z : cZ}
    (N : a6W standard.atlas standard.flow v gamma z
      (Ioc (-(1 + gamma)) 0))
    (hge : gamma < epsilon) (hepsilon : epsilon < 1 / 2) :
    ∃ A0 adu delta : ℝ, ∃ V : Set cZ,
      0 < A0 ∧ 0 < adu ∧ 0 < delta ∧ IsOpen V ∧ z ∈ V ∧
      ∀ A : ℝ, A0 ≤ A →
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ model : anL F.n5,
        HEq model standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (_comparison : atT F model A eta e initial.chart)
        (_hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J),
        s ≤ theta → Icc 0 s ⊆ J → |s - v| < delta → ∀ z' ∈ V,
          ajR F (t + s / ((F.parameters.h t)⁻¹ ^ 2))
            (e.forward s hs (initial.chart z')) epsilon C := by
  obtain ⟨A0, hA0, E, he, hD, hcenter, hmap, hsource⟩ :=
    xDT N hge hepsilon
  have xDU : gamma ≤ E.epsilon := he.symm ▸ hge.le
  obtain ⟨adu, delta, V, aqQ, hdelta, hV, hzV, _hVsource, transfer⟩ :=
    xDV standard lX hA0 hv N E xDU
      hmap hD hcenter hsource
  refine ⟨A0, adu, delta, V, hA0, aqQ, hdelta, hV, hzV, ?_⟩
  intro A hA F awR model oq t hT hn i J U e initial eta jh auU
    comparison hh s hs hst hJ iJ z' hz'
  obtain ⟨small, _esmall, _comparisonSmall, lC, _hinverse⟩ :=
    pKn i e initial comparison hA0 hA
  have hball : F.n5.metric.ball 0 A0 ⊆
      F.n5.metric.ball 0 A := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hA)
  have himage : initial.chart '' F.n5.metric.ball 0 A0 ⊆ U := by
    rw [← comparison.choose_spec.2.2.2.1]
    exact image_mono hball
  let c2U := e.restrict Subset.rfl e.aJd himage
  have jUg : atT F model A0 eta c2U small.chart := by
    obtain ⟨bound, hbound, bMt, ahM, _himage, qO⟩ := comparison
    refine ⟨bound, hbound, bMt, ahM, ?_, ?_⟩
    · rw [lC]
    · intro u hu x hx
      rw [lC]
      exact qO u hu x (hball hx)
  obtain ⟨N', hN'⟩ := transfer F awR model oq t hT hn i J
    (initial.chart '' F.n5.metric.ball 0 A0)
    c2U small eta jh auU jUg hh s hs hst hJ iJ z' hz'
  have hpoint : N'.b9.center = e.forward s hs (initial.chart z') := by
    simpa only [lC, c2U, rJ.pKo] using hN'
  have ae8 : ajR F (t + s / ((F.parameters.h t)⁻¹ ^ 2))
      (e.forward s hs (initial.chart z')) E.epsilon C :=
    ajR.b9 N' hpoint
  simpa only [he] using ae8
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xCb
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {m M d L eta : ℝ} (hm : 0 < m) (hd : 0 < d) (hdm : d ≤ m) (dE8 : d ≤ 1)
    (hL : 1 ≤ L) (hmL : 2 / m ≤ L)
    (bCI : 64 * aTJ S B * L * (2 * d) ≤ 1) (jh : 0 < eta)
    {F : kW.{u}} (O : adG F)
    (awR : F.n5 = S.setup.n5)
    (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
    {base Q r : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
    (aN1 : 64 * (M + 4) ≤ Q) (aAE : B.bo6 ≤ Q)
    (aCi : r⁻¹ ^ 2 ≤ Q) (awX : ai7 F)
    (auz : apl F (abg O ∩ Iio base) r)
    (aGp : ∀ t ∈ abg O ∩
        Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    (bT5 : bP8 (4 * L) eta ≤ Q)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (i : Fin (F.event T hT).w6) (old : bPS F T hT i)
    (cQ : F.parameters.delta T ≤ 1 / 200)
    (aoM : Q * (base - T) ∈ Icc (0 : ℝ) 1)
    (hmH : m ≤ Q / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2))
    (hHM : Q / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) ≤ M)
    {R : ℝ} (hR : 0 < R) :
    let N := ((F.event T hT).vP i).b9
    let q := N.scale⁻¹ ^ 2
    let H := Q / q
    let u := -1 + d / (4 * H)
    let c := H * (u + 1 / 2)
    let shift := -(Q * (base - T)) - H / 2
    let phi := fun s : ℝ => -1 / 2 + s / H
    let V := N.region (-R) R
    ∃ hc : c < 0, ∃ (b : ℝ) (hb : b ∈ Icc (c - 2 * d) c),
      ∃ E : rJ F (F.event T hT).terminal
          (base + shift / Q) Q (Icc b 0) V,
        (∀ s ∈ Icc c 0, phi s ∈ Ioo (-1 : ℝ) 0) ∧
        (∀ s (_hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0)
            (z8 : phi s ∈ Ioo (-1 : ℝ) 0),
          (⟨(base + shift / Q) + s / Q, E.forward s hs'⟩ :
            (t : ℝ) × ((F.event T hT).terminal.carrier → (F.slice t).carrier)) =
            ⟨T + phi s / q, old.cylinder.forward (phi s) z8⟩) ∧
        (∀ s (hs : s ∈ Icc b c), ∀ x ∈ V,
          (F.connection ((base + shift / Q) + s / Q)).aF
            (E.forward s ⟨hs.1, hs.2.trans hc.le⟩ x) ≤ 4 * L * Q ∧
          |(F.connection ((base + shift / Q) + s / Q)).iQ
            (E.forward s ⟨hs.1, hs.2.trans hc.le⟩ x)| ≤ (13 * max (4 * L) 1) * Q ∧
          (F.connection ((base + shift / Q) + s / Q)).agn
            (E.forward s ⟨hs.1, hs.2.trans hc.le⟩ x) ≤ eta * Q) ∧
        (phi b < -1 - 3 * d / (4 * M) ∨ b ∈ Icc (c - d) c ∧
          (base + shift / Q) + b / Q < T ∧
          ∃ aAm : (base + shift / Q) + b / Q ∈ F.lG,
            ∀ [Nonempty (F.slice ((base + shift / Q) + b / Q)).carrier],
              ∃ j : Fin (F.event ((base + shift / Q) + b / Q) aAm).w6,
                (E.forward b ⟨le_rfl, hb.2.trans hc.le⟩ '' V ∩
                  ((F.event ((base + shift / Q) + b / Q) aAm).caps j).carrier).Nonempty) := by
  let N := ((F.event T hT).vP i).b9
  let q := N.scale⁻¹ ^ 2
  let H := Q / q
  let u := -1 + d / (4 * H)
  let c := H * (u + 1 / 2)
  let shift := -(Q * (base - T)) - H / 2
  let phi := fun s : ℝ => -1 / 2 + s / H
  let V := N.region (-R) R
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr N.iO)
  have hH : 0 < H := hm.trans_le hmH
  have hM : 0 < M := hH.trans_le hHM
  have hQ : 0 < Q := (mul_pos hm hq).trans_le ((le_div_iff₀ hq).mp hmH)
  obtain ⟨hu, xCc, _hshift, adr, atN⟩ :=
    pJU hm hd hdm dE8 hmH hHM aoM
  have xCd : u ∈ Ioo (-1 : ℝ) (-1 / 2) :=
    ⟨hu.1, by linarith only [xCc]⟩
  obtain ⟨hc, hV, hne, z8, e0, yA, acR⟩ :=
    xCe hT i old cQ (base := base) hQ xCd hR
  have hshift : shift ≤ 0 := by
    dsimp only [shift]
    linarith only [aoM.1, hH]
  have hsum : shift + c = -(Q * (base - T)) + H * u := by
    dsimp only [shift, c]
    ring
  have c7m : -(M + 3) ≤ shift + c - 2 * d := by
    rw [hsum]
    exact adr
  have h2q : 2 * q ≤ L * Q := by
    have hLm : 2 ≤ L * m := (div_le_iff₀ hm).mp hmL
    have hmQ : m * q ≤ Q := (le_div_iff₀ hq).mp hmH
    have h1 := mul_le_mul_of_nonneg_right hLm hq.le
    have h2 := mul_le_mul_of_nonneg_left hmQ (zero_le_one.trans hL)
    nlinarith only [h1, h2]
  have bGm : ∀ x ∈ V,
      (F.connection ((base + shift / Q) + c / Q)).aF
        (e0.forward c ⟨le_rfl, hc.le⟩ x) ≤ L * Q :=
    fun x hx => (acR _ x hx).trans h2q
  have lY8 : 64 * ((M + 3) + 1) ≤ Q := by linarith only [aN1]
  obtain ⟨b, hb, E, aMu, hbounds, hstop⟩ :=
    lY9 S B p O awR aPY hC
      hBase (by linarith only [hM] : 0 ≤ M + 3) lY8 aAE aCi
      awX auz aGp P e0 hshift hc.le hd c7m hL bCI
      hV hne bGm jh bT5
  refine ⟨hc, b, hb, E, z8, ?_, hbounds, ?_⟩
  · intro s hs hs' jPE
    have heq : E.forward s hs' = e0.forward s hs := funext (aMu s hs hs')
    rw [heq]
    exact yA s hs jPE
  · rcases hstop with hstop | ⟨lZa, hcap⟩
    · left
      change b < c - d at hstop
      have ha : b - c < -d := by linarith only [hstop]
      have hid : phi b = u + (b - c) / H := by
        dsimp only [phi, c]
        field_simp [hH.ne']
        ring
      change phi b < -1 - 3 * d / (4 * M)
      rw [hid]
      exact atN (b - c) ha
    · refine Or.inr ⟨lZa, ?_, hcap⟩
      have lB : (base + shift / Q) + c / Q = T + u / q := by
        dsimp only [shift, c, H]
        field_simp [hQ.ne', hq.ne']
        ring
      have hbq := (div_le_div_iff_of_pos_right hQ).mpr hb.2
      have huq : u / q < 0 := div_neg_of_neg_of_pos hu.2 hq
      linarith only [lB, hbq, huq]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M36 M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {g : RiemannianMetric 3 C.carrier} (N : d9 g)
  {origin scale : ℝ} {I : Set ℝ}
  (e : rJ F C origin scale I N.carrier)
theorem xAg
    (cQ : N.epsilon ≤ 1 / 2) (s : ℝ) (hs : s ∈ I) (hs0 : s ≤ 0)
    (lZ : acF N.epsilon s (azP e N.cO s))
    (q : aZ) {c : ℝ} (hc : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : E) :
    let p := lN.wP.symm (0, c)
    let f := e.forward s hs ∘ aku N q 0
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ scale * (F.metric (origin + s / scale)).inner
      (f p) (mfderiv (𝓡 3) (𝓡 3) f p v) (mfderiv (𝓡 3) (𝓡 3) f p v) := by
  let p := lN.wP.symm ((0, c) : n6)
  have hp : p ∈ aL0 N 0 := by
    change (lN.wP p).2 + 0 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply, add_zero] using hc
  obtain ⟨g1, D1, W, hW, hpW, hcoeff, _hscalar⟩ :=
    lYC N e s hs q hc
  have htime : s < 1 := hs0.trans_lt (by norm_num)
  let g0 := lN.ayN s htime
  let D0 := D1.dkL g0
  have hnorm := jT4 N.epsilon_pos htime
    (azP e N.cO s) lZ g1 D0 q hW hcoeff c hc hpW
    0 (Nat.zero_le _)
  have afR := lYD g0 g1 p v
  have hg0 : 0 ≤ g0.inner p v v := by
    by_cases hv : v = 0
    · simp only [hv, map_zero, le_refl]
    · exact (g0.pos p v hv).le
  have yJ : |g1.inner p v v - g0.inner p v v| ≤ N.epsilon * g0.inner p v v :=
    afR.trans (mul_le_mul_of_nonneg_right hnorm hg0)
  have oq : ‖v‖ ^ 2 ≤ g0.inner p v v :=
    lN.gGu hs0 c v
  have d7 : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g1.inner p v v := by
    have aEn := mul_le_mul_of_nonneg_right cQ hg0
    linarith only [(abs_le.mp yJ).1, aEn, oq]
  rw [lYe N e s hs q g1 hp (hcoeff p hpW) v v] at d7
  exact d7
theorem xAh
    (cQ : N.epsilon ≤ 1 / 2) (s : ℝ) (hs : s ∈ I) (hs0 : s ≤ 0)
    (lZ : acF N.epsilon s (azP e N.cO s))
    {x : (F.slice (origin + s / scale)).carrier}
    (hx : x ∈ e.forward s hs '' N.carrier) (w : Qi (𝓡 3) x) :
    |mvfderiv (𝓡 3) (fun y => (N.dD (e.inverse s hs y)).2) x w| ≤
      (2 * Real.sqrt scale) * (F.metric (origin + s / scale)).cV x w := by
  obtain ⟨y, hy, rfl⟩ := hx
  let z := N.dD y
  let p := lN.wP.symm ((0, z.2) : n6)
  let f := e.forward s hs ∘ aku N z.1 0
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (N.aa3 y hy).2
  have hp : p ∈ aL0 N 0 := by
    change (lN.wP p).2 + 0 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply, add_zero] using hz
  have hpoint : f p = e.forward s hs y := by
    dsimp only [f, Function.comp_apply, p]
    rw [pJe]
    exact congrArg (e.forward s hs) (bk7 N hy)
  obtain ⟨A, hA⟩ := xAi N e s hs z.1 hp
  let v : E := A.symm w
  have hv : mfderiv (𝓡 3) (𝓡 3) f p v = w := by
    rw [← hA]
    exact A.apply_symm_apply w
  have d7 := xAg N e cQ s hs hs0 lZ z.1 hz v
  let physical := F.metric (origin + s / scale)
  have hinner : 0 ≤ physical.inner (f p) w w := by
    by_cases hw : w = 0
    · simp only [hw, map_zero, le_refl]
    · exact (physical.pos (f p) w hw).le
  have hroot : (physical.cV (f p) w) ^ 2 = physical.inner (f p) w w :=
    Real.sq_sqrt hinner
  have hnorm : ‖v‖ ≤ (2 * Real.sqrt scale) * physical.cV (f p) w := by
    have hnonneg : 0 ≤ physical.cV (f p) w := Real.sqrt_nonneg _
    apply (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt e.iO.le, hroot]
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ scale * physical.inner (f p)
      (mfderiv (𝓡 3) (𝓡 3) f p v) (mfderiv (𝓡 3) (𝓡 3) f p v) at d7
    rw [hv] at d7
    nlinarith only [d7, mul_nonneg e.iO.le hinner]
  have mJ : |ahr v| ≤ ‖v‖ := PiLp.norm_apply_le v (2 : Fin 3)
  have hd := xAj N e s hs z.1 hp v
  change mvfderiv (𝓡 3) (fun y => (N.dD (e.inverse s hs y)).2) (f p)
    (mfderiv (𝓡 3) (𝓡 3) f p v) = ahr v at hd
  rw [hv] at hd
  have hbound := (congrArg abs hd).trans_le (mJ.trans hnorm)
  rwa [hpoint] at hbound
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M36 M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xG4
    {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    {origin scale : ℝ} {I : Set ℝ}
    (e : rJ F C origin scale I N.carrier)
    (cQ : N.epsilon ≤ 1 / 1200) (s : ℝ) (hs : s ∈ I) (hs0 : s ≤ 0)
    (lZ : acF N.epsilon s (azP e N.cO s))
    {mu K h : ℝ} (hmu : 0 < mu) (hK : 0 < K) (hh : 0 < h)
    (jg : scale * h ^ 2 ≤ 4 * K)
    (a2B : N.epsilon ≤ mu / (1024 * (K + 1)))
    {x : (F.slice (origin + s / scale)).carrier}
    (hx : x ∈ e.forward s hs '' N.carrier)
    (asq : ∀ w : Qi (𝓡 3) x,
      (mu / h ^ 2) * (F.metric (origin + s / scale)).inner x w w ≤
        (F.connection (origin + s / scale)).e4 x w w) : False := by
  obtain ⟨y, hy, rfl⟩ := hx
  let z := N.dD y
  let p := lN.wP.symm ((0, z.2) : n6)
  let f := e.forward s hs ∘ aku N z.1 0
  let v := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (N.aa3 y hy).2
  have hp : p ∈ aL0 N 0 := by
    change (lN.wP p).2 + 0 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply, add_zero] using hz
  have hpoint : f p = e.forward s hs y := by
    dsimp only [f, Function.comp_apply, p]
    rw [pJe]
    exact congrArg (e.forward s hs) (bk7 N hy)
  obtain ⟨g1, D1, W, hW, hpW, hcoeff, _hscalar⟩ :=
    lYC N e s hs z.1 hz
  have htime : s < 1 := hs0.trans_lt (by norm_num)
  let D0 := D1.dkL (lN.ayN s htime)
  obtain ⟨j4, xHF⟩ := xEF N.epsilon_pos
    (show N.epsilon ≤ 1 / 2 by linarith only [cQ]) htime
    (azP e N.cO s) lZ g1 D1 D0 z.1 hW hcoeff z.2 hz hpW
  have d7 := lYe N e s hs z.1 g1 hp
    (hcoeff p hpW) v v
  have asQ := xyL N e s hs z.1 g1 D1 hW hcoeff hpW hp v v
  have aar : ∀ w : Qi (𝓡 3) (f p),
      (mu / h ^ 2) * (F.metric (origin + s / scale)).inner (f p) w w ≤
        (F.connection (origin + s / scale)).e4 (f p) w w := hpoint.symm ▸ asq
  have jG := aar (mfderiv (𝓡 3) (𝓡 3) f p v)
  rw [← asQ] at jG
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  have hprod : 0 < scale * h ^ 2 := mul_pos e.iO hsq
  have aiA : (mu / (scale * h ^ 2)) * g1.inner p v v ≤ D1.e4 p v v := by
    rw [d7]
    convert jG using 1
    field_simp [e.iO.ne', hsq.ne']
    rfl
  have hdiv : mu / (4 * K) ≤ mu / (scale * h ^ 2) :=
    div_le_div_of_nonneg_left hmu.le hprod jg
  have mo : mu / (8 * K) ≤ D1.e4 p v v := by
    calc
      _ = (mu / (4 * K)) * (1 / 2) := by ring
      _ ≤ (mu / (scale * h ^ 2)) * (1 / 2) :=
        mul_le_mul_of_nonneg_right hdiv (by norm_num)
      _ ≤ (mu / (scale * h ^ 2)) * g1.inner p v v :=
        mul_le_mul_of_nonneg_left xHF (div_pos hmu hprod).le
      _ ≤ _ := aiA
  have am5 : 54 * N.epsilon + 2430 * N.epsilon ^ 2 ≤ 57 * N.epsilon := by
    have aek := mul_le_mul_of_nonneg_left cQ N.epsilon_pos.le
    nlinarith only [aek, N.epsilon_pos]
  have aby : 57 * N.epsilon < mu / (8 * K) := by
    apply (lt_div_iff₀ (show 0 < 8 * K by positivity)).mpr
    have hmul := (le_div_iff₀ (show 0 < 1024 * (K + 1) by positivity)).mp a2B
    nlinarith only [hmul, N.epsilon_pos, mul_pos N.epsilon_pos hK]
  exact not_lt_of_ge mo
    (((le_abs_self (D1.e4 p v v)).trans (j4.trans am5)).trans_lt aby)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xxb
    (P : alX.{u}) {F : kW.{u}} {T epsilon : ℝ}
    (N : bfY F T epsilon) (cQ : epsilon ≤ 1 / 200)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = N.b9.carrier)
    (E : rJ F (F.slice T) T 1
      (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U)
    (agZ : ∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x)
    (hagree : ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
      (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
      ∀ x ∈ U,
        HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) :
    let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
    let ha : a ∈ Icc a 0 :=
      ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
    let t := T + a / 1
    ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
    ∀ (i : Fin (F.event t hT).w6) (contact : U),
      E.forward a ha contact.val ∈ ((F.event t hT).caps i).carrier →
      ((F.metric t).edist ((F.event t hT).caps i).tip
        (E.forward a ha N.b9.center)).toReal ≤
          (F.n5.s9.radius + 5) * F.parameters.h t +
            (5 / 2 : ℝ) * epsilon⁻¹ * N.b9.scale := by
  dsimp only
  intro hT hn i contact kS
  let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
  have ha : a ∈ Icc a 0 :=
    ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
  let t := T + a / 1
  let g := F.metric t
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have he : 0 < epsilon := N.b9.epsilon_pos.trans_eq N.aaX
  have fcW : 0 < N.b9.scale := N.b9.iO
  have aZD : 0 < F.n5.s9.radius + 5 := by
    linarith [F.n5.s9.radius_pos]
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : (F.slice t).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have o9 := ((F.event t hT).caps i).bTI kS
  have ach := xvM P N cQ U hU E
    agZ hagree a ha contact
  have hsymm : g.edist (E.forward a ha contact.val) (E.forward a ha N.b9.center) =
      g.edist (E.forward a ha N.b9.center) (E.forward a ha contact.val) :=
    Manifold.riemannianEDist_comm
  have hdist : g.edist ((F.event t hT).caps i).tip (E.forward a ha N.b9.center) ≤
      ENNReal.ofReal ((F.n5.s9.radius + 5) * F.parameters.h t +
        (5 / 2 : ℝ) * epsilon⁻¹ * N.b9.scale) := by
    calc
      _ ≤ g.edist ((F.event t hT).caps i).tip (E.forward a ha contact.val) +
          g.edist (E.forward a ha contact.val) (E.forward a ha N.b9.center) :=
        Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal (F.parameters.h t *
          (F.n5.s9.radius + 5)) +
          ENNReal.ofReal ((5 / 2 : ℝ) * epsilon⁻¹ * N.b9.scale) := by
        rw [hsymm]
        exact add_le_add o9 ach
      _ = _ := by
        have hleft : 0 ≤ F.parameters.h t *
            (F.n5.s9.radius + 5) :=
          mul_nonneg hh.le aZD.le
        have hright : 0 ≤ (5 / 2 : ℝ) * epsilon⁻¹ * N.b9.scale := by
          positivity
        rw [← ENNReal.ofReal_add hleft hright]
        congr 1
        ring
  have ajC : 0 ≤ (F.n5.s9.radius + 5) *
      F.parameters.h t +
        (5 / 2 : ℝ) * epsilon⁻¹ * N.b9.scale := by
    positivity
  exact ENNReal.toReal_le_of_le_ofReal ajC hdist
theorem xwF
    (P : alX.{u}) {g0 : k5}
    (cap : bTO.{u} g0)
    {epsilon beta C theta A : ℝ}
    (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (aam : 0 < beta) (fXo : beta < 1 / 2)
    (lX : theta < 1) (hA : 0 < A)
    (dTL : epsilon * Real.sqrt cap.agW.bf0.bDf *
      (g0.s9.radius + 5) ≤ 1)
    (ae8 : ∀ s ∈ Ico 0 cap.agW.flow.base.lifetime,
      ∀ z : cZ, c2u cap.agW.atlas
        cap.agW.flow s z (beta * epsilon / 3) C) :
    ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 1000 ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (model : anL F.n5),
        HEq model cap.agW.flow →
      ∀ T : ℝ, ∀ (N : bfY F T epsilon),
      ∀ (U : TopologicalSpace.Opens (F.slice T).carrier),
        (U : Set (F.slice T).carrier) = N.b9.carrier →
      ∀ E : rJ F (F.slice T) T 1
          (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U,
        (∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x) →
        (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
          (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
          ∀ x ∈ U,
            HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) →
        let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
        let ha : a ∈ Icc a 0 :=
          ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
        let t := T + a / 1
        let d := (T - t) / (F.parameters.h t) ^ 2
        ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
        ∀ (i : Fin (F.event t hT).w6) (contact : U),
          E.forward a ha contact.val ∈ ((F.event t hT).caps i).carrier →
          0 < d → d ≤ theta →
        ∀ closed : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
            (Icc 0 d) ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)),
        ∀ (initial : asT F t hT i A) (eta : ℝ),
          0 < eta → eta ≤ adu →
          atT F model A eta closed initial.chart →
          (∀ hs y, y ∈ (F.metric t).ball ((F.event t hT).caps i).tip
            (A * F.parameters.h t) → HEq (closed.forward 0 hs y) y) →
          (∀ x ∈ U, E.forward a ha x ∈ (F.metric t).ball
            ((F.event t hT).caps i).tip (A * F.parameters.h t)) →
          (∀ htop x, x ∈ U → HEq (closed.forward d htop (E.forward a ha x)) x) →
          ∃ z ∈ F.n5.metric.ball 0 A,
            initial.chart z = E.forward a ha N.b9.center ∧
            ((cap.agW.flow.metric d).edist 0 z).toReal *
              Real.sqrt ((cap.agW.flow.connection d).aF z) <
                (57 / 10 : ℝ) * epsilon⁻¹ ∧
            Nonempty (bm4 cap.agW.atlas cap.agW.flow
              d (beta * epsilon / 3) C z) := by
  obtain ⟨fm4, fKd, xxc⟩ := xxd cap lX hA
  let adu := min fm4 (1 / 1000)
  refine ⟨adu, lt_min fKd (by norm_num), min_le_right _ _, ?_⟩
  intro F z5 model oq T N U hU E agZ hagree
  dsimp only
  intro hT hn i contact kS hd cyy closed initial eta jh auU
    comparison based capture terminal
  cases z5
  cases oq
  let Q := N.b9.scale⁻¹ ^ 2
  let a := -Q⁻¹
  have hQ : 0 < Q := N.cylinder.iO
  have ha : a ∈ Icc a 0 := ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr hQ).le⟩
  let t := T + a / 1
  let h := F.parameters.h t
  let d := (T - t) / h ^ 2
  let D := cap.agW.bf0.bDf
  have hD : 0 < D := cap.agW.bf0.cJv
  have hh : 0 < h :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have hzero : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have htop : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  have iv0 : eta ≤ fm4 := auU.trans (min_le_left _ _)
  have xxe : eta ≤ 1 / 1000 := auU.trans (min_le_right _ _)
  have hratio := xxc F rfl cap.agW.flow HEq.rfl t hT hn i
    (Icc 0 d) _ closed initial eta jh iv0 comparison hh
  have hcenter : N.b9.center ∈ (U : Set (F.slice T).carrier) := by
    rw [hU]
    exact N.b9.abQ N.b9.aay
  have w7 := capture N.b9.center hcenter
  have himage := comparison.choose_spec.2.2.2.1
  obtain ⟨z, hz, hzy⟩ := himage.symm ▸ w7
  have xxf := xwm cap.agW closed initial comparison
    hzero (based hzero) (fun w hw => (hratio 0 hzero (hd.le.trans cyy) w hw).2.2)
      w7
  have jg := xwn P N cQ U hU E agZ hagree
    hD xxf
  have ahL := xxb P N cQ U hU E agZ
    hagree hT i contact kS
  have yQ := lXI hA closed initial comparison
    hzero (based hzero) hh jh xxe hz
  rw [hzy] at yQ
  have htime := comparison.choose_spec.2.2.1 d htop
  have pIc := (xwh cap.agW htime z).trans
    yQ
  have lB : t + d / (h⁻¹ ^ 2) = T := by
    rw [dTP]
    dsimp only [d]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    ring
  have hpoint : (⟨t + d / (h⁻¹ ^ 2), closed.forward d htop (initial.chart z)⟩ :
      Σ s, (F.slice s).carrier) = ⟨T, N.b9.center⟩ :=
    Sigma.ext lB (by rw [hzy]; exact terminal htop N.b9.center hcenter)
  have hscalar := congrArg
    (fun p : Σ s, (F.slice s).carrier => (F.connection p.1).aF p.2) hpoint
  have aoW : Q = (F.connection T).aF N.b9.center := by
    rw [← N.a9U]
    exact iuQ N.b9
  have iv6 := (hratio d htop cyy z hz).2.1
  change (F.connection (t + d / (h⁻¹ ^ 2))).aF
    (closed.forward d htop (initial.chart z)) =
      (F.connection T).aF N.b9.center at hscalar
  rw [hscalar, ← aoW] at iv6
  have hnormal : Q * N.b9.scale ^ 2 = 1 := by
    dsimp only [Q]
    field_simp [N.b9.iO.ne']
  have aZD : 0 < F.n5.s9.radius + 5 := by
    linarith [F.n5.s9.radius_pos]
  have htip := xw4 he aam fXo hD aZD hQ hh
    N.b9.iO hnormal jg dTL ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ahL pIc (by simpa only [mul_assoc, mul_comm, mul_left_comm] using iv6)
  have eU1 := pH7 he hD aZD hQ hh N.b9.iO
    hnormal jg dTL ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ahL pIc (by simpa only [mul_assoc, mul_comm, mul_left_comm] using iv6)
  have kN : beta * epsilon / 3 ≤ 1 / 1200 := by
    have h := mul_le_mul fXo.le cQ he.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [h]
  exact ⟨z, hz, hzy, eU1, pHd cap.agW kN
    (ae8 d htime z) htip⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {g : RiemannianMetric 3 M}
theorem pG7 (N : nJ g)
    (hcomplete : mC g) (cQ : N.epsilon ≤ 1 / 1200)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (bIr : epsilon ≤ 1 / 200)
    (aHs : 6 * N.epsilon ≤ epsilon) :
    ∃ H : nJ g,
      H.epsilon = epsilon ∧ H.aan = N.aan ∧
      H.carrier = N.carrier ∧ H.connection = N.connection ∧ N.core ⊆ H.core := by
  have lXb : N.j9.epsilon ≤ 1 / 1200 := by
    simpa only [N.afa] using cQ
  have xuw : 6 * N.j9.epsilon ≤ epsilon := by
    simpa only [N.afa] using aHs
  let q := (N.j9.dD N.j9.center).1
  obtain ⟨b, E, B, hb, aby, hEe, hBe, hED, hBD, bXv,
    dmW, cBq, abH⟩ := xux N.j9
      lXb hepsilon bIr xuw q
  have pG8 : -N.epsilon⁻¹ < b := by
    simpa only [N.afa] using hb
  have pG9 : b + 8 < N.epsilon⁻¹ := by
    simpa only [N.afa] using aby
  obtain ⟨radius, bound, hbound, _holdRadius, ahJ⟩ :=
    xuy N hcomplete cQ pG8 pG9
  obtain ⟨H, hHe, hHC, ivH, hHD, _hclosed, _hcore, xuz⟩ :=
    xuA N pG8 (by linarith only [pG9])
      hepsilon bIr E B hEe hBe
      (hED.trans N.baK) (hBD.trans N.baK)
      (by simpa only [N.afa] using bXv)
      (dmW.trans N.aoh) cBq
      (by rw [cBq]; exact abH) radius bound hbound ahJ
  exact ⟨H, hHe, hHC, ivH, hHD, xuz⟩
end PoincareMT.Proofs.je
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
private local instance : Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance : Qe G.limit.carrier.carrier := G.limit.carrier.measurableSpace
private local instance : Qh G.limit.carrier.carrier := G.limit.carrier.borelSpace
private local instance : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
private local instance : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
private local instance : SecondCountableTopology G.limit.carrier.carrier :=
  G.limit.carrier.abd
private local instance : Qg G.limit.carrier.carrier := G.limit.connectedSpace
theorem xQQ
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (N : nJ (G.limit.flow.metric 0))
    (aeS : N.connection = G.limit.flow.connection 0)
    (hbase : G.limit.base ∈ N.core) :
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
      ∃ H : nJ g,
        H.epsilon = N.epsilon ∧ H.aan = N.aan ∧ H.connection = D ∧
        H.core = f '' N.core ∧ H.vQ = f '' N.vQ ∧
        H.carrier = f '' N.carrier ∧ H.aa4 = f '' N.aa4 ∧
        H.aqJ = N.aqJ ∧ f G.limit.base ∈ H.core := by
  classical
  let : LocallyCompactSpace G.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace E G.limit.carrier.carrier
  obtain ⟨hcomplete, lNg, lNh⟩ := nD.psj G.limit
  have hnormal : N.connection.aF G.limit.base = 1 := by
    simpa only [aeS] using lNh
  have m5 : ∀ x, ∀ v : TangentSpace (𝓡 3) x, 0 ≤ N.connection.e4 x v v := by
    simpa only [aeS] using lNg
  have gFr := N.psw hcomplete
    (N.ebs hbase) hnormal
  obtain ⟨O, hO, ebt, hK⟩ := exists_isOpen_superset_and_isCompact_closure gFr
  have hNO : N.carrier ⊆ O := subset_closure.trans ebt
  have hNK : N.carrier ⊆ closure O := hNO.trans subset_closure
  obtain ⟨L, hL, nu, hnu, hcap⟩ :=
    pHn.{u, 0} N hcomplete m5
  have alq : 0 < L := zero_lt_one.trans hL
  have hinv : L⁻¹ < 1 := (inv_lt_one₀ alq).mpr hL
  filter_upwards [Proofs.je.l1L
    G F R hK 0 G.limit.zero_mem (inv_pos.mpr alq) hinv,
    pOC G P F R hK hnu,
    pOD G P F R N.j9
      (N.baK.trans aeS) hK (N.aoh.trans hNK),
    pOD G P F R N.tZ
      (N.bq1.trans aeS) hK (N.aEz.trans hNK)]
    with k hm ha he hb
  let f := bll G F R k
  let e := f.toOpenPartialHomeomorph.restrOpen O hO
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
  let : CompactSpace
      ((F (G.subsequence k)).slice
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).carrier :=
    isCompact_univ_iff.mp ((F (G.subsequence k)).aLV _
      ((R (G.subsequence k)).afN (dU0 G k)))
  have h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source :=
    f.contMDiffOn_toFun.mono inter_subset_left
  have hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
    f.contMDiffOn_invFun.mono inter_subset_left
  have hsource : N.carrier ⊆ e.source := by
    intro x hx
    refine ⟨?_, hNO hx⟩
    change x ∈ (bll G F R k).source
    rw [bll, ddH]
    exact hm.1 (hNK hx)
  have hroot : 0 < Real.sqrt (V.scale (G.subsequence k)) :=
    Real.sqrt_pos.mpr (V.aez (G.subsequence k))
  have hnorm (x : G.limit.rS.carrier) (hx : x ∈ e.source)
      (v : TangentSpace (𝓡 3) x) :
      (G.limit.flow.metric 0).cV x v ≤
          L * g.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ∧
        g.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
          L * (G.limit.flow.metric 0).cV x v := by
    have hn := hm.2.2 h0 (dU0 G k) x
      (subset_closure hx.2) v
    change (G.limit.flow.metric 0).cV x v ≤
        (Real.sqrt (V.scale (G.subsequence k)) / L⁻¹) *
          ((F (G.subsequence k)).metric
            ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).cV
              (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ∧
      ((F (G.subsequence k)).metric
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).cV
          (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
        (1 / (L⁻¹ * Real.sqrt (V.scale (G.subsequence k)))) *
          (G.limit.flow.metric 0).cV x v at hn
    constructor
    · refine hn.1.trans_eq ?_
      change _ = L * RiemannianMetric.cV (M13.ado _ _ _) _ _
      rw [M13.dkM, div_inv_eq_mul]
      ring
    · change RiemannianMetric.cV (M13.ado _ _ _) _ _ ≤ _
      rw [M13.dkM]
      apply (mul_le_mul_of_nonneg_left hn.2 hroot.le).trans_eq
      field_simp
  have acM (x : G.limit.rS.carrier) (hx : x ∈ N.carrier) :
      |D.aF (e x) - N.connection.aF x| ≤ nu ∧
      |aje g D (e x) -
        aje (G.limit.flow.metric 0) N.connection x| ≤ nu ∧
      |(D.laplacian D.aF (e x) + 2 * D.z6 (e x)) -
        (N.connection.laplacian N.connection.aF x +
          2 * N.connection.z6 x)| ≤ nu := by
    have aWX : ‖(D.aF (e x), aje g D (e x),
        D.laplacian D.aF (e x) + 2 * D.z6 (e x)) -
      (N.connection.aF x,
        aje (G.limit.flow.metric 0) N.connection x,
        N.connection.laplacian N.connection.aF x +
          2 * N.connection.z6 x)‖ ≤ nu := by
      rw [show e x = f x from rfl, aeS]
      exact ha.2 x (hNK hx)
    exact ⟨(norm_fst_le _).trans aWX, (norm_fst_le _).trans ((norm_snd_le _).trans aWX),
      (norm_snd_le _).trans ((norm_snd_le _).trans aWX)⟩
  obtain ⟨bAV, dp0, _hxEnd, lNi, lXo, _hsEnd, _hmEnd, lXp, lXq⟩ := he.2
  obtain ⟨bP0, fVb, _hxBoundary, fVc, lXr, lXs,
    _hmBoundary, _hiBoundary, _hrBoundary⟩ := hb.2
  have aMn : bAV.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) =
      e '' N.j9.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) :=
    lXq _ _ (by rw [N.afa]) (by
      rw [N.afa]
      have h := inv_pos.mpr N.epsilon_pos
      linarith)
  obtain ⟨H, hHe, hHC, hHD, bk8, l2u, ivH, eVv, fiY,
    _hHend, _hHboundaryNeck⟩ :=
    hcap g D e hf hi hsource (fun x hx v => (hnorm x hx v).2)
      (fun x hx v => (hnorm x hx v).1) acM bAV bP0
      (dp0.trans N.afa) (fVb.trans N.aA0)
      lNi fVc lXo lXr
      (by rw [N.ar5]; exact lXs) lXp aMn
  refine ⟨H, hHe, hHC, hHD, bk8, l2u, ivH, eVv, fiY, ?_⟩
  rw [bk8]
  exact mem_image_of_mem e hbase
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.je
theorem xP9 {C L0 U0 d : ℝ}
    (jG : C⁻¹ * L0 < d) (j4 : d < C * U0) :
    ∃ L eta : ℝ, 1 < L ∧ 0 < eta ∧
      L * (C⁻¹ * (L0 + eta)) < d ∧ L * d < C * (U0 - eta) := by
  have hcont : Continuous (fun t : ℝ => (1 + t) * (C⁻¹ * (L0 + t))) := by fun_prop
  have hcont' : Continuous (fun t : ℝ => (1 + t) * d - C * (U0 - t)) := by fun_prop
  have nW : ∀ᶠ t : ℝ in 𝓝 0, (1 + t) * (C⁻¹ * (L0 + t)) < d :=
    (hcont.tendsto 0).eventually (gt_mem_nhds (by simpa using jG))
  have apz : ∀ᶠ t : ℝ in 𝓝 0, (1 + t) * d - C * (U0 - t) < 0 :=
    (hcont'.tendsto 0).eventually (gt_mem_nhds (by simpa using sub_neg.mpr j4))
  have mo : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have cQ : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ (1 + t) * (C⁻¹ * (L0 + t)) < d ∧
        (1 + t) * d - C * (U0 - t) < 0 :=
    mo.and ((nW.and apz).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ht, hlt, hut⟩ := cQ.exists
  exact ⟨1 + t, t, by linarith, ht, hlt, by linarith⟩
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}}
  (G : ab9 V (acV ⊤))
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
private local instance : Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQa
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {kappa C : ℝ} (aaS : 0 < kappa)
    (hnc : cCy G.limit kappa) :
    letI : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
    let K : oz 3 G.limit.rS.carrier :=
      (exB P.m04 G.limit kappa aaS hnc).certificate.solution
    ∀ _N : d94 K 0 C,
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
        let radii := range (fun y : f.target => D.aF y.val ^ (-1 / 2 : ℝ))
        G.exhaustion.space k = univ ∧
          f.target = connectedComponent (f G.limit.base) ∧
          ENNReal.ofReal (C⁻¹ * sSup radii) < aog g f.target ∧
          aog g f.target < ENNReal.ofReal (C * sInf radii) := by
  let : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  let : ConnectedSpace G.limit.carrier.carrier := G.limit.connectedSpace
  dsimp only
  intro N
  let : CompactSpace G.limit.carrier.carrier := isCompact_univ_iff.mp N.compact
  obtain ⟨a, ha, hsec, _hsectional⟩ :=
    pOy G P F R aaS hnc N
  let d := au4 (G.limit.flow.metric 0) univ
  let old := range (fun x : G.limit.rS.carrier =>
    (G.limit.flow.connection 0).aF x ^ (-1 / 2 : ℝ))
  have hC := N.an2
  have aKe : 0 ≤ sSup old := by
    apply Real.sSup_nonneg
    rintro z ⟨x, rfl⟩
    apply Real.rpow_nonneg
    exact ((mul_pos (by norm_num : (0 : ℝ) < 6) ha).trans
      (gG8 (G.limit.flow.connection 0) x a (hsec x))).le
  have akF : 0 < d :=
    (mul_nonneg (inv_pos.mpr hC).le aKe).trans_lt N.bIJ
  have pOz := xQb (G.limit.flow.metric 0)
  obtain ⟨L, eta, hL, jh, jG, j4⟩ :=
    xP9 N.bIJ N.bvH
  have alq : 0 < L := zero_lt_one.trans hL
  filter_upwards [xQc G F R N.compact hL,
    xQd G P F R N.compact ha hsec jh]
    with k hd he
  let f := bll G F R k
  let D := M13.aol
    ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let radii := range (fun y : f.target => D.aF y.val ^ (-1 / 2 : ℝ))
  have hsup : sSup radii ≤ sSup old + eta := by
    have yJ : |sSup radii - sSup old| ≤ eta := he.2.2.2.2.1
    linarith [(abs_le.mp yJ).2]
  have hinf : sInf old - eta ≤ sInf radii := by
    have yJ : |sInf radii - sInf old| ≤ eta := he.2.2.2.2.2
    linarith [(abs_le.mp yJ).1]
  have nW : ENNReal.ofReal L * ENNReal.ofReal (C⁻¹ * sSup radii) <
      ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_mul alq.le]
    apply (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsup (inv_pos.mpr hC).le) alq.le)).trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff akF).mpr jG
  have xQe : 0 < C * (sInf old - eta) :=
    (mul_nonneg alq.le akF.le).trans_lt j4
  refine ⟨hd.1, hd.2.1, ?_, ?_⟩
  · by_contra hnot
    have ano := hd.2.2.2
    rw [pOz.2.1] at ano
    have hbound := le_of_not_gt hnot
    exact (not_lt_of_ge (ano.trans (by gcongr))) nW
  · calc
      _ ≤ ENNReal.ofReal L * aog (G.limit.flow.metric 0) univ := hd.2.2.1
      _ = ENNReal.ofReal (L * d) := by
        rw [pOz.2.1, ← ENNReal.ofReal_mul alq.le]
      _ < ENNReal.ofReal (C * (sInf old - eta)) :=
        (ENNReal.ofReal_lt_ofReal_iff xQe).mpr j4
      _ ≤ ENNReal.ofReal (C * sInf radii) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hinf hC.le)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable def xQi
    {C D : l5.{u}} [ConnectedSpace C.carrier]
    {K : oz 3 C.carrier} {epsilon : ℝ}
    (N : gCy K 0 epsilon)
    (g : RiemannianMetric 3 D.carrier)
    (f : PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier D.carrier ∞)
    (hsource : f.source = univ) (y : C.carrier) (Q : ℝ) (hQ : 0 < Q)
    (acM :
      letI : TopologicalSpace N.reference := N.imx
      letI : ChartedSpace E3 N.reference := N.imy
      letI : IsManifold (𝓡 3) ∞ N.reference := N.imA
      ∃ bound : ℝ, bound < epsilon ^ 2 ∧ ∀ x : N.reference,
        aYV N.dS2 N.fjN
          (fun z v => (N.scale * Q) *
            bax g (f ∘ N.identification) z v)
          (Nat.floor epsilon⁻¹) x ≤ bound) :
    amn g epsilon := by
  letI : TopologicalSpace N.reference := N.imx
  letI : ChartedSpace E3 N.reference := N.imy
  letI : IsManifold (𝓡 3) ∞ N.reference := N.imA
  letI : MeasurableSpace N.reference := borel N.reference
  letI : BorelSpace N.reference := ⟨rfl⟩
  letI : T3Space N.reference := N.identification.toHomeomorph.isEmbedding.t3Space
  letI : T2Space N.reference := N.identification.toHomeomorph.isEmbedding.t2Space
  letI : SecondCountableTopology N.reference :=
    N.identification.toHomeomorph.isInducing.secondCountableTopology
  letI : ConnectedSpace N.reference := N.o9Q
  letI : CompactSpace C.carrier := isCompact_univ_iff.mp N.compact
  let model : l5.{u} :=
    { carrier := N.reference
      topologicalSpace := inferInstance
      measurableSpace := inferInstance
      borelSpace := inferInstance
      chartedSpace := inferInstance
      isManifold := inferInstance
      t2Space := inferInstance
      t3Space := inferInstance
      abd := inferInstance }
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    contMDiffOn_univ.mp (hsource ▸ f.contMDiffOn_toFun)
  have himage : f '' univ = f.target := by
    simpa only [hsource] using f.toPartialEquiv.image_source_eq_target
  refine {
    epsilon_pos := N.epsilon_pos
    basepoint := f y
    carrier := f.target
    arX := pOH f hsource y
    compact := by rw [← himage]; exact N.compact.image hf.continuous
    model := model
    bSX := N.lCm
    ctt := isConnected_univ
    afY := N.dS2
    aCP := N.fjN
    bPl := ?_
    forward := f ∘ N.identification
    inverse := N.identification.symm ∘ f.symm
    bPm := ?_
    az5 :=
      (f.toOpenPartialHomeomorph.isOpenEmbedding hsource).comp
        N.identification.toHomeomorph.isOpenEmbedding
    aa6 := hf.comp N.identification.contMDiff
    yF := N.identification.symm.contMDiff.comp_contMDiffOn f.contMDiffOn_invFun
    tA := ?_
    z7 := ?_
    scale := N.scale * Q
    iO := mul_pos N.iO hQ
    aj0 := acM }
  · intro x v w hvw
    exact N.o9R x v w hvw.1 hvw.2.1 hvw.2.2
  · have hrange : range N.identification = univ := N.identification.surjective.range_eq
    rw [range_comp, hrange]
    exact himage
  · intro x
    change N.identification.symm (f.symm (f (N.identification x))) = x
    exact (congrArg N.identification.symm (f.left_inv (hsource ▸ mem_univ _))).trans
      (N.identification.symm_apply_apply x)
  · intro x hx
    change f (N.identification (N.identification.symm (f.symm x))) = x
    rw [N.identification.apply_symm_apply]
    exact f.right_inv hx
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "V" => aDa F W history zG ajo
  ajD al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afib : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afic : Qc
    (Qa ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afid : Qd (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xOz
    (P : alX.{u}) (eaT : afB.{u})
    (hH : 0 < H) (hfinite : H ≠ ⊤) {epsilon C : ℝ}
    (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (eUN : epsilon ≤ 1 / 200)
    (aIk : epsilon ≤ eaT.aiz.bwf) (hC : 0 < C)
    (bli : ∀ k, (F k).parameters.epsilon = epsilon ∧ (F k).parameters.C = C)
    (awX : ∀ k, ∀ s ∈ (W k).interval, aUJ ((F k).connection s) s)
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    {B0 : ℝ} (yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0)
    {X : Set G.limit.carrier.carrier} (hX : Qf X) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ acV H, ∀ x ∈ X,
      (G.limit.flow.connection t).aF x ≤ K ∧
        (G.limit.flow.connection t).iQ x ≤ 9 * K := by
  classical
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  let : Qg G.limit.carrier.carrier := G.limit.connectedSpace
  by_cases hcompact : Qf (univ : Set G.limit.carrier.carrier)
  · obtain ⟨K, hK, hbound⟩ := xNf
      F W history zG ajo ajD al4 alf G P eaT
      hH hfinite hepsilon aIk hC bli awX nO aCi
      auz yP hcompact
    exact ⟨K, hK, fun t ht x _ => hbound t ht x⟩
  obtain ⟨y, c, _, nW⟩ := xOn F W history zG
    ajo ajD al4 alf G P hH hfinite hepsilon cQ eUN hC
    bli nO aCi auz yP hcompact
  let g0 := G.limit.flow.metric 0
  let := g0.toMetricSpace
  let := g0.a0j (G.limit.complete 0 G.limit.zero_mem)
  obtain ⟨R, hR, hXR⟩ := hX.isBounded.subset_ball_lt 0 y
  let Y := closure (g0.ball y R)
  have hY : Qf Y := by
    dsimp only [Y]
    rw [← g0.toMetricSpace_ball]
    exact isBounded_ball.isCompact_closure
  have xPq : IsPreconnected Y := (g0.isPreconnected_ball y R).closure
  have hyY : y ∈ Y := by
    apply subset_closure
    rw [← g0.toMetricSpace_ball]
    exact mem_ball_self hR
  have hXY : X ⊆ Y := by
    intro x hx
    apply subset_closure
    rw [← g0.toMetricSpace_ball]
    exact hXR hx
  obtain ⟨K, hK, hbound⟩ := pNQ F W history zG ajo
    ajD al4 alf G P eaT hH hfinite hepsilon aIk hC bli
    awX nO aCi auz yP hY xPq
    (fun t ht => ⟨y, hyY, nW t ht⟩)
  refine ⟨K, hK, ?_⟩
  intro t ht x hx
  have hscalar := hbound t ht x (hXY hx)
  refine ⟨hscalar, ?_⟩
  have hnorm := (G.limit.flow.connection t).b1X
    (P.m04.acO 3 G.limit.carrier.carrier
      (G.limit.flow.metric t) (G.limit.flow.connection t)) x
    (G.limit.au2 t ht x)
  norm_num only [Nat.cast_ofNat, OfNat.ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hscalar (by norm_num))
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xKT
    {K : agd} (p : afC K)
    {F : kW.{u}} {O : adG F}
    (aFL : wO p.i < O.H)
    {T d a : ℝ}
    (hT : T ∈ Icc (wO p.i - 1 / 128) (wO p.i))
    (hd : 0 ≤ d) (aRM : d ≤ (p.r (Fin.last p.i)) ^ 2 / 32)
    (ha : a ≤ (p.r (Fin.last p.i)) ^ 2 / 624) :
    Icc (T - d - a) (T - d) ⊆
      abg O ∩ Ici (wO (p.i - 1)) := by
  have hr := p.r_pos (Fin.last p.i)
  have cQ : p.r (Fin.last p.i) ≤ 1 / 200 :=
    (p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _))
  have aek := pow_le_pow_left₀ hr.le cQ 2
  have b4o : 1 / 32 ≤ wO (p.i - 1) :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by norm_num)
  have cBM : wO p.i = 2 * wO (p.i - 1) := by
    calc
      wO p.i = wO (p.i - 1 + 1) := by
        rw [Nat.sub_add_cancel p.i_pos]
      _ = 2 * wO (p.i - 1) := by
        unfold wO
        rw [pow_succ]
        ring
  intro s hs
  have jG : wO (p.i - 1) ≤ s := by
    rw [cBM] at hT
    nlinarith only [hs.1, hT.1, b4o, aek, aRM, ha]
  have aKe : 0 ≤ wO (p.i - 1) := by
    linarith only [b4o]
  exact ⟨⟨aKe.trans jG,
    by linarith only [hs.2, hd, hT.2, aFL]⟩, jG⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem pMu
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {g0 : ℝ} (hg0 : 0 < g0) :
    ∃ k : ℝ, 0 < k ∧ ∀ (F : kW.{u}) (O : adG F),
      apF p F O → ai7 F →
      aIo F (abg O) →
      ∀ (T : ℝ), 0 < T → T ∈ F.vO → wO p.i ≤ T →
        T ≤ O.H → T ≤ wO (p.i + 1) →
        ∀ (x : (F.slice T).carrier), auT F T x →
          ∀ (r : ℝ), 0 < r → r ≤ p.setup.epsilon →
            ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
              ((F.metric T).ball x r),
              (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
              (∀ s (hs : s ∈ Icc (-r ^ 2) 0), ∀ y ∈ (F.metric T).ball x r,
                (F.connection (T + s / 1)).iQ (test.forward s hs y) ≤
                  r⁻¹ ^ 2) →
              ENNReal.ofReal (k * r ^ 3) ≤
                  m7 (F.metric T) ((F.metric T).ball x r) ∨
                ∃ U : TopologicalSpace.Opens (F.slice T).carrier,
                  (U : Set (F.slice T).carrier) = connectedComponent x ∧
                  Qf (U : Set (F.slice T).carrier) ∧
                  IsConnected (U : Set (F.slice T).carrier) ∧
                  ∃ (b : ℝ) (hb : b ∈ Icc (-T) 0),
                    ∃ e : rJ F (F.slice T) T 1 (Icc b 0) U,
                      (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) ∧
                      (T + b / 1 = 0 ∨ ∃ ahL : T + b / 1 ∈ F.lG,
                        ∀ [Nonempty (F.slice (T + b / 1)).carrier],
                          ∃ i : Fin (F.event (T + b / 1) ahL).w6,
                            (e.forward b ⟨le_rfl, hb.2⟩ ''
                              (U : Set (F.slice T).carrier) ∩
                                ((F.event (T + b / 1) ahL).caps i).carrier).Nonempty) ∧
                      ∃ (a : ℝ) (ha : a ∈ Icc b 0),
                        wO p.i - g0 < T + a / 1 ∧
                        (a = b ∨ ∀ y : U,
                          ¬ auT F (T + a / 1)
                            (e.forward a ha y.val)) := by
  obtain ⟨k, hk, volume⟩ := l1w P S p compatible hg0
  refine ⟨k, hk, ?_⟩
  intro F O old ab5 a5O T hT hTF hTi hTH fYq x mo r hr c2t
    test fYr l1G
  obtain ⟨U, hU, hcompact, hconnected, hx, b, hb, e, agZ, ahL⟩ :=
    jUR F hTF x
  rcases lt_or_eq_of_le hb.2 with bl4 | aDA
  · obtain ⟨a, ha, G, d, agree, based, cnP, nonnegative, _before, dUU⟩ :=
      jUV P bl4 U hcompact hconnected ⟨x, hx⟩ e agZ mo
    by_cases aFd : T + a ≤ wO p.i - g0
    · apply Or.inl
      have aoM : g0 ≤ -a := by linarith only [aFd, hTi]
      exact volume F O old ab5 a5O T a hTH fYq aoM aFd U hcompact hconnected
        d based G (fun s hs y => (cnP s hs y).1)
        (fun s hs y => (cnP s hs y).2.1) (fun s hs y => (cnP s hs y).2.2)
        nonnegative (jUW U hcompact hconnected e d hb.2
          agree dUU ahL) ⟨x, hx⟩ r hr c2t test fYr l1G
    · have ha' : a ∈ Icc b 0 := ⟨ha.1, ha.2.le⟩
      refine Or.inr ⟨U, hU, hcompact, hconnected, b, hb, e, agZ, ahL,
        a, ha', ?_, ?_⟩
      · simpa only [div_one] using lt_of_not_ge aFd
      · rcases dUU with heq | hnot
        · exact Or.inl heq
        · apply Or.inr
          intro y
          have h := hnot ⟨le_rfl, ha.2.le⟩ y
          rw [agree a ⟨le_rfl, ha.2.le⟩ ha' y.val] at h
          exact h
  · subst b
    refine Or.inr ⟨U, hU, hcompact, hconnected, 0, hb, e, agZ, ahL,
      0, ⟨le_rfl, le_rfl⟩, ?_, Or.inl rfl⟩
    simp only [zero_div, add_zero]
    linarith only [hTi, hg0]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKV
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {A alpha B : ℝ} (hA : 1 ≤ A) (aal : 0 < alpha) (hB : 1 ≤ B) :
    ∃ V : ℝ, 0 < V ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          wO p.i < O.H → O.H ≤ wO (p.i + 1) →
          apF p F O → ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
        ∀ (C : l5.{u}) (origin scale : ℝ) (I : Set ℝ)
          (U : TopologicalSpace.Opens C.carrier), Qf (U : Set C.carrier) →
        ∀ (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I),
        ∀ d : ℝ, 0 < d → d ≤ (p.r (Fin.last p.i)) ^ 2 / (32 * A) →
          origin + s / scale + d = wO p.i →
        ∀ (g : RiemannianMetric 3 U) (D : aO g),
          (∀ y : U, ∀ v w : Qi (𝓡 3) y,
            g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w)) →
          (∀ y : U, D.aF y =
            (F.connection (origin + s / scale)).aF (e.forward s hs y.val)) →
        ∀ q : U,
          (∀ y ∈ g.ball q (Real.sqrt (alpha * d) / (4 * A)),
            D.aF y ≤ 4 * B / d) →
          (¬ auT F (origin + s / scale) (e.forward s hs q.val) ∨
            ∃ hT : origin + s / scale ∈ F.lG,
              ∀ [Nonempty (F.slice (origin + s / scale)).carrier],
                ∃ i : Fin (F.event (origin + s / scale) hT).w6,
                  (connectedComponent (e.forward s hs q.val) ∩
                    ((F.event (origin + s / scale) hT).caps i).carrier).Nonempty) →
          ENNReal.ofReal (V * Real.sqrt d ^ 3) ≤
            m7 g (g.ball q ((Real.sqrt (alpha * d) / (4 * A)) / 2)) := by
  obtain ⟨k, hk, volume⟩ := pMB P S p hp
  obtain ⟨l1z, sigma, lambda, l1A, _hBsearchOne, oO, aaY,
      _hlambdaSmall, l1B⟩ := l02 S p
  obtain ⟨M, hM, _hMone, _hMB, l1C⟩ :=
    l1D hA aal hB aaY
  let V := k * lambda ^ 3 / (64 * Real.sqrt M ^ 3)
  have hV : 0 < V := by dsimp only [V]; positivity
  let rho := p.r (Fin.last p.i)
  have jD : 0 < rho := p.r_pos _
  have agt : 0 < A := zero_lt_one.trans_le hA
  refine ⟨V, hV, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, search⟩ := volume nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O aFL dFh old admissible amQ policy scales overlap
    C origin scale I U hcompact e s hs d hd aRM aMu g D d7 yA q hscalar ahL
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let H := M / d
  let r := lambda / Real.sqrt H
  let R := Real.sqrt (alpha * d) / (4 * A)
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨hH, oW, hr, hrR, dBE, ixU⟩ :=
    l1C d rho hd jD aRM
  obtain ⟨a1V, _hr, hroot, ecG, dEY, byH,
      aed, hrd, af3, _hrho, fX8⟩ := l1B rho jD le_rfl H hH oW
  have ixV : d ≤ rho ^ 2 / 32 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * A)).mp aRM
    nlinarith only [h, hA, hd]
  have hT : origin + s / scale + d ∈ Ico (wO p.i) O.H := by
    rw [aMu]
    exact ⟨le_rfl, aFL⟩
  have ko : Icc (origin + s / scale - sigma / H) (origin + s / scale) ⊆
      abg O ∩ Ici (wO (p.i - 1)) := by
    simpa only [add_sub_cancel_right] using
      pM8 p jD le_rfl hT hd.le ixV fX8
  have l1E : 0 < wO p.i := by unfold wO; positivity
  let short := O.ecp (wO p.i) l1E aFL.le
  have tO : short.H ≤ O.H := aFL.le
  have l1F : Icc (origin + s / scale - sigma / H) (origin + s / scale) ⊆
      abg short ∩ Ici (wO (p.i - 1)) := by
    intro t ht
    exact ⟨⟨(ko ht).1.1, by
      change t < wO p.i
      linarith only [ht.2, aMu, hd]⟩, (ko ht).2⟩
  have ae8 : apl F (abg short) nO :=
    (old.jSP aqL akr).restrict (fun t ht =>
      ⟨adG.fXE tO ht, ht⟩)
  have aar := jU1 U e s hs g D d7 yA q hR hscalar
  have ixW : ∀ y ∈ (F.metric (origin + s / scale)).ball (e.forward s hs q.val) r,
      (F.connection (origin + s / scale)).aF y ≤ 2 * H := by
    intro y hy
    exact (aar y (hy.trans_le (ENNReal.ofReal_le_ofReal hrR))).trans dBE
  have hv := search H l1z (sigma / H) r hH l1A a1V hr oW
    hroot ecG dEY byH aed hrd af3 F short
    (tO.trans dFh) (old.cnD tO) admissible amQ
    (policy.cnD tO) (scales.cnD tO) ae8
    (fun t ht => overlap t ⟨adG.fXE tO ht.1, ht.2⟩)
    (origin + s / scale) (by linarith only [aMu, hd]) l1F
    (e.forward s hs q.val) ixW ahL
  have fnG := jU2 U e s hs g d7 q hr hv
  have dTz : k * (r / 2) ^ 3 / 8 = V * Real.sqrt d ^ 3 := by
    dsimp only [r, H]
    rw [ixU]
    dsimp only [V]
    ring
  rw [dTz] at fnG
  exact fnG.trans (measure_mono (fun y hy =>
    hy.trans_le (ENNReal.ofReal_le_ofReal hrR)))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xLw
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p)
    {A alpha B : ℝ} (hA : 1 ≤ A) (aal : 0 < alpha) (hB : 1 ≤ B) :
    ∃ V : ℝ, 0 < V ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO cutoff F O →
        ∀ (C : l5.{u}) (origin scale : ℝ) (I : Set ℝ)
          (U : TopologicalSpace.Opens C.carrier), Qf (U : Set C.carrier) →
        ∀ (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I),
        ∀ d : ℝ, 0 < d → d ≤ nO ^ 2 / (32 * A) →
          origin + s / scale + d ∈ Ico (wO p.i) O.H →
        ∀ (g : RiemannianMetric 3 U) (D : aO g),
          (∀ y : U, ∀ v w : Qi (𝓡 3) y,
            g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w)) →
          (∀ y : U, D.aF y =
            (F.connection (origin + s / scale)).aF (e.forward s hs y.val)) →
        ∀ q : U,
          (∀ y ∈ g.ball q (Real.sqrt (alpha * d) / (4 * A)),
            D.aF y ≤ 4 * B / d) →
          (¬ auT F (origin + s / scale) (e.forward s hs q.val) ∨
            ∃ hT : origin + s / scale ∈ F.lG,
              ∀ [Nonempty (F.slice (origin + s / scale)).carrier],
                ∃ i : Fin (F.event (origin + s / scale) hT).w6,
                  (connectedComponent (e.forward s hs q.val) ∩
                    ((F.event (origin + s / scale) hT).caps i).carrier).Nonempty) →
          ENNReal.ofReal (V * Real.sqrt d ^ 3) ≤
            m7 g (g.ball q ((Real.sqrt (alpha * d) / (4 * A)) / 2)) := by
  obtain ⟨k, sigma, lambda, hk, _hsigma, aaY, _hlambdaSmall, z9⟩ :=
    xJT P S N p hp
  obtain ⟨M, hM, _hMone, _hMB, aSb⟩ :=
    l1D hA aal hB aaY
  let V := k * lambda ^ 3 / (64 * Real.sqrt M ^ 3)
  have hV : 0 < V := by dsimp only [V]; positivity
  have agt : 0 < A := zero_lt_one.trans_le hA
  refine ⟨V, hV, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, ecA⟩ := z9 nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O inputs C origin scale I U hcompact e s hs d hd aRM aMu
    g D d7 yA q hscalar ahL
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let H := M / d
  let r := lambda / Real.sqrt H
  let R := Real.sqrt (alpha * d) / (4 * A)
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨hH, oW, hr, hrR, dBE, ixU⟩ := aSb d nO hd aqL aRM
  obtain ⟨_hduration, _hr, _hrNext, ixA, volume⟩ := ecA H hH oW
  have ixV : d ≤ nO ^ 2 / 32 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * A)).mp aRM
    nlinarith only [h, hA, hd]
  have ko : Icc (origin + s / scale - sigma / H) (origin + s / scale) ⊆
      abg O ∩ Ici (wO (p.i - 1)) := by
    simpa only [add_sub_cancel_right] using
      pM8 p aqL akr aMu hd.le ixV ixA
  have aar := jU1 U e s hs g D d7 yA q hR hscalar
  have ixW : ∀ y ∈ (F.metric (origin + s / scale)).ball (e.forward s hs q.val) r,
      (F.connection (origin + s / scale)).aF y ≤ 2 * H := by
    intro y hy
    exact (aar y (hy.trans_le (ENNReal.ofReal_le_ofReal hrR))).trans dBE
  have hv := volume F O inputs (origin + s / scale) ko (e.forward s hs q.val)
    ixW ahL
  have fnG := jU2 U e s hs g d7 q hr hv
  have dTz : k * (r / 2) ^ 3 / 8 = V * Real.sqrt d ^ 3 := by
    dsimp only [r, H]
    rw [ixU]
    dsimp only [V]
    ring
  rw [dTz] at fnG
  exact fnG.trans (measure_mono (fun y hy =>
    hy.trans_le (ENNReal.ofReal_le_ofReal hrR)))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xqk
    {S : afB.{u}}
    {B : aG5.{u} S.setup.C} {p : afC S.constants}
    {F : kW.{u}} {O : adG F} {W : al9 F}
    {H : apc W} {base Q r A aGF tau K L a R rho : ℝ} {N : ℕ}
    {center : (F.slice base).carrier}
    (data : bGn S B p O H base Q r A aGF tau K L a R rho N center) :
    let U := bJz F base Q A center
    let e := cu4 H U data.time data.cylinder
    ∀ s hs (z : U) (v w : TangentSpace (𝓡 3) z),
      (data.flow.metric s).inner z v w = e.abL s hs z.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z w) := by
  dsimp only
  intro s hs z v w
  exact (data.metric s hs z v w).trans
    ((gHt H _ data.time data.cylinder).2
      s hs z.val z.property _ _).symm
theorem xqh
    {X : Type v} [Qb X] [Qc E X] [Qd (𝓡 3) ∞ X]
    {Y : ℕ → Type u} [∀ k, Qb (Y k)] [∀ k, Qc E (Y k)]
    [∀ k, Qd (𝓡 3) ∞ (Y k)]
    {M : ℕ → Type w} [∀ k, Qb (M k)] [∀ k, Qc E (M k)]
    [∀ k, Qd (𝓡 3) ∞ (M k)]
    (g : RiemannianMetric 3 X) (gY : ∀ k, RiemannianMetric 3 (Y k))
    (gM : ∀ k, RiemannianMetric 3 (M k))
    (V : ℕ → Set X) (hV : ∀ k, IsOpen (V k)) (hmono : Monotone V)
    (hcover : (⋃ k, V k) = univ)
    (j : ∀ k, Qp (𝓡 3) (𝓡 3) (Y k) (M k) ∞)
    (hj : ∀ k, (j k).source = univ)
    (d7 : ∀ k z (v w : Qi (𝓡 3) z),
      (gY k).inner z v w = (gM k).inner (j k z)
        (mfderiv (𝓡 3) (𝓡 3) (j k) z v) (mfderiv (𝓡 3) (𝓡 3) (j k) z w))
    (phi : ∀ k, Qp (𝓡 3) (𝓡 3) X (Y k) ∞)
    (hsource : ∀ k, (phi k).source = V k) (f : ∀ k, X → M k)
    (xg : ∀ k x, x ∈ V k → j k (phi k x) = f k x)
    (c : ℕ → Qp (𝓡 3) (𝓡 3) X E ∞)
    (qO : ∀ i m K, Qf K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((gM k).c7 (f k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K) :
    ∀ i m K, Qf K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((gY k).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K := by
  intro i m K hK hKU
  have hC : Qf ((c i).symm '' K) :=
    hK.image_of_continuousOn ((c i).symm.contMDiffOn_toFun.continuousOn.mono hKU)
  obtain ⟨k0, hk0⟩ := hC.elim_directed_cover V hV
    (by rw [hcover]; exact subset_univ _) hmono.directed_le
  apply (qO i m K hK hKU).congr
  filter_upwards [eventually_ge_atTop k0] with k hk y hy
  have w7 : (c i).symm y ∈ (phi k).source := by
    rw [hsource k]
    exact hmono hk (hk0 ⟨y, hy, rfl⟩)
  exact (xrj (gY k) (gM k) (j k) (hj k)
    (d7 k) (phi k) (f k) (fun x hx => xg k x ((hsource k) ▸ hx))
    (c i) (hKU hy) w7).2 m |>.symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem xre
    {S : afB.{u}}
    {B : aG5.{u} S.setup.C} {p : afC S.constants}
    {F : kW.{u}} {O : adG F} {W : al9 F}
    {H : apc W} {base Q r A aGF tau K L a R rho : ℝ} {N : ℕ}
    {center : (F.slice base).carrier}
    (data : bGn S B p O H base Q r A aGF tau K L a R rho N center)
    (kB : 0 < tau) :
    let U := bJz F base Q A center
    let h : RiemannianMetric 3 (F.slice base).carrier :=
      M13.ado (F.metric base) Q data.original.iO
    let C := Poincare.atD E center
    letI := bT2 h center
    ∃ j : PartialDiffeomorph (𝓡 3) (𝓡 3) U C ∞,
      j.source = univ ∧ j.target = Metric.ball ⟨center, mem_connectedComponent⟩ A ∧
      (∀ z : U, (j z).val = z.val) ∧ j data.point = ⟨center, mem_connectedComponent⟩ ∧
      ∀ z (v w : TangentSpace (𝓡 3) z),
        (data.flow.metric 0).inner z v w = (h.aFF center).inner (j z)
          (mfderiv (𝓡 3) (𝓡 3) j z v) (mfderiv (𝓡 3) (𝓡 3) j z w) := by
  let U := bJz F base Q A center
  let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
  let e := cu4 H U data.time data.cylinder
  have he := gHt H U data.time data.cylinder
  have hm (z : U) (v w : TangentSpace (𝓡 3) z) :
      (data.flow.metric 0).inner z v w = e.abL 0 h0 z.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z w) :=
    (data.metric 0 h0 z v w).trans (he.2 0 h0 z.val z.property _ _).symm
  have hn (z : U) : (data.flow.connection 0).iQ z =
      (F.connection (base + 0 / Q)).iQ (e.forward 0 h0 z.val) / Q := by
    rw [congrFun (he.1 0 h0) z, H.dqx]
    exact data.norm 0 h0 z
  exact xrb center data.point data.pF3 e h0
    (data.flow.metric 0) (data.terminal h0).2.2
    (jTg U data.point e h0 data.flow hm hn).1
section Family
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C) (p : afC S.constants)
  (F : ℕ → kW.{u}) (O : ∀ k, adG (F k))
  (W : ∀ k, al9 (F k)) (H : ∀ k, apc (W k))
  (base Q r A aGF tau K L R rho : ℕ → ℝ) (N : ℕ → ℕ)
  (center : ∀ k, ((F k).slice (base k)).carrier)
  (data : ∀ k j, j ≤ k → bGn S B p (O k) (H k)
    (base k) (Q k) (r k) (A j) (aGF j) (tau j) (K j) (L j)
    ((j : ℝ) + 1) (R j) (rho j) (N j) (center k))
local notation "M" => (fun k : ℕ => Poincare.atD E (center k))
local notation "gPhysical" => (fun k : ℕ =>
  M13.ado (kW.metric (F k) (base k)) (Q k)
    (rJ.iO (bGn.original (data k 0 (Nat.zero_le k)))))
local notation "g" => (fun k : ℕ =>
  RiemannianMetric.aFF (gPhysical k) (center k))
local notation "point" => (fun k : ℕ => (Subtype.mk (center k) mem_connectedComponent : M k))
variable {X : Type v} [Qb X] [Qc E X]
  [Qd (𝓡 3) ∞ X] [T3Space X]
  (nu : ℕ → ℕ) (V : ℕ → Set X) (pX : X)
  (f : ∀ k : ℕ, X → Poincare.atD E (center (nu k)))
theorem xqg
    (hnu : StrictMono nu) (kB : ∀ j, 0 < tau j)
    (hA : ∀ s : ℝ, 0 < s → ∃ j, s ≤ A j)
    (hV : ∀ k, IsOpen (V k)) (hmono : Monotone V)
    (hcompact : ∀ j, IsCompact (closure (V j))) (hpX : ∀ j, pX ∈ V j)
    (apj : ∀ k, Topology.IsOpenEmbedding (fun x : V k => f k x) ∧
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f k) (V k))
    (hbase : ∀ k, f k pX = point (nu k))
    (c : ℕ → PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (e : ∀ k, ℕ → E → M (nu k)) (bound : ℕ → ℝ)
    (hbound : letI : ∀ k, MetricSpace (M k) :=
        fun k => bT2 (gPhysical k) (center k)
      ∀ k i z, z ∈ (c i).target → dist (point (nu k)) (e k i z) ≤ bound i)
    (akM : letI : ∀ k, MetricSpace (M k) :=
        fun k => bT2 (gPhysical k) (center k)
      ∀ i C, IsCompact C → C ⊆ (c i).target → TendstoUniformlyOn
        (fun k z => dist (f k ((c i).symm z)) (e k i z)) (fun _ => 0) atTop C) :
    ∃ J lambda : ℕ → ℕ, StrictMono lambda ∧
      ∃ available : ∀ k : ℕ, J k ≤ nu (lambda k),
      ∃ j : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3)
          (bJz (F (nu (lambda k))) (base (nu (lambda k)))
            (Q (nu (lambda k))) (A (J k)) (center (nu (lambda k)))) (M (nu (lambda k))) ∞,
        (∀ k, (j k).source = univ) ∧
        (∀ k, (j k).target = (g (nu (lambda k))).ball (point (nu (lambda k))) (A (J k))) ∧
        (∀ k z, (j k z).val = z.val) ∧
        (∀ k, j k (data (nu (lambda k)) (J k) (available k)).point = point (nu (lambda k))) ∧
        (∀ k z (v w : TangentSpace (𝓡 3) z),
          ((data (nu (lambda k)) (J k) (available k)).flow.metric 0).inner z v w =
            (g (nu (lambda k))).inner (j k z)
            (mfderiv (𝓡 3) (𝓡 3) (j k) z v) (mfderiv (𝓡 3) (𝓡 3) (j k) z w)) ∧
        ∃ phi : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) X
            (bJz (F (nu (lambda k))) (base (nu (lambda k)))
              (Q (nu (lambda k))) (A (J k)) (center (nu (lambda k)))) ∞,
          (∀ k, (phi k : X → _) = (j k).symm ∘ f (lambda k)) ∧
          (∀ k, (phi k).source = V k) ∧
          (∀ (k : ℕ) (x : X), x ∈ V k → j k (phi k x) = f (lambda k) x) ∧
          ∀ k, phi k pX = (data (nu (lambda k)) (J k) (available k)).point := by
  classical
  let : ∀ k, MetricSpace (M k) :=
    fun k => bT2 (gPhysical k) (center k)
  let : Nonempty X := ⟨pX⟩
  choose radius aao w7 using fun j =>
    xrf c aJM (fun k => M (nu k))
      (fun k => point (nu k)) f e bound hbound akM (hcompact j)
  choose J hJ using fun j => hA (radius j + 1) (by linarith [aao j])
  have agz (j : ℕ) : ∀ᶠ k in atTop,
      J j ≤ nu k ∧ MapsTo (f k) (closure (V j))
        (Metric.ball (point (nu k)) (A (J j))) := by
    filter_upwards [hnu.tendsto_atTop.eventually (eventually_ge_atTop (J j)), w7 j]
      with k hk hc
    refine ⟨hk, fun x hx => ?_⟩
    exact Metric.ball_subset_ball (by linarith [hJ j]) (hc hx)
  obtain ⟨lambda, aaY, aeG⟩ :=
    Poincare.dBC agz
  let available := fun k => (aeG k k le_rfl).1
  let selected := fun k => data (nu (lambda k)) (J k) (available k)
  choose j hsource htarget aAx hpoint d7 using
    fun k => xre (selected k) (kB (J k))
  have dAB (k : ℕ) : (j k).target =
      (g (nu (lambda k))).ball (point (nu (lambda k))) (A (J k)) :=
    (htarget k).trans (fXc (gPhysical (nu (lambda k)))
      (center (nu (lambda k))) (point (nu (lambda k))) (A (J k))).1
  have yQ (k : ℕ) :
      ∃ phi : PartialDiffeomorph (𝓡 3) (𝓡 3) X
          (bJz (F (nu (lambda k))) (base (nu (lambda k)))
            (Q (nu (lambda k))) (A (J k)) (center (nu (lambda k)))) ∞,
        (phi : X → _) = (j k).symm ∘ f (lambda k) ∧ phi.source = V k ∧
        (∀ x ∈ V k, j k (phi x) = f (lambda k) x) ∧ phi pX = (selected k).point := by
    have hsubset : V k ⊆ V (lambda k) := hmono (aaY.id_le k)
    have aQ8 : Topology.IsOpenEmbedding (fun x : V k => f (lambda k) x) :=
      (apj (lambda k)).1.comp
        (Topology.IsOpenEmbedding.inclusion hsubset ((hV k).preimage continuous_subtype_val))
    have hcap : MapsTo (f (lambda k)) (V k) (j k).target := by
      rw [htarget k]
      exact fun x hx => (aeG k k le_rfl).2 (subset_closure hx)
    obtain ⟨phi, jw, hdom, xg, agZ⟩ := xrg
      (j k) (hsource k) (hV k) (f (lambda k)) aQ8
      (fun x => (apj (lambda k)).2 ⟨x.val, hsubset x.property⟩) hcap
    exact ⟨phi, jw, hdom, xg,
      agZ pX (hpX k) (selected k).point ((hbase (lambda k)).trans (hpoint k).symm)⟩
  choose phi jw hdom xg agZ using yQ
  exact ⟨J, lambda, aaY, available, j, hsource, dAB, aAx, hpoint, d7,
    phi, jw, hdom, xg, agZ⟩
end Family
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xqi
    (S : afB.{u})
    (B : aG5.{u} S.setup.C) (p : afC S.constants)
    (F : ℕ → kW.{u}) (O : ∀ k, adG (F k))
    (W : ∀ k, al9 (F k)) (H : ∀ k, apc (W k))
    (base Q r A aGF tau K L a R rho : ℕ → ℝ) (N : ℕ → ℕ)
    (center : ∀ k, ((F k).slice (base k)).carrier)
    (data : ∀ k, bGn S B p (O k) (H k)
      (base k) (Q k) (r k) (A k) (aGF k) (tau k) (K k) (L k) (a k)
      (R k) (rho k) (N k) (center k))
    {X : Type v} [Qb X] [Qc E X]
    [Qd (𝓡 3) ∞ X] [T2Space X]
    (g : RiemannianMetric 3 X) (D : aO g)
    (V : ℕ → Set X) (pX : X) (hpX : ∀ k, pX ∈ V k)
    (phi : ∀ k, Qp (𝓡 3) (𝓡 3) X
      (bJz (F k) (base k) (Q k) (A k) (center k)) ∞)
    (hsource : ∀ k, (phi k).source = V k)
    (hbase : ∀ k, phi k pX = (data k).point)
    (c : ℕ → Qp (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (qO : ∀ i m K, Qf K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (((data k).flow.metric 0).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K) :
    D.aF pX = 1 := by
  obtain ⟨i, hpi⟩ := aJM pX
  let y := c i pX
  have hy : y ∈ (c i).target := (c i).map_source hpi
  have hleft : (c i).symm y = pX := (c i).left_inv hpi
  let maps := fun k => (c i).symm.trans (phi k)
  have dqt : ∀ᶠ k in atTop, ({y} : Set E) ⊆ (maps k).source := by
    apply Filter.Eventually.of_forall
    intro k z hz
    rcases mem_singleton_iff.mp hz with rfl
    refine ⟨hy, ?_⟩
    change (c i).symm y ∈ (phi k).source
    rw [hleft, hsource k]
    exact hpX k
  have aap (k : ℕ) : maps k y = (data k).point := by
    change phi k ((c i).symm y) = (data k).point
    rw [hleft, hbase k]
  have abE : ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
      |1 - D.aF pX| < eta := by
    intro eta jh
    have yJ := jS7
      (fun k => (data k).flow.connection 0) D maps (c i).symm
      isCompact_singleton (singleton_subset_iff.mpr hy) dqt
      (fun m _hm => qO i m {y} isCompact_singleton (singleton_subset_iff.mpr hy)) jh
    filter_upwards [yJ] with k hk
    have h := hk y (mem_singleton y)
    rw [aap k, (data k).pF9] at h
    simpa only [hleft] using h
  by_contra hne
  have hpos : 0 < |1 - D.aF pX| := abs_pos.mpr (by
    intro heq
    exact hne (by linarith))
  obtain ⟨k, hk⟩ := (abE _ hpos).exists
  exact (lt_irrefl _) hk
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
section Family
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C) (p : afC S.constants)
  (F : ℕ → kW.{u}) (O : ∀ k, adG (F k))
  (W : ∀ k, al9 (F k)) (H : ∀ k, apc (W k))
  (base Q r A aGF tau K L R rho : ℕ → ℝ) (N : ℕ → ℕ)
  (center : ∀ k, ((F k).slice (base k)).carrier)
  (data : ∀ k j, j ≤ k → bGn S B p (O k) (H k)
    (base k) (Q k) (r k) (A j) (aGF j) (tau j) (K j) (L j)
    ((j : ℝ) + 1) (R j) (rho j) (N j) (center k))
  (jD : ∀ j, 0 < rho j)
local notation "M" => (fun k : ℕ => Poincare.atD E (center k))
local notation "gPhysical" => (fun k : ℕ =>
  M13.ado (kW.metric (F k) (base k)) (Q k)
    (rJ.iO (bGn.original (data k 0 (Nat.zero_le k)))))
local notation "gSource" => (fun k : ℕ =>
  RiemannianMetric.aFF (gPhysical k) (center k))
local notation "e" => (fun (k j : ℕ) (hjk : j ≤ k) => bGn.maps (data k j hjk))
local notation "point" => (fun k : ℕ => (Subtype.mk (center k) mem_connectedComponent : M k))
theorem xq8
    {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (𝓡 3) ∞ X] [T2Space X]
    (g0 : RiemannianMetric 3 X) (D0 : aO g0)
    (nu : ℕ → ℕ) (hnu : StrictMono nu)
    (f0 : ℕ → PartialDiffeomorph (𝓡 3) (𝓡 3) E X ∞)
    {B0 : ℝ} (hnorm : ∀ x, D0.iQ x ≤ B0) :
    letI : ∀ k, MetricSpace (M k) :=
      fun k => bT2 (gPhysical k) (center k)
    let label := b2o N
    let U := fun i => aYc (rho (label i).1)
    letI : ∀ i, Nonempty (U i) := fun i => ⟨bDq (jD (label i).1)⟩
    let total := fun k i => btV jD e k (label i).1 (label i).2
    (∀ i, (f0 i).source = U i) →
    (∀ i m C, IsCompact C → C ⊆ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((gSource (nu k)).c7
        (adN.aeT (fun i => (U i : Set E))
          (fun i => (U i).isOpen) (total (nu k) i))))
      (iteratedFDeriv ℝ m (g0.c7 (f0 i))) atTop C) →
    let K0 := max 1 (3 * B0)
    1 ≤ K0 ∧ ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
      ∀ z ∈ ((F (nu k)).metric (base (nu k))).ball (center (nu k)) (a / Real.sqrt (Q (nu k))),
        ((F (nu k)).connection (base (nu k))).aF z ≤ (2 * K0) * Q (nu k) := by
  classical
  let : ∀ k, MetricSpace (M k) :=
    fun k => bT2 (gPhysical k) (center k)
  let label := b2o N
  let U := fun i => aYc (rho (label i).1)
  let : ∀ i, Nonempty (U i) := fun i => ⟨bDq (jD (label i).1)⟩
  let total := fun k i => btV jD e k (label i).1 (label i).2
  dsimp only
  intro bmh qO
  let K0 := max 1 (3 * B0)
  have hK0 : 0 < K0 := zero_lt_one.trans_le (le_max_left _ _)
  have hscalar (x : X) : D0.aF x ≤ K0 :=
    (le_abs_self _).trans ((D0.glG x).trans
      ((mul_le_mul_of_nonneg_left (hnorm x) (by norm_num : (0 : ℝ) ≤ 3)).trans
        (le_max_right _ _)))
  have apj := jTh jD e
    (fun k j hjk i => ((data k j hjk).geometry i).1)
    (fun k j hjk i => ((data k j hjk).geometry i).2)
  choose f hf hsource htarget using fun i k => xri
    U i (total k i) (apj k (label i).1 (label i).2).1
      (apj k (label i).1 (label i).2).2
  let D : ∀ k, aO (gSource k) := fun k => (gSource k).abj
  have hzero (k : ℕ) : e k 0 (Nat.zero_le k) 0 (bDq (jD 0)) = point k :=
    (data k 0 (Nat.zero_le k)).zero
  have aV7 (a : ℝ) (_ha : 0 < a) : ∃ j : ℕ, a ≤ (j : ℝ) + 1 := by
    obtain ⟨j, hj⟩ := exists_nat_gt a
    exact ⟨j, by linarith⟩
  have hcover (k j : ℕ) (hjk : j ≤ k) : Metric.ball (point k) ((j : ℝ) + 1) ⊆
      ⋃ i, e k j hjk i '' ew0 (rho j) := by
    obtain ⟨core, _hcore, gHq, hcover⟩ := (data k j hjk).cores
    have lP : core = ew0 (rho j) := Set.ext gHq
    rwa [lP] at hcover
  have bgX := (pF4 jD e point hzero
    (fun j : ℕ => (j : ℝ) + 1) aV7 hcover).2
  refine ⟨le_max_left _ _, ?_⟩
  intro a ha
  obtain ⟨s, core, _hcoreEq, hcompact, w7⟩ := bgX a ha
  let C := fun i => (Subtype.val : U i → E) '' core i
  have hCU (i : ℕ) : C i ⊆ U i := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have a1D (i : ℕ) (hi : i ∈ s) : IsCompact (C i) :=
    (hcompact i hi).image continuous_subtype_val
  have cF3 : ∀ᶠ k in atTop, ∀ i ∈ s, ∀ z ∈ C i,
      |(D (nu k)).aF (f i (nu k) z) - D0.aF (f0 i z)| < K0 := by
    apply (Filter.eventually_all_finset s).mpr
    intro i hi
    apply jS7 (fun k => D (nu k)) D0
      (fun k => f i (nu k)) (f0 i) (a1D i hi)
    · rw [bmh]
      exact hCU i
    · exact Eventually.of_forall (fun k => by rw [hsource]; exact hCU i)
    · intro m _hm
      simpa only [hf] using qO i m (C i) (a1D i hi) (hCU i)
    · exact hK0
  filter_upwards [hnu.tendsto_atTop.eventually w7, cF3] with k hk he z hz
  have hz' : z ∈ (RiemannianMetric.ball (gPhysical (nu k)) (center (nu k)) a) := by
    rw [eUQ]
    exact hz
  rw [← (fXc (gPhysical (nu k)) (center (nu k)) (point (nu k)) a).2.1]
    at hz'
  obtain ⟨y, hy, hyz⟩ := hz'
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hk hy)
  obtain ⟨his, x, hx, hxy⟩ := mem_iUnion.mp hi
  have hfx : f i (nu k) x.val = y := by
    rw [hf, adN.a6H]
    exact hxy
  have yJ := (abs_lt.mp (he i his x.val ⟨x, hx, rfl⟩)).2
  rw [hfx, xrh
    ((F (nu k)).metric (base (nu k))) ((F (nu k)).connection (base (nu k)))
    (Q (nu k)) (data (nu k) 0 (Nat.zero_le _)).original.iO (center (nu k)), hyz]
    at yJ
  apply (div_le_iff₀ (data (nu k) 0 (Nat.zero_le _)).original.iO).mp
  linarith [hscalar (f0 i x.val)]
end Family
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {S : afB.{u}}
  {B : aG5.{u} S.setup.C} {p : afC S.constants}
  {F : kW.{u}} {O : adG F} {W : al9 F}
  {H : apc W} {base Q r A aGF tau K L a R rho : ℝ} {N : ℕ}
  {center : (F.slice base).carrier}
  (data : bGn S B p O H base Q r A aGF tau K L a R rho N center)
  (h0 : (0 : ℝ) ∈ Icc (-tau) 0)
theorem xrE (i : Fin (N + 1))
    (x : aYc rho) :
    (⟨base, (data.maps i x).val⟩ : (t : ℝ) × (F.slice t).carrier) =
      ⟨base + 0 / Q, H.history.forward (base + 0 / Q) (data.time 0 h0)
        (data.cylinder.forward 0 h0 ((data.cover.chart i).chart x.val).val)⟩ := by
  let U := bJz F base Q A center
  let z : U := (data.cover.chart i).chart x.val
  let j := bXS U data.point
    (cu4 H U data.time data.cylinder) h0
  have hmap := pGa H U data.time data.cylinder
    data.point h0
  have hpoint := congrArg
    (fun q : (t : ℝ) × (U → (F.slice t).carrier) =>
      (⟨q.1, q.2 z⟩ : (t : ℝ) × (F.slice t).carrier)) hmap
  have hj : j z = (data.maps i x).val :=
    ((data.terminal h0).2.2 z).trans (data.projection i x).symm
  change (⟨base, j z⟩ : (t : ℝ) × (F.slice t).carrier) = _ at hpoint
  rw [hj] at hpoint
  exact hpoint
theorem xrB :
    let physical : Poincare.atD E center →
        (F.slice (base + 0 / Q)).carrier := fun z => by
      simpa only [zero_div, add_zero] using z.val
    ∀ (i : Fin (N + 1)) (x : aYc rho),
      physical (data.maps i x) = H.history.forward (base + 0 / Q) (data.time 0 h0)
        (data.cylinder.forward 0 h0 ((data.cover.chart i).chart x.val).val) := by
  let physical : Poincare.atD E center →
      (F.slice (base + 0 / Q)).carrier := fun z => by
    simpa only [zero_div, add_zero] using z.val
  dsimp only
  intro i x
  have hcast : (⟨base + 0 / Q, physical (data.maps i x)⟩ : (t : ℝ) × (F.slice t).carrier) =
      ⟨base, (data.maps i x).val⟩ := by
    apply Sigma.ext
    · simp only [zero_div, add_zero]
    · dsimp only [physical]
      exact cast_heq _ _
  have hs := hcast.trans (xrE data h0 i x)
  exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private theorem xto {tau D : ℝ} (kB : 0 < tau)
    {U : Set E} (hU : IsOpen U) (f : ℝ × E → V)
    (hf : Qq ℝ ∞ f (Icc (-tau) 0 ×ˢ U))
    (hbound : ∀ t ∈ Ioo (-(tau / 2)) 0, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ 1 f (t, x)‖ ≤ D) :
    ∀ t ∈ Ioo (-(tau / 2)) 0, ∀ x ∈ U,
      ‖f (t, x) - f (0, x)‖ ≤ D * |t| := by
  intro t ht x hx
  have hopen : Qq ℝ ∞ f (Ioo (-tau) 0 ×ˢ U) :=
    hf.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))
  have afe : Qo (fun s : ℝ => f (s, x)) (Icc t 0) :=
    hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨⟨by linarith [ht.1, hs.1], hs.2⟩, hx⟩)
  have hderiv (s : ℝ) (hs : s ∈ Ico t 0) :
      HasDerivWithinAt (fun u : ℝ => f (u, x))
        (fderiv ℝ f (s, x) (1, 0)) (Ici s) s := by
    have hp : (s, x) ∈ Ioo (-tau) 0 ×ˢ U :=
      ⟨⟨by linarith [ht.1, hs.1], hs.2⟩, hx⟩
    have hd := (hopen.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds hp)).differentiableAt
      (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))).hasDerivWithinAt
  have hnorm (s : ℝ) (hs : s ∈ Ico t 0) :
      ‖fderiv ℝ f (s, x) (1, 0)‖ ≤ D := by
    have hb : ‖fderiv ℝ f (s, x)‖ ≤ D := by
      simpa only [norm_iteratedFDeriv_one] using
        hbound s ⟨ht.1.trans_le hs.1, hs.2⟩ x hx
    have hn : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp
    exact ((fderiv ℝ f (s, x)).le_opNorm (1, 0)).trans
      (by simpa only [hn, mul_one] using hb)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    afe hderiv hnorm 0 ⟨ht.2.le, le_rfl⟩
  calc
    _ = ‖f (0, x) - f (t, x)‖ := norm_sub_rev _ _
    _ ≤ D * (0 - t) := h
    _ = D * |t| := by rw [zero_sub, abs_of_neg ht.2]
theorem jTi (j : ℕ)
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {tau R L eta rho : ℝ} (kB : 0 < tau) (jD : 0 < rho)
    (atx : 2 * rho < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * rho →
      ((13 * max (4 * L / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L / 3) 1) * s ^ 2)) ≤ 3)
    (F0 : {k : ℕ // j ≤ k} → kW.{u})
    (O : ∀ a, adG (F0 a))
    (W : ∀ a, al9 (F0 a))
    (H : ∀ a, apc (W a))
    (C0 : {k : ℕ // j ≤ k} → l5.{u})
    (base Q nO : {k : ℕ // j ≤ k} → ℝ)
    (U : ∀ a, Opens (C0 a).carrier)
    (e : ∀ a, abI (H a).generalized (C0 a)
      (base a) (Q a) (Icc (-tau) 0) (U a : Set (C0 a).carrier))
    (F : ∀ a, bY 3 (U a) (Icc (-tau) 0))
    (C : ∀ a, bm7 ((F a).metric 0) R)
    (aMv : ∀ᶠ a in Filter.comap
        (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
      cCj S B p (O a) (H a) (U a) (e a) (F a)
        (τ := tau) (base := base a) (Q := Q a) (nO := nO a)
        (R := R) (L := L) (eta := eta) (C a))
    (f0 : ℕ → E → V)
    (yA : ∀ a, EqOn (f0 a.val)
      (((F a).metric 0).c7 (C a).chart)
      (Metric.ball 0 (rho / 2))) :
    let f := brn j (fun a => (U a : Type u)) F C f0
    (∀ᶠ k in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ Metric.ball (0 : E) (rho / 2), ∀ v,
      eci (13 * max (4 * L / 3) 1) tau * ‖v‖ ^ 2 ≤ f k (t, x) v v) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in atTop,
        ∀ t ∈ Ioo (-(tau / 2)) 0, ∀ x ∈ Metric.ball (0 : E) (rho / 2),
          ‖f k (t, x) - f0 k x‖ ≤ D * |t| := by
  let f := brn j (fun a => (U a : Type u)) F C f0
  let l := Filter.comap (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop
  have z8 := Filter.eventually_comap.mp (lWN
    l S B p P kB F0 O W H C0 base Q nO U e F C aMv)
  have kq : 0 < 13 * max (4 * L / 3) 1 :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hball : Metric.ball (0 : E) (rho / 2) ⊆ Metric.closedBall 0 rho :=
    (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
  constructor
  · filter_upwards [z8, eventually_ge_atTop j] with k hk hjk t ht x hx v
    rw [ew3 j (fun a => (U a : Type u)) F C f0 hjk]
    exact ((C ⟨k, hjk⟩).gHB kB kq.le (F ⟨k, hjk⟩)
      atx cQ (hk ⟨k, hjk⟩ rfl) ht
      (Metric.closedBall_subset_closedBall (by linarith) (hball hx)) v).1
  · obtain ⟨D, hD, hbound⟩ := (ivp j S B p P
      kB jD atx cQ F0 O W H C0 base Q nO U e F C aMv f0 yA).2 1
    refine ⟨D, hD, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop j] with k hk hjk
    have hsmooth : ContDiffOn ℝ ∞ (f k)
        (Icc (-tau) 0 ×ˢ Metric.ball (0 : E) (rho / 2)) := by
      dsimp only [f]
      rw [ew3 j (fun a => (U a : Type u)) F C f0 hjk]
      exact (rH.bdY (F ⟨k, hjk⟩)
        Metric.isOpen_ball (C ⟨k, hjk⟩).smooth).mono
          (prod_mono (Subset.refl _) (Metric.ball_subset_ball (by linarith)))
    have hz : ∀ x ∈ Metric.ball (0 : E) (rho / 2), f k (0, x) = f0 k x := by
      intro x hx
      dsimp only [f]
      rw [ew3 j (fun a => (U a : Type u)) F C f0 hjk]
      exact (yA ⟨k, hjk⟩ hx).symm
    intro t ht x hx
    rw [← hz x hx]
    exact xto kB Metric.isOpen_ball (f k) hsmooth
      (fun s hs y hy => hk s hs y (hball hy)) t ht x hx
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
theorem xqC
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold (𝓡 3) ∞ (M k)]
    (g : ∀ k, RiemannianMetric 3 (M k))
    (rho tau R L eta : ℕ → ℝ) (N : ℕ → ℕ)
    (jD : ∀ j, 0 < rho j) (kB : ∀ j, 0 < tau j)
    (atx : ∀ j, 2 * rho j < R j)
    (cQ : ∀ j, ∀ s : ℝ, |s| ≤ 2 * rho j →
      ((13 * max (4 * L j / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L j / 3) 1) * s ^ 2)) ≤ 3)
    (F0 : ∀ j, {k : ℕ // j ≤ k} → kW.{u})
    (O : ∀ j a, adG (F0 j a))
    (W : ∀ j a, al9 (F0 j a))
    (H : ∀ j a, apc (W j a))
    (C0 : ∀ j, {k : ℕ // j ≤ k} → l5.{u})
    (base Q nO : ∀ j, {k : ℕ // j ≤ k} → ℝ)
    (source : ∀ j a, Opens (C0 j a).carrier)
    (cyl : ∀ j a, abI (H j a).generalized (C0 j a)
      (base j a) (Q j a) (Icc (-tau j) 0) (source j a : Set (C0 j a).carrier))
    (F : ∀ j a, bY 3 (source j a) (Icc (-tau j) 0))
    (C : ∀ j a, Fin (N j + 1) → bm7 ((F j a).metric 0) (R j))
    (aMv : ∀ j i, ∀ᶠ a in Filter.comap
        (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
      cCj S B p (O j a) (H j a) (source j a) (cyl j a) (F j a)
        (τ := tau j) (base := base j a) (Q := Q j a) (nO := nO j a)
        (R := R j) (L := L j) (eta := eta j) (C j a i))
    (e : ∀ k j, j ≤ k → Fin (N j + 1) → aYc (rho j) → M k)
    (hopen : ∀ k j hjk i, Topology.IsOpenEmbedding (e k j hjk i))
    (hsmooth : ∀ k j hjk i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k j hjk i))
    (hdist : ∀ k j hjk i x y,
      (1 / 2 : ℝ) * dist x y ≤ dist (e k j hjk i x) (e k j hjk i y) ∧
        dist (e k j hjk i x) (e k j hjk i y) ≤ (3 / 2 : ℝ) * dist x y)
    (point : ∀ k, M k) (jTr : ℕ → ℝ)
    (hzero : ∀ k, e k 0 (Nat.zero_le k) 0 (bDq (jD 0)) = point k)
    (hbase : ∀ k j hjk i x, dist (point k) (e k j hjk i x) ≤ jTr j)
    (d7 : ∀ k j hjk i (x : aYc (rho j))
      (v w : TangentSpace (𝓡 3) x),
      (g k).inner (e k j hjk i x)
        (mfderiv (𝓡 3) (𝓡 3) (e k j hjk i) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e k j hjk i) x w) =
      ((F j ⟨k, hjk⟩).metric 0).inner ((C j ⟨k, hjk⟩ i).chart x.val)
        (mfderiv (𝓡 3) (𝓡 3)
          (fun y : aYc (rho j) =>
            (C j ⟨k, hjk⟩ i).chart y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (fun y : aYc (rho j) =>
            (C j ⟨k, hjk⟩ i).chart y.val) x w)) :
    let label := b2o N
    let U := fun n => aYc (rho (label n).1)
    letI : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
    let total := fun k n => btV jD e k (label n).1 (label n).2
    let f0 := fun n k => (g k).c7
      (adN.aeT (fun n => (U n : Set E))
        (fun n => (U n).isOpen) (total k n))
    let b2p := fun n => brn (label n).1
      (fun a => (source (label n).1 a : Type u)) (F (label n).1)
      (fun a => C (label n).1 a (label n).2) (f0 n)
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      (∀ n, ∀ᶠ k in atTop, ∃ hjk : (label n).1 ≤ sigma k,
        total (sigma k) n = e (sigma k) (label n).1 hjk (label n).2 ∧
        b2p n (sigma k) = fun z : ℝ × E =>
          ((F (label n).1 ⟨sigma k, hjk⟩).metric z.1).c7
            (C (label n).1 ⟨sigma k, hjk⟩ (label n).2).chart z.2) ∧
      ∃ B0 : ℕ → E → V,
        (∀ n, ContDiffOn ℝ ∞ (B0 n) (U n)) ∧
        (∀ n m K, IsCompact K → K ⊆ U n → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (f0 n (sigma k)))
          (iteratedFDeriv ℝ m (B0 n)) atTop K) ∧
        ∃ aG6 : ℕ → ℝ × E → V,
          (∀ n, ContDiffOn ℝ ∞ (aG6 n)
            (Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E))) ∧
          (∀ n m K, IsCompact K →
            K ⊆ Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E) →
            TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (b2p n (sigma k)))
              (iteratedFDeriv ℝ m (aG6 n)) atTop K) ∧
          ∃ D : ∀ n n', C(U n × U n', ℝ), ∀ n n', TendstoLocallyUniformly
            (fun k (z : U n × U n') =>
              dist (total (sigma k) n z.1) (total (sigma k) n' z.2))
            (D n n') atTop := by
  let label := b2o N
  let U := fun n => aYc (rho (label n).1)
  let : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
  let total := fun k n => btV jD e k (label n).1 (label n).2
  let f0 := fun n k => (g k).c7
    (adN.aeT (fun n => (U n : Set E))
      (fun n => (U n).isOpen) (total k n))
  let b2p := fun n => brn (label n).1
    (fun a => (source (label n).1 a : Type u)) (F (label n).1)
    (fun a => C (label n).1 a (label n).2) (f0 n)
  have apj := jTh jD e hopen hsmooth
  have c0R := lWz jD e hdist
  have mD := (pFZ jD e point jTr
    hzero (fun k j hjk i x y => (hdist k j hjk i x y).2) hbase).2
  have hUR (n : ℕ) : (U n : Set E) ⊆ Metric.ball 0 (R (label n).1) :=
    Metric.ball_subset_ball (by linarith [jD (label n).1, atx (label n).1])
  have hf0 (n k : ℕ) : ContDiffOn ℝ ∞ (f0 n k) (U n) :=
    xtn U (g k)
      (apj k (label n).1 (label n).2).2.contMDiff
  have yA (n : ℕ) (a : {k : ℕ // (label n).1 ≤ k}) :
      EqOn (f0 n a.val)
        (((F (label n).1 a).metric 0).c7
          (C (label n).1 a (label n).2).chart) (U n) := by
    dsimp only [f0, total]
    rw [ech jD e a.property]
    exact gHu U (g a.val)
      ((F (label n).1 a).metric 0)
      (hsmooth a.val (label n).1 a.property (label n).2).contMDiff
      (C (label n).1 a (label n).2).chart
      ((C (label n).1 a (label n).2).smooth.mono (hUR n))
      (d7 a.val (label n).1 a.property (label n).2)
  have hbounds (n : ℕ) := ivp (label n).1 S B p P
    (kB (label n).1) (jD (label n).1) (atx (label n).1) (cQ (label n).1)
    (F0 (label n).1) (O (label n).1) (W (label n).1) (H (label n).1)
    (C0 (label n).1) (base (label n).1) (Q (label n).1) (nO (label n).1)
    (source (label n).1) (cyl (label n).1) (F (label n).1)
    (fun a => C (label n).1 a (label n).2) (aMv (label n).1 (label n).2)
    (f0 n) (yA n)
  have c2O (n k : ℕ) : ContDiffOn ℝ ∞ (b2p n k)
      (Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E)) := by
    apply (xta (label n).1
      (fun a => (source (label n).1 a : Type u)) (F (label n).1)
      (fun a => C (label n).1 a (label n).2) (U n) (hUR n) (f0 n) (hf0 n) k).mono
    intro z hz
    exact ⟨⟨by linarith [hz.1.1, kB (label n).1], hz.1.2.le⟩, hz.2⟩
  have zO (k n : ℕ) : LipschitzWith (3 / 2 : ℝ≥0) (total k n) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (c0R.2 k (label n).1 (label n).2 x y).2
  obtain ⟨sigma, oO, rest⟩ := xsg
    (fun n => (U n : Set E)) (fun n => (U n).isOpen)
    (fun n => tau (label n).1 / 2) total (fun _ => (3 / 2 : ℝ≥0)) zO (by
      intro n n' x y
      exact ⟨max (jTr (label n).1) (rho 0 / 2) +
        max (jTr (label n').1) (rho 0 / 2),
        fun k => mD k (label n).1 (label n).2 x (label n').1 (label n').2 y⟩)
    f0 hf0 (by
      intro n K _hK hKU m
      obtain ⟨D, _hD, hD⟩ := (hbounds n).1 m
      exact ⟨D, hD.mono (fun _ hk x hx => hk x (hKU hx))⟩)
    b2p c2O (by
      intro n K _hK hKU m
      obtain ⟨D, _hD, hD⟩ := (hbounds n).2 m
      refine ⟨D, hD.mono ?_⟩
      intro k hk z hz
      have eKJ : (U n : Set E) ⊆ Metric.closedBall 0 (rho (label n).1) :=
        (Metric.ball_subset_ball (by linarith [jD (label n).1])).trans
          Metric.ball_subset_closedBall
      exact hk z.1 (hKU hz).1 z.2 (eKJ (hKU hz).2))
  refine ⟨sigma, oO, ?_, rest⟩
  intro n
  filter_upwards [oO.tendsto_atTop.eventually (eventually_ge_atTop (label n).1)] with k hk
  exact ⟨hk, ech jD e hk (label n).2,
    ew3 (label n).1
      (fun a => (source (label n).1 a : Type u)) (F (label n).1)
      (fun a => C (label n).1 a (label n).2) (f0 n) hk⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter TopologicalSpace Poincare.Gluing
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
theorem xsX
    (U : ℕ → Opens E) [∀ i, Nonempty (U i)] (i j : ℕ)
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (P : aBn.{u})
    {tau R L eta : ℝ} (kB : 0 < tau) (hUR : (U i : Set E) ⊆ Metric.ball 0 R)
    (F0 : {k : ℕ // j ≤ k} → kW.{u})
    (O : ∀ a, adG (F0 a))
    (W : ∀ a, al9 (F0 a))
    (H : ∀ a, apc (W a))
    (C0 : {k : ℕ // j ≤ k} → l5.{u})
    (base Q nO : {k : ℕ // j ≤ k} → ℝ)
    (source : ∀ a, Opens (C0 a).carrier)
    (cyl : ∀ a, abI (H a).generalized (C0 a)
      (base a) (Q a) (Icc (-tau) 0) (source a))
    (F : ∀ a, bY 3 (source a) (Icc (-tau) 0))
    (C : ∀ a, bm7 ((F a).metric 0) R)
    (aMv : ∀ᶠ a in Filter.comap
        (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
      cCj S B p (O a) (H a) (source a) (cyl a) (F a)
        (L := L) (eta := eta) (nO := nO a) (C a))
    (d7 : ∀ a (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : source a),
      ∀ v w : TangentSpace (𝓡 3) x,
        ((F a).metric s).inner x v w = (cyl a).abL s hs x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : source a → (C0 a).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : source a → (C0 a).carrier) x w))
    (hQ : Tendsto Q (Filter.comap (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop) atTop)
    (f0 : ℕ → E → V) {sigma : ℕ → ℕ} (oO : StrictMono sigma)
    (coeff : ℝ × E → V)
    (G : letI := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (U i).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
      bY 3 (U i) (Icc (-(tau / 4)) 0))
    (hcoeff : letI := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (U i).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
      ∀ t ∈ Icc (-(tau / 4)) 0, ∀ (x : U i) v w,
        (G.metric t).inner x v w = coeff (t, x) v w)
    (nQ : ∀ m K, IsCompact K → K ⊆ Ioo (-(tau / 4)) 0 ×ˢ (U i : Set E) →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m
        (brn j (fun a => (source a : Type u)) F C f0 (sigma k)))
        (iteratedFDeriv ℝ m coeff) atTop K) :
    letI := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (U i).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ t ∈ Icc (-(tau / 4)) 0, ∀ x,
      (G.connection t).aaO x := by
  let index := fun k => dUI j (sigma k)
  let patch := fun k => jTo j
    (fun a => (source a : Type u)) kB F (sigma k)
  let phi := fun (k : ℕ) (x : U i) => (C (index k)).chart x.val
  have jw (k : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (phi k) := by
    intro x
    exact (Poincare.auM (𝓡 3) (U i) x).comp (𝓡 3) _
      ((C (index k)).chart.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        ((C (index k)).source.symm ▸ hUR x.property))
  let seq := fun (k : ℕ) (z : ℝ × E) => ((patch k).metric z.1).c7
    (adN.aeT (fun n => (U n : Set E))
      (fun n => (U n).isOpen) (phi k)) z.2
  have yA (k : ℕ) (t : ℝ) : EqOn (fun x => seq k (t, x))
      (((patch k).metric t).c7 (C (index k)).chart) (U i) :=
    gHu U ((patch k).metric t)
      ((patch k).metric t) (jw k).contMDiff (C (index k)).chart
      ((C (index k)).smooth.mono hUR) (fun _ _ _ => rfl)
  have heq : ∀ᶠ k in atTop, EqOn (seq k)
      (brn j (fun a => (source a : Type u)) F C f0 (sigma k))
      (univ ×ˢ (U i : Set E)) := by
    filter_upwards [pGw j
      (fun a => (source a : Type u)) kB F C f0 oO] with k hk z hz
    exact (yA k z.1 hz.2).trans (congrFun hk z)
  have lWO : ∀ m K, IsCompact K → K ⊆ Ioo (-(tau / 4)) 0 ×ˢ (U i : Set E) →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (seq k))
        (iteratedFDeriv ℝ m coeff) atTop K := by
    intro m K hK hKU
    apply (nQ m K hK hKU).congr
    filter_upwards [heq] with k hk z hz
    have acP : seq k =ᶠ[𝓝 z]
        brn j (fun a => (source a : Type u)) F C f0 (sigma k) := by
      filter_upwards [(isOpen_univ.prod (U i).isOpen).mem_nhds
        (show z ∈ univ ×ˢ (U i : Set E) from ⟨mem_univ _, (hKU hz).2⟩)] with y hy
      exact hk hy
    exact ((acP.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds).symm
  have b1Q := xpD
    (Filter.comap (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop)
    S B p P F0 O W H C0 base Q nO source cyl F C aMv d7 hQ
  have jG : ∀ error : ℝ, 0 < error → ∀ᶠ k in atTop,
      ∀ t ∈ Icc (-(tau / 4)) 0, ∀ (x : source (index k)) (v w : TangentSpace (𝓡 3) x),
        -error ≤ ((patch k).connection t).oH x v w := by
    intro error yJ
    have hnat := Filter.eventually_comap.mp (b1Q error yJ)
    filter_upwards [oO.tendsto_atTop.eventually hnat,
      oO.tendsto_atTop.eventually (eventually_ge_atTop j)] with k hk hjk t ht x v w
    have hindex : (index k).val = sigma k := max_eq_left hjk
    exact hk (index k) hindex t ⟨by linarith [ht.1], ht.2⟩ x v w
  have xtb : letI := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (phi k) := by
    rw [fbg]
    exact jw
  let := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (U i).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  exact xsf
    (fun n => (U n : Set E)) (fun n => (U n).isOpen) (by linarith : -(tau / 4) < 0)
    patch i phi xtb G coeff hcoeff lWO jG
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.av6
variable {G : uO.{u}} {T : ℝ}
  {E : awo G T} {K : aRs E} (e : av6 K)
theorem ybH {epsilon : ℝ}
    (horn : apt E epsilon) (n : ℕ)
    (htail : Subtype.val '' e.tail n ⊆ horn.carrier)
    (b : ℝ) (hb : b < 1) :
    ∃ m, n ≤ m ∧ Subtype.val '' e.tail m ⊆ horn.fnQ b := by
  obtain ⟨k, hk⟩ := e.izg (horn.jVF hb)
  refine ⟨max n k, le_max_left _ _, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  have hyn : y ∈ e.tail n := e.nested (le_max_left _ _) hy
  exact (horn.l2R b (htail ⟨y, hyn, rfl⟩)).resolve_left
    (fun h => disjoint_left.mp (hk _ (le_max_right _ _)) ⟨y, hy, rfl⟩ h)
theorem pV5 {epsilon delta rho : ℝ}
    {horn : apt E epsilon} {N : aIR E delta}
    (cut : bcK horn N rho) (n : ℕ)
    (htail : Subtype.val '' e.tail n ⊆ horn.carrier) :
    ∃ m, n ≤ m ∧ Subtype.val '' e.tail m ⊆ cut.carrier := by
  obtain ⟨m, hnm, hm⟩ := e.ybH horn n htail
    cut.cTz cut.dU3
  exact ⟨m, hnm, hm.trans cut.dU4⟩
end PoincareMT.av6
namespace PoincareMT.bcK
variable {G : uO.{u}} {T epsilon delta rho : ℝ}
  {E : awo G T} {horn : apt E epsilon}
  {N : aIR E delta}
theorem ybI (cut : bcK horn N rho) :
    cut.carrier = horn.fYO N.lK N.ctY := by
  rw [cut.arX]
  apply horn.xRO
  intro L hL hsub
  exact cut.chb L hL (cut.arX ▸ hsub)
end PoincareMT.bcK
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
theorem l74 :
    (Matrix.of (fun i j => aPd.inner 0
      (afE i) (afE j))) =
        bJD.a6L := by
  let q : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩
  ext i j
  simp only [Matrix.of_apply, iop]
  rw [eSB q 0]
  simp only [map_zero, add_zero]
  rw [bS4]
  fin_cases i <;> fin_cases j <;>
    norm_num [bJD.a6L, Matrix.diagonal_apply,
      oK, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.ext_iff]
private theorem pWW (q : aZ)
    (r : ℕ) (i j : Fin 3) (a : Fin r → Fin 3) :
    iteratedFDeriv ℝ r (fun x => aPd.inner x
        (afE i) (afE j)) 0
        (fun k => afE (a k)) =
      iteratedFDeriv ℝ r (fun p => ab6 0
        (chartAt (Qa ℝ (Fin 2)) q) p i j) (0, 0)
        (fun k => oK (a k)) := by
  let T := (RiemannianMetric.alu 2).symm
  have heq : (fun x => aPd.inner x
      (afE i) (afE j)) =
      (fun p => ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j) ∘ T := by
    funext x
    rw [iop, eSB q 0]
    simp only [Function.comp_apply, Prod.mk_zero_zero, zero_add]
    rfl
  rw [heq, Poincare.Analysis.Calculus.hhY]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    ContinuousLinearEquiv.coe_coe, T, fkl]
  rfl
theorem ydA (i j k : Fin 3) :
    fderiv ℝ (fun x => aPd.inner x
      (afE i) (afE j)) 0
        (afE k) = 0 := by
  let q : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩
  have h := pWW q 1 i j ![k]
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero,
    esW, zero_apply] using h
theorem ydB
    (i j k l : Fin 3) :
    fderiv ℝ (fderiv ℝ (fun x => aPd.inner x
      (afE i) (afE j))) 0
        (afE k) (afE l) =
      -2 * inner ℝ (oK k).1 (oK l).1 *
        inner ℝ (oK i).1 (oK j).1 := by
  let q : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩
  have h := pWW q 2 i j ![k, l]
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ydC] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
  [Nonempty (N.limit.extension.extended.slice T).carrier]
def gJ6 (U : Opens (N.limit.extension.extended.slice T).carrier) :
    Opens (F.slice I.akS.start).carrier :=
  ⟨B.bhE ⁻¹' (N.limit.bek '' (U : Set _)),
    (N.limit.gIP.isOpenMap _ U.isOpen).preimage
      B.l7j.continuous⟩
theorem pYf
    (U : Opens (N.limit.extension.extended.slice T).carrier)
    (lP : {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} ⊆ U) :
    I.bjz ⊆ B.gJ6 U := by
  intro x hx
  have h := B.fUx.subset (mem_image_of_mem _ hx)
  obtain ⟨_, z, hz, hscalar⟩ := h
  exact ⟨z, lP hscalar, hz⟩
theorem pYg
    (U : Opens (N.limit.extension.extended.slice T).carrier)
    (σ : Ico H.reference.kQ T) :
    I.akS.identify (B.brs σ) '' (B.gJ6 U : Set _) =
      (B.edo N.limit σ).inverse '' (U : Set _) := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨z, hz, hzx⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    change (B.aL3 σ).symm (N.limit.bek z) = _
    rw [hzx, B.edl σ x]
    exact (B.aL3 σ).symm_apply_apply _
  · rintro _ ⟨z, hz, rfl⟩
    let x := (I.akS.identify (B.brs σ)).symm
      ((B.aL3 σ).symm (N.limit.bek z))
    refine ⟨x, ?_, (I.akS.identify (B.brs σ)).apply_symm_apply _⟩
    refine ⟨z, hz, ?_⟩
    rw [B.edl σ x]
    simp only [x, brs, Diffeomorph.apply_symm_apply]
theorem ygU
    (U : Opens (N.limit.extension.extended.slice T).carrier)
    (lP : {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} ⊆ U)
    (σ : Ico H.reference.kQ T) (a : ℝ) (ha : a < I.rho⁻¹ ^ 2) :
    ∃ s : ℝ, σ.1 < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : (F.slice σ.1).carrier,
        x ∉ (B.edo N.limit σ).inverse '' (U : Set _) →
          a < ((I.akS.brr (B.brs σ)).connection t).aF x := by
  have h := B.pYe (B.gJ6 U)
    (B.gJ6 U).isOpen (B.pYf U lP)
    (B.brs σ) a ha
  rw [B.pYg U σ] at h
  exact h
theorem pYa
    (U : Opens (N.limit.extension.extended.slice T).carrier)
    (lP : {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} ⊆ U)
    (σ : Ico H.reference.kQ T) :
    ∃ s : ℝ, σ.1 < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : (F.slice σ.1).carrier,
        x ∉ (B.edo N.limit σ).inverse '' (U : Set _) →
          (∃ K : d9 ((I.akS.brr (B.brs σ)).metric t),
            K.center = x ∧ K.epsilon = F.parameters.epsilon) ∨
          (∃ K : nJ ((I.akS.brr (B.brs σ)).metric t),
            x ∈ K.core ∧ K.epsilon = F.parameters.epsilon ∧ K.aan ≤ F.parameters.C) ∨
          (∃ V : Set (F.slice σ.1).carrier, x ∈ V ∧ V = connectedComponent x ∧
            ∀ y ∈ V, ∀ v w : Qi (𝓡 3) y,
              aO.afl
                ((I.akS.brr (B.brs σ)).metric t) y v w →
                  0 < ((I.akS.brr (B.brs σ)).connection t).oH y v w) := by
  have h := B.yhc (B.gJ6 U)
    (B.gJ6 U).isOpen (B.pYf U lP)
    (B.brs σ)
  rw [B.pYg U σ] at h
  exact h
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aGO
open alE.cKj
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
  (hempty : I.bjz = ∅)
def jXO : aC8 F :=
  extension I
    (fZZ I (B.bTM hempty))
    (B.iAJ hempty)
theorem pXd :
    T ∈ (B.jXO hempty).extended.lG :=
  mem_insert _ _
theorem pXe :
    IsEmpty ((B.jXO hempty).extended.slice T).carrier :=
  fZ0 F T le_rfl
def yeo : iAe I
    (B.jXO hempty)
    (B.pXd hempty)
    (B.pXe hempty) := by
  let V := B.bTM hempty
  let V' := fZZ I V
  let hV := B.iAJ hempty
  let E := extension I V' hV
  let r := I.jXP
  let f := I.akS.identify r
  let e := alE.ajG.bel F T (ba5 (F.slice 0))
    (bcB (F.metric 0) T) r.1 r.2.2
  let d := f.trans e
  let W := alE.ajG.bTM F T (ba5 (F.slice 0))
    (bcB (F.metric 0) T) V'
  let : IsEmpty (E.extended.slice T).carrier := fZ0 F T le_rfl
  refine {
    dd0 := r.1
    fZC := r.2
    eV5 := F.parameters.h T
    l6R := F.parameters.h_pos T I.a6V.le
    l6S := rfl
    l6T := I.l8h.2.2
    event := W
    fgd := rfl
    a6U := ?_
    ae7y_mem := I.akS.afN r.2
    ae7y_slab_mem := r.2
    ae7y_eq_reference := rfl
    aL3 := d
    l6U := fun _ => rfl
    x9W := hempty
    bXZ := d
    l6V := fun _ => rfl
    l6W := fun _ => rfl
    l6X := ?_
    l6Z := ?_
    l60 := fun t x => W.b14 t.1 t.2 (d x)
    dVf := fun s hs _ => dVf I V' hV s hs }
  · exact V'.yep
      (past := fun q => ⟨F.slice q, F.metric q⟩)
      (future := alE.ajG.family F T (ba5 (F.slice 0)) (bcB (F.metric 0) T))
      (fun _q hq => (alE.ajG.bA9 F T (ba5 (F.slice 0))
        (bcB (F.metric 0) T) hq.2).symm)
      (yer I V
        (B.yeu hempty))
  · intro t htF htS x
    exact (alE.ajG.jXQ F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) V' t (f x)).trans
        (congrArg (E.identify t.1 htF) (I.akS.pXf r t x))
  · intro t x v w
    change (W.aiO.metric t.1).inner (e (f x))
      (mfderiv (𝓡 3) (𝓡 3) (e ∘ f) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e ∘ f) x w) = _
    rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _)
      (f.contMDiff.mdifferentiable (by simp) _)]
    exact (V'.yev
      (past := fun q => ⟨F.slice q, F.metric q⟩)
      (future := alE.ajG.family F T (ba5 (F.slice 0)) (bcB (F.metric 0) T))
      (fun _q hq => (alE.ajG.bA9 F T (ba5 (F.slice 0))
        (bcB (F.metric 0) T) hq.2).symm)
      t.1 (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)).trans
        (I.akS.pXg r t.1 x v w)
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : ℕ}
  (Q : a0S S N C F0 k)
  (m13 : avd.{u} 3)
theorem wDF : ayj (Q.c2s m13) := by
  constructor
  · intro T hT hne i
    let : Nonempty (Q.aMG T).carrier := hne
    let := Q.evV T hT
    obtain ⟨W⟩ := (Q.b15 (Q.aBG T)).admissible.eTe
      T (Q.cnc T hT) i
    exact ⟨Q.wCR m13 T hT i W⟩
  · intro T hT hne t hstart x hx
    let : Nonempty (Q.aMG T).carrier := hne
    let := Q.evV T hT
    let A := Q.bm2 T hT
    let p := Q.cJx T hT
    have hnot : p.symm x ∉ interior A.acu := by
      intro ajL
      apply hx
      change x ∈ interior (Q.brc T hT).acu
      rw [Q.pnv]
      change x ∈ interior (p.toHomeomorph '' A.acu)
      rw [← p.toHomeomorph.image_interior]
      exact ⟨p.symm x, ajL, p.apply_symm_apply x⟩
    have hold := (Q.fUk m13 (Q.aBG T)).dpF m13
      t.1 (Q.gEp T hT t) (A.abr t (p.symm x))
      (Q.flow (Q.aBG T)).parameters.epsilon
      (Q.flow (Q.aBG T)).parameters.C
      ((Q.b15 (Q.aBG T)).admissible.eTf T
        (Q.cnc T hT) t hstart (p.symm x) hnot)
    change ajR (Q.c2s m13) t.1
      (((Q.c2s m13).event T hT).abr t x)
      (Q.flow (Q.aBG T)).parameters.epsilon
      (Q.flow (Q.aBG T)).parameters.C at hold
    have hepsilon := congrArg aEX.epsilon
      (Q.a1T (Q.aBG T))
    have hconstant := congrArg aEX.C
      (Q.a1T (Q.aBG T))
    exact hepsilon ▸ hconstant ▸ hold
  · intro T hT hempty t hstart x
    let : IsEmpty (Q.aMG T).carrier := hempty
    let := Q.gEo T hT
    let A := Q.cSR T hT
    let p := Q.ipT T hT
    have hold := (Q.fUk m13 (Q.aBG T)).dpF m13
      t.1 (Q.jNu T hT t) (A.abr t (p.symm x))
      (Q.flow (Q.aBG T)).parameters.epsilon
      (Q.flow (Q.aBG T)).parameters.C
      ((Q.b15 (Q.aBG T)).admissible.fT3 T
        (Q.cnc T hT) t hstart (p.symm x))
    change ajR (Q.c2s m13) t.1
      (((Q.c2s m13).aPe T hT).abr t x)
      (Q.flow (Q.aBG T)).parameters.epsilon
      (Q.flow (Q.aBG T)).parameters.C at hold
    have hepsilon := congrArg aEX.epsilon
      (Q.a1T (Q.aBG T))
    have hconstant := congrArg aEX.C
      (Q.a1T (Q.aBG T))
    exact hepsilon ▸ hconstant ▸ hold
end PoincareMT.M51.a0S
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem yom
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    (aa9 : Icc start T ⊆ I.domain)
    {c : ℝ} (hcpos : 0 < c) (hc : c ^ 2 ≤ T - start) :
    ∃ a : ℝ, 0 < a ∧ a ≤ c ∧
      ba6 G T x C.barrier a / (2 * a) ≤ 3 / 2 := by
  obtain ⟨U, hU, b5p, hsub⟩ := E.d8W (0, 0) (E.bkW 0)
  have ipl : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((0 : G.Horizontal x), s) ∈ U :=
    mem_nhdsWithin_of_mem_nhds
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU.mem_nhds b5p))
  have akt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 c ∧ ((0 : G.Horizontal x), s) ∈ E.domain := by
    filter_upwards [ipl, Ioc_mem_nhdsGT hcpos] with s hsU hs
    have hsq : s ^ 2 ≤ T - start := ((sq_le_sq₀ hs.1.le hcpos.le).mpr hs.2).trans hc
    exact ⟨hs, hsub ⟨hsU, hs.1.le,
      aa9 ⟨by linarith, sub_le_self _ (sq_nonneg s)⟩⟩⟩
  obtain ⟨b, ⟨hb, hbc⟩, hZb⟩ := akt.exists
  have hlim := k6.o0G jo j5 E hZb hb
  simp only [map_zero] at hlim
  have cQ : ∀ᶠ s in 𝓝[>] (0 : ℝ), E.bmG 0 s < 3 / 2 :=
    hlim.eventually (Iio_mem_nhds (by norm_num))
  have ahM : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 b := Ioc_mem_nhdsGT hb
  obtain ⟨a, ha, hared⟩ := (ahM.and cQ).exists
  have hac := ha.2.trans hbc
  have hZa : ((0 : G.Horizontal x), a) ∈ E.domain :=
    (E.bIZ 0).out (E.bkW 0) hZb ⟨ha.1.le, ha.2⟩
  have hsq : a ^ 2 ≤ T - start := ((sq_le_sq₀ ha.1.le hcpos.le).mpr hac).trans hc
  have hm := (drf jo j5 LG E C ha.1 hsq).2.1
    (E.gamma 0 a) (E.path 0 a hZa ha.1)
  rw [← E.bPp 0 a hZa ha.1] at hm
  have hdiv := div_le_div_of_nonneg_right hm (by nlinarith [ha.1] : (0 : ℝ) ≤ 2 * a)
  rw [← E.c0M 0 a hZa ha.1] at hdiv
  exact ⟨a, ha.1, hac, hdiv.trans hared.le⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem yod
    (v8 : ao8.{0} 3)
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    (aa9 : Icc start T ⊆ I.domain)
    {b c : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c ^ 2 ≤ T - start)
    (aaD : ba6 G T x C.barrier b < C.barrier) :
    ∃ phi : ℝ → ℝ, ∃ d : ℝ, Qm phi d b ∧
      phi b = ba6 G T x C.barrier b / (2 * b) ∧
      (∀ᶠ s in 𝓝[>] b, ba6 G T x C.barrier s / (2 * s) ≤ phi s) ∧
      d ≤ (3 - 2 * (ba6 G T x C.barrier b / (2 * b))) / b := by
  have hcpos := hb.trans hbc
  have bwl : b ^ 2 ≤ T - start :=
    ((sq_le_sq₀ hb.le hcpos.le).mpr hbc.le).trans hc
  obtain ⟨Z, hZ, hp, hact⟩ := mad jo j5 LG E C hb bwl aaD
  let p := E.path Z b hZ hb
  let R := E.adZ Z b hZ hb
  have foZ : ag5 G p = ba6 G T x C.barrier b :=
    (E.bPp Z b hZ hb).symm.trans hact
  have hB : ag5 G p < C.barrier := foZ.trans_lt aaD
  have hmin (z : G.Point) (q : zH G T 0 (b ^ 2) x z)
      (_hq : ag5 G q < C.barrier) :
      ag5 G p ≤ ag5 G q := foZ.le.trans
    ((drf jo j5 LG E C hb bwl).2.1 z q)
  have aev : R.zP b = 0 := by
    have h := l87 v8 j5 (R := R) hB hp hmin
    have aeF : ∀ s, s = Real.sqrt (b ^ 2) → R.zP s = 0 := by
      rintro s rfl
      exact h
    exact aeF b (Real.sqrt_sq hb.le).symm
  have hindex := yh1
    v8 jo j5 R hB hp hmin
  rw [Real.sqrt_sq hb.le, ← E.bPp Z b hZ hb] at hindex
  have aar : T - b ^ 2 ∈ interior I.domain := by
    apply interior_mono aa9
    rw [interior_Icc]
    constructor <;> nlinarith [sq_pos_of_pos hb]
  obtain ⟨r, hbr, hZr⟩ := l9n E hb hZ aar
  have hdomain : {s : ℝ | (Z, s) ∈ E.domain} ∈ 𝓝 b := by
    apply mem_of_superset (Ioo_mem_nhds hb hbr)
    intro s hs
    exact (E.bIZ Z).out (E.bkW Z) hZr ⟨hs.1.le, hs.2.le⟩
  have hder := (E.d8X Z b hZ hb).hasDerivAt hdomain
  change HasDerivAt (fun s => E.action Z s)
    ((1 / 2 : ℝ) * G.e9.q8.inner (R.curve b)
      (R.zP b) (R.zP b) +
      2 * b ^ 2 * afA G.wC (R.curve b)) b at hder
  simp only [aev, map_zero, mul_zero, zero_add] at hder
  let rho := afA G.wC (R.curve b)
  let ell := E.action Z b / (2 * b)
  have hquot : Qm (fun s => E.action Z s / (2 * s)) (b * rho - ell / b) b := by
    convert hder.div ((hasDerivAt_id b).const_mul 2) (by positivity : 2 * b ≠ 0) using 1
      <;> try rfl
    dsimp [rho, ell]
    field_simp [hb.ne']
  refine ⟨fun s => E.action Z s / (2 * s), b * rho - ell / b, hquot,
    by change E.action Z b / (2 * b) = _; rw [hact], ?_, ?_⟩
  · have iJ : ∀ᶠ s in 𝓝[>] b, s ∈ Ioo 0 c :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hb hbc)
    have akt : ∀ᶠ s in 𝓝[>] b, (Z, s) ∈ E.domain :=
      mem_nhdsWithin_of_mem_nhds hdomain
    filter_upwards [iJ, akt] with s hs hsZ
    have maf := ((sq_le_sq₀ hs.1.le hcpos.le).mpr hs.2.le).trans hc
    have hm := (drf jo j5 LG E C hs.1 maf).2.1
      (E.gamma Z s) (E.path Z s hsZ hs.1)
    rw [← E.bPp Z s hsZ hs.1] at hm
    exact div_le_div_of_nonneg_right hm (mul_nonneg (by norm_num) hs.1.le)
  · rw [← hact]
    apply (le_div_iff₀ hb).mpr
    have hcancel : (b * rho - ell / b) * b = b ^ 2 * rho - ell := by
      field_simp
    rw [hcancel]
    change b ^ 2 * rho + ell ≤ 3 at hindex
    change b ^ 2 * rho - ell ≤ 3 - 2 * ell
    linarith
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem yoE
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    (aa9 : Icc start T ⊆ I.domain)
    {a c d : ℝ} (ha : 0 < a) (hc : c ^ 2 ≤ T - start) (hd : d < C.barrier) :
    Qf {b : ℝ | b ∈ Icc a c ∧ ba6 G T x C.barrier b ≤ d} := by
  classical
  let metric := G.e9.q8.toRiemannianMetric
  let : Qn (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : T2Space (G.Horizontal x) :=
    FiberBundle.t2Space (Qa ℝ (Fin 3)) G.Horizontal x
  let : T2Space (G.Horizontal x × ℝ) := inferInstance
  have hbound (b : ℝ) (hb : b ∈ Icc a c) : b ^ 2 ≤ T - start := by
    have hbpos := ha.trans_le hb.1
    have hbc := (sq_le_sq₀ hbpos.le (hbpos.le.trans hb.2)).mpr hb.2
    exact hbc.trans hc
  let D := max 0 d
  have hDB : D < C.barrier := max_lt
    (lt_of_le_of_lt (by positivity) C.gKc) hd
  let B : Set (G.Horizontal x × ℝ) :=
    {z | z.2 ∈ Icc a c ∧ z ∈ E.domain ∧ E.action z.1 z.2 ≤ D}
  have hB : Qf B := pY7 jo j5 LG E ha
    (le_max_left _ _)
    (fun b hb => aa9 ⟨by linarith [hbound b hb], sub_le_self _ (sq_nonneg b)⟩)
    C.fny (fun Z b hb hZ hZD =>
      l9r C E (ha.trans_le hb.1) (hbound b hb) hZ
        (hZD.trans_lt hDB))
  have hcont : Qo (fun z : G.Horizontal x × ℝ => E.action z.1 z.2) B :=
    (LG.exponential.dRW T x E).1.continuousOn.mono
      (fun _ hz => ⟨hz.2.1, ha.trans_le hz.1.1⟩)
  let A := B ∩ (fun z : G.Horizontal x × ℝ => E.action z.1 z.2) ⁻¹' Iic d
  have hA : Qf A := hB.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hB.isClosed isClosed_Iic) inter_subset_left
  have heq : {b : ℝ | b ∈ Icc a c ∧ ba6 G T x C.barrier b ≤ d} =
      Prod.snd '' A := by
    ext b
    constructor
    · rintro ⟨hb, hval⟩
      obtain ⟨Z, hZ, _, hact⟩ := mad jo j5 LG E C
        (ha.trans_le hb.1) (hbound b hb) (hval.trans_lt hd)
      exact ⟨(Z, b), ⟨⟨hb, hZ, hact.le.trans (hval.trans (le_max_right _ _))⟩,
        hact.le.trans hval⟩, rfl⟩
    · rintro ⟨⟨Z, s⟩, hs, rfl⟩
      have hm := (drf jo j5 LG E C
        (ha.trans_le hs.1.1.1) (hbound s hs.1.1)).2.1
        (E.gamma Z s) (E.path Z s hs.1.2.1 (ha.trans_le hs.1.1.1))
      rw [← E.bPp Z s hs.1.2.1 (ha.trans_le hs.1.1.1)] at hm
      exact ⟨hs.1.1, hm.trans hs.2⟩
  rw [heq]
  exact hA.image continuous_snd
theorem yoB
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    (aa9 : Icc start T ⊆ I.domain)
    {a c : ℝ} (ha : 0 < a) (hc : c ^ 2 ≤ T - start) :
    LowerSemicontinuousOn (ba6 G T x C.barrier) (Icc a c) := by
  intro b hb d hd
  have hbpos := ha.trans_le hb.1
  have hbound : b ^ 2 ≤ T - start :=
    ((sq_le_sq₀ hbpos.le (hbpos.le.trans hb.2)).mpr hb.2).trans hc
  have hdB := hd.trans_le
    (drf jo j5 LG E C hbpos hbound).1
  have hclosed := (yoE jo j5 LG E C aa9 ha hc hdB).isClosed
  have hnot : b ∈ {s : ℝ | s ∈ Icc a c ∧ ba6 G T x C.barrier s ≤ d}ᶜ :=
    fun h => (not_le_of_gt hd) h.2
  have iJ := mem_nhdsWithin_of_mem_nhds (t := Icc a c)
    (hclosed.isOpen_compl.mem_nhds hnot)
  filter_upwards [iJ, self_mem_nhdsWithin] with s hs hsI
  exact lt_of_not_ge (fun hsd => hs ⟨hsI, hsd⟩)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem l9s
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G) (E : acB G T x)
    (C : blj G T start x) {b : ℝ} (hb : 0 < b)
    (bwl : b ^ 2 ≤ T - start) {y : G.Point}
    (hy : y ∈ dd6 C) (hyt : G.e9.rW y = T - b ^ 2) :
    ba6 G T x C.barrier b ≤ aMx G T 0 (b ^ 2) x y := by
  have htime : T - G.e9.rW y = b ^ 2 := by rw [hyt]; ring
  obtain ⟨p0, hp0⟩ : ∃ p0 : zH G T 0 (b ^ 2) x y,
      ag5 G p0 < C.barrier := by
    have hr := hy.2
    rw [htime] at hr
    exact hr
  obtain ⟨p, hp⟩ := iA6 j5 C (sq_pos_of_pos hb) bwl p0 hp0
  rw [← k6.dol p hp]
  exact (drf jo j5 LG E C hb bwl).2.1 y p
theorem pYX
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G) (E : acB G T x)
    (C : blj G T start x) {b : ℝ} (hb : 0 < b)
    (bwl : b ^ 2 ≤ T - start)
    (hvalue : ba6 G T x C.barrier b < C.barrier) :
    ∃ y ∈ dd6 C, G.e9.rW y = T - b ^ 2 ∧
      aMx G T 0 (b ^ 2) x y = ba6 G T x C.barrier b ∧
      ∀ z ∈ dd6 C, G.e9.rW z = T - b ^ 2 →
        aMx G T 0 (b ^ 2) x y ≤ aMx G T 0 (b ^ 2) x z := by
  obtain h | ⟨y, p, hp, afT, hpB, _⟩ :=
    (drf jo j5 LG E C hb bwl).2.2
  · exact False.elim ((ne_of_lt hvalue) h)
  have hyt : G.e9.rW y = T - b ^ 2 := p.bhl
  have htime : T - G.e9.rW y = b ^ 2 := by rw [hyt]; ring
  have hy : y ∈ dd6 C := by
    refine ⟨⟨by rw [hyt]; linarith, by rw [hyt]; nlinarith [sq_pos_of_pos hb]⟩, ?_⟩
    rw [htime]
    exact ⟨p, hpB⟩
  have heq : aMx G T 0 (b ^ 2) x y = ba6 G T x C.barrier b :=
    (k6.dol p hp).symm.trans afT
  refine ⟨y, hy, hyt, heq, ?_⟩
  intro z hz hzt
  rw [heq]
  exact l9s jo j5 LG E C hb bwl hz hzt
theorem pY8
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G) (E : acB G T x)
    (C : blj G T start x) {b : ℝ} (hb : 0 < b)
    (bwl : b ^ 2 ≤ T - start)
    (hvalue : ba6 G T x C.barrier b < C.barrier)
    {y : G.Point} (hy : y ∈ dd6 C)
    (hyt : G.e9.rW y = T - b ^ 2) :
    (∀ z ∈ dd6 C, G.e9.rW z = G.e9.rW y →
      aMx G T 0 (T - G.e9.rW y) x y ≤
        aMx G T 0 (T - G.e9.rW y) x z) ↔
      aMx G T 0 (b ^ 2) x y = ba6 G T x C.barrier b := by
  have htime : T - G.e9.rW y = b ^ 2 := by rw [hyt]; ring
  constructor
  · intro hmin
    obtain ⟨z, hz, hzt, cly, _⟩ :=
      pYX jo j5 LG E C hb bwl hvalue
    have hle := hmin z hz (hzt.trans hyt.symm)
    rw [htime, cly] at hle
    exact le_antisymm hle (l9s jo j5 LG E C hb bwl hy hyt)
  · intro heq z hz hzt
    rw [htime, heq]
    exact l9s jo j5 LG E C hb bwl hz (hzt.trans hyt)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem xZn
    (D : aO aPd)
    (x : Qa ℝ (Fin 3)) : D.laplacian D.aF x = 0 := by
  have heq : D.aF = fun _ => (1 : ℝ) :=
    funext (jLd D)
  rw [heq, D.ens contDiffAt_const]
  simp
namespace d9
theorem xZl {α : ℝ} (hα : 0 < α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g), N.epsilon ≤ ε₀ →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ {h : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO h),
      (h.jd =ᶠ[𝓝 0] N.bv2 q s) →
        |D.laplacian D.aF 0| < α := by
  let D₀ := aPd.a6k
  obtain ⟨δ, hδ, adh⟩ := D₀.jVR
    0 afE hα
  obtain ⟨C, hC, hbound⟩ :=
    xZj.{u}
  refine ⟨min (1 / 200) (δ / (2 * C)), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N hε q s hs h D heq
  have au7 : N.epsilon ≤ 1 / 4 :=
    (hε.trans (min_le_left _ _)).trans (by norm_num)
  have ab7 := adh h D (by
    intro r hr i j
    have nQ : (fun x => h.inner x (afE i)
        (afE j) -
          aPd.inner x (afE i)
            (afE j)) =ᶠ[𝓝 0]
        (fun x => N.bv2 q s x
            (afE i) (afE j) -
          aYb x
            (afE i) (afE j)) := by
      filter_upwards [heq] with x hx
      change h.jd x _ _ - _ = _
      rw [hx, iop]
    have hsmooth (h' : RiemannianMetric 3 (Qa ℝ (Fin 3))) :
        ContDiffAt ℝ r (fun x => h'.inner x (afE i)
          (afE j)) 0 :=
      (((h'.afL 0).clm_apply contDiffAt_const).clm_apply
        contDiffAt_const).of_le (by norm_cast; exact le_top)
    rw [← iteratedFDeriv_sub_apply (hsmooth h) (hsmooth aPd)]
    simp only [Pi.sub_def]
    rw [(nQ.iteratedFDeriv ℝ r).self_of_nhds]
    have hε' := hε.trans (min_le_right (1 / 200) (δ / (2 * C)))
    have cQ : C * N.epsilon < δ := by
      have hh := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hε'
      nlinarith
    exact (hbound N au7 q hs r hr i j).trans_lt cQ)
  simpa only [xZn, sub_zero] using ab7
end d9
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aho
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T3Space M]
structure izH (g : RiemannianMetric 3 M) (D : aO g)
    (C : ℝ) (carrier core : Set M) where
  ahx : ∀ x ∈ carrier, 0 < D.aF x
  aPT : aog g carrier <
    ENNReal.ofReal (C * aem g D carrier ^ (-1 / 2 : ℝ))
  aKj : ∃ b : ℝ, b < C ∧ ∀ x ∈ carrier, ∀ y ∈ carrier,
    D.aF y ≤ b * D.aF x
  aUB : m7 g carrier <
    ENNReal.ofReal C * ENNReal.ofReal (aem g D carrier ^ (-3 / 2 : ℝ))
  ajj : M → ℝ
  aOC : ∀ y ∈ core, 0 < ajj y
  a28 : ∀ y ∈ core,
    aem g D (g.ball y (ajj y)) = (ajj y)⁻¹ ^ 2
  aZP : ∀ y ∈ core, closure (g.ball y (ajj y)) ⊆ carrier
  boL : ∀ y ∈ core, Qf (closure (g.ball y (ajj y)))
  bkV : ∃ b : ℝ, C⁻¹ < b ∧ ∀ y ∈ core,
    ENNReal.ofReal (b * ajj y ^ 3) ≤ m7 g (g.ball y (ajj y))
  aND : ∃ b : ℝ, b < C ∧ ∀ x ∈ carrier,
    aje g D x ≤ b * (D.aF x) ^ (3 / 2 : ℝ)
  aUC : ∃ b : ℝ, b < C ∧ ∀ x ∈ carrier,
    |D.laplacian D.aF x + 2 * D.z6 x| ≤ b * (D.aF x) ^ 2
theorem izH.x43
    (g : RiemannianMetric 3 M) (D : aO g) (C : ℝ)
    (carrier core : Set M)
    (hscalar : ∀ x ∈ carrier, 0 < D.aF x)
    (bs4 : aog g carrier <
      ENNReal.ofReal (C * aem g D carrier ^ (-1 / 2 : ℝ)))
    (hratio : ∃ b : ℝ, b < C ∧ ∀ x ∈ carrier, ∀ y ∈ carrier,
      D.aF y ≤ b * D.aF x)
    (z9 : m7 g carrier <
      ENNReal.ofReal C * ENNReal.ofReal (aem g D carrier ^ (-3 / 2 : ℝ)))
    {b : ℝ} (hb : C⁻¹ < b)
    (aao : ∀ x ∈ core, ∃ r : ℝ, 0 < r ∧
      aem g D (g.ball x r) = r⁻¹ ^ 2 ∧
      closure (g.ball x r) ⊆ carrier ∧ Qf (closure (g.ball x r)) ∧
      ENNReal.ofReal (b * r ^ 3) ≤ m7 g (g.ball x r))
    (awQ : ∃ b : ℝ, b < C ∧ ∀ x ∈ carrier,
      aje g D x ≤ b * (D.aF x) ^ (3 / 2 : ℝ))
    (ay2 : ∃ b : ℝ, b < C ∧ ∀ x ∈ carrier,
      |D.laplacian D.aF x + 2 * D.z6 x| ≤ b * (D.aF x) ^ 2) :
    Nonempty (izH g D C carrier core) := by
  classical
  let radius : M → ℝ := fun x => if hx : x ∈ core then (aao x hx).choose else 1
  have aOl (x : M) (hx : x ∈ core) :
      0 < radius x ∧ aem g D (g.ball x (radius x)) = (radius x)⁻¹ ^ 2 ∧
      closure (g.ball x (radius x)) ⊆ carrier ∧
      Qf (closure (g.ball x (radius x))) ∧
      ENNReal.ofReal (b * radius x ^ 3) ≤ m7 g (g.ball x (radius x)) := by
    simpa only [radius, dif_pos hx] using (aao x hx).choose_spec
  exact ⟨{
    ahx := hscalar
    aPT := bs4
    aKj := hratio
    aUB := z9
    ajj := radius
    aOC := fun x hx => (aOl x hx).1
    a28 := fun x hx => (aOl x hx).2.1
    aZP := fun x hx => (aOl x hx).2.2.1
    boL := fun x hx => (aOl x hx).2.2.2.1
    bkV := ⟨b, hb, fun x hx => (aOl x hx).2.2.2.2⟩
    aND := awQ
    aUC := ay2 }⟩
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qc E M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x6E
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qf A)
    {ε l u : ℝ} (hεpos : 0 < ε) (hε : ε ≤ 1 / 200) (hl : 0 < l) (hu : 0 < u) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ N : d9 ((H.am8 g9).metric t),
        N.epsilon = ε → N.carrier ⊆ A →
        l ≤ N.connection.aF N.center →
        N.connection.aF N.center ≤ u →
        0 < ((H.am8 g9).connection T).aF N.center ∧
        acF (2 * ε) 0 (fun z v w =>
          ((H.am8 g9).connection T).aF N.center *
            oP ((H.am8 g9).metric T) N.cO z v w) := by
  have aaj : ε ≤ 2 * ε := by linarith
  let m := ⌊(2 * ε)⁻¹⌋₊
  have hm : m ≤ ⌊ε⁻¹⌋₊ := Nat.floor_mono
    ((inv_le_inv₀ (mul_pos (by norm_num) hεpos) hεpos).2 aaj)
  obtain ⟨η, hη, a2B⟩ := bmS.wff hεpos
    (show ε < 2 * ε by linarith)
  obtain ⟨C, hC, hcoeff⟩ := l5M m
  obtain ⟨s, hs, hsT, cQ⟩ := H.pTX
    g9 hA hε hl hu m hm (div_pos hη hC)
  refine ⟨s, hs, hsT, ?_⟩
  intro t ht N hNε hNA hql hqu
  obtain ⟨hQ, nQ⟩ := cQ t ht N hNε hNA hql hqu
  let Q := ((H.am8 g9).connection T).aF N.center
  let q := N.connection.aF N.center
  let B₁ : abl := fun z v w => Q *
    oP ((H.am8 g9).metric T) N.cO z v w
  let B₀ : abl := fun z v w => q *
    oP ((H.am8 g9).metric t) N.cO z v w
  have hpow : N.scale⁻¹ ^ 2 = q := by
    rw [N.aye, neg_div, Real.rpow_neg N.aiy.le, inv_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul N.aiy.le]
    norm_num [q]
  have lZ : acF ε 0 B₀ := by
    simpa only [B₀, q, hpow, hNε] using N.aj0.close
  refine ⟨hQ, a2B B₀ B₁ lZ ?_ ?_⟩
  · apply eSg
    apply N.acz.mono
    rw [hNε]
    exact prod_mono subset_rfl (aEd.bC8 hεpos aaj)
  · intro z hz j hj a b
    have a9M : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hNε]
      exact aEd.bC8 hεpos aaj hz
    let f := aku N z.1 z.2
    let gT := ((H.am8 g9).metric T).c7 f
    let gt := ((H.am8 g9).metric t).c7 f
    have hf := a9g N z.1 z.2 (bmU N a9M)
    have hgT := ((H.am8 g9).metric T).aii hf
    have hgt := ((H.am8 g9).metric t).aii hf
    have hlocal : (fun p : E => amj B₁ z.1 z.2 p -
        amj B₀ z.1 z.2 p) =ᶠ[𝓝 0] fun p => Q • gT p - q • gt p := by
      filter_upwards [(bjo N z.2).mem_nhds
        (bmU N a9M)] with p hp
      rw [fof, fof,
        gJk _ N.acz _ _ hp,
        gJk _ N.acz _ _ hp]
      rfl
    have hsmooth : ContDiffAt ℝ ∞ (fun p : E => amj B₁ z.1 z.2 p -
        amj B₀ z.1 z.2 p) 0 :=
      ((hgT.const_smul Q).sub (hgt.const_smul q)).congr_of_eventuallyEq hlocal
    have hjs : ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun p : E =>
        amj B₁ z.1 z.2 p - amj B₀ z.1 z.2 p) 0‖ ≤ η / C := by
      intro k hk
      rw [(hlocal.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact nQ z a9M k hk
    have hh := hcoeff B₁ B₀ z.1 z.2 hsmooth (η / C) (div_pos hη hC).le hjs j hj a b
    simpa only [mul_div_cancel₀ _ hC.ne'] using hh
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem l4E (e : av6 K) (k : ℕ)
    {S : Set (E.extended.slice T).carrier} (hS : IsPreconnected S)
    (kO : Disjoint S (Subtype.val '' (e.exhaustion k : Set K.component)))
    {x : K.component} (hx : x ∈ e.tail k) (hxS : x.val ∈ S) :
    S ⊆ Subtype.val '' e.tail k := by
  have hSK : S ⊆ K.component := by
    have hxK := x.property
    simp only [K.arX] at hxK ⊢
    rw [connectedComponent_eq hxK]
    exact hS.subset_connectedComponent hxS
  have hpre : IsPreconnected (Subtype.val ⁻¹' S : Set K.component) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hSK]
  have x0a : (Subtype.val ⁻¹' S : Set K.component) ⊆ (e.exhaustion k)ᶜ := by
    intro y hy hyk
    exact disjoint_left.mp kO hy ⟨y, hyk, rfl⟩
  obtain ⟨p, _, htail⟩ := e.gIO k
  have heq : e.tail k = connectedComponentIn (e.exhaustion k)ᶜ x := by
    rw [htail] at hx ⊢
    exact connectedComponentIn_eq hx
  intro y hy
  refine ⟨⟨y, hSK hy⟩, ?_, rfl⟩
  rw [heq]
  exact hpre.subset_connectedComponentIn hxS x0a hy
theorem x0b (e : av6 K)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ A : Set ℝ, Qf A →
      Qf ((E.extended.connection T).aF ⁻¹' A))
    {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ ∀ m : ℕ, n ≤ m → ∀ x ∈ e.tail m,
      ∀ N : nJ (E.extended.metric T), N.aan ≤ C →
        x.val ∈ N.carrier → N.carrier ⊆ Subtype.val '' e.tail k := by
  let D := E.extended.connection T
  have hscalar : Continuous (fun x : K.component => D.aF x) :=
    D.ayr.comp continuous_subtype_val
  obtain ⟨B, hB⟩ := (e.exhaustion.isCompact k).bddAbove_image hscalar.continuousOn
  obtain ⟨n, hn⟩ := e.izd jG kZ (C * max B 0)
  refine ⟨max k n, le_max_left _ _, fun m hnm x hx N hNC hxN => ?_⟩
  have hnx : C * max B 0 < D.aF x :=
    hn m ((le_max_right _ _).trans hnm) x hx
  apply e.l4E k N.aNT.isPreconnected
    _ (e.nested ((le_max_left _ _).trans hnm) hx) hxN
  apply disjoint_left.mpr
  rintro y hy ⟨z, hzk, rfl⟩
  have hratio := N.cSp hy hxN
  rw [N.connection.aMm D x,
    N.connection.aMm D z] at hratio
  have hzpos : 0 < D.aF z := by
    rw [← N.connection.aMm D z]
    exact N.ahx z hy
  have hzB : D.aF z ≤ max B 0 :=
    (hB ⟨z, hzk, rfl⟩).trans (le_max_left _ _)
  have hbound : N.aan * D.aF z ≤ C * max B 0 :=
    (mul_le_mul_of_nonneg_right hNC hzpos.le).trans
      (mul_le_mul_of_nonneg_left hzB hC.le)
  exact (hnx.trans (hratio.trans_le hbound)).false
theorem x0c (e : av6 K)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ A : Set ℝ, Qf A →
      Qf ((E.extended.connection T).aF ⁻¹' A))
    {C : ℝ} (hC : 0 < C) {U : Set (E.extended.slice T).carrier}
    {k : ℕ} (hU : Subtype.val '' e.tail k ⊆ U) :
    ∃ n : ℕ, k ≤ n ∧ ∀ m : ℕ, n ≤ m → ∀ x ∈ e.tail m,
      ∀ N : nJ (E.extended.metric T), N.aan ≤ C →
        x.val ∈ N.carrier → N.carrier ⊆ U := by
  obtain ⟨n, hkn, hn⟩ := e.x0b jG kZ hC k
  exact ⟨n, hkn, fun m hnm x hx N hNC hxN => (hn m hnm x hx N hNC hxN).trans hU⟩
end PoincareMT.av6
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
noncomputable def pRY (e : av6 K)
    (X : Set (E.extended.slice T).carrier) (hX : IsConnected X) (hXK : X ⊆ K.component)
    {epsilon C l8 : ℝ} (hepsilon : 0 < epsilon) (hC : 0 < C)
    (ap3 : 0 < l8) (cQ : l8 ≤ 1 / 200)
    (hle : epsilon ≤ l8)
    (ae8 : ∀ x ∈ X,
      aRg (F := E.extended) T x epsilon C) :
    avV (E.extended.metric T) where
  epsilon := epsilon
  epsilon_pos := hepsilon
  bIU := l8
  cgC := ap3
  ca8 := cQ
  aBZ := hle
  aan := C
  axN := hC
  X := X
  bho := hX
  vP := Set.range (fun N : aIR E epsilon =>
    N.atU (by linarith))
  caps := {N | N.epsilon = epsilon ∧ N.aan ≤ C ∧
    N.connection = E.extended.connection T}
  cAT := by
    intro x hx
    have hxK : x ∈ K.component := hXK hx
    cases ae8 x hx with
    | b9 N hcenter =>
        exact Or.inl ⟨N.atU (by linarith), ⟨N, rfl⟩, hcenter⟩
    | cap N he hC hD hxN => exact Or.inr ⟨N, ⟨he, hC, hD⟩, hxN⟩
    | component N hxN => exact (e.pRZ N hxK hxN).elim
    | round N hxN => exact (e.pR0 N hxK hxN).elim
  aR8 := by rintro _ ⟨N, rfl⟩; rfl
  aPS := fun _ hN => hN.1
  bFU := fun _ hN => hN.2.1
noncomputable def xZ0 (e : av6 K) (n : ℕ)
    {epsilon C l8 : ℝ} (hepsilon : 0 < epsilon) (hC : 0 < C)
    (ap3 : 0 < l8) (cQ : l8 ≤ 1 / 200)
    (hle : epsilon ≤ l8)
    (ae8 : ∀ x ∈ Subtype.val '' e.tail n,
      aRg (F := E.extended) T x epsilon C) :
    avV (E.extended.metric T) :=
  e.pRY (Subtype.val '' e.tail n) (e.ec2 n)
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    hepsilon hC ap3 cQ hle ae8
theorem xZ1 (e : av6 K)
    {epsilon C l8 B : ℝ} (hepsilon : 0 < epsilon) (hC : 0 < C)
    (ap3 : 0 < l8) (cQ : l8 ≤ 1 / 200)
    (hle : epsilon ≤ l8)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ D : Set ℝ, Qf D →
      Qf ((E.extended.connection T).aF ⁻¹' D))
    (ae8 : ∀ x : (E.extended.slice T).carrier,
      B < (E.extended.connection T).aF x →
        aRg (F := E.extended) T x epsilon C) :
    ∃ n : ℕ, ∃ H : avV (E.extended.metric T),
      H.X = Subtype.val '' e.tail n ∧ H.epsilon = epsilon ∧ H.aan = C := by
  obtain ⟨n, hn⟩ := e.izd jG kZ B
  have adh : ∀ x ∈ Subtype.val '' e.tail n,
      aRg (F := E.extended) T x epsilon C := by
    rintro _ ⟨x, hx, rfl⟩
    exact ae8 x (hn n le_rfl x hx)
  exact ⟨n, e.xZ0 n hepsilon hC ap3 cQ hle adh, rfl, rfl, rfl⟩
end PoincareMT.av6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.ac9Z
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C0 C1 : nJ g) (D : aaz g C0.epsilon)
    {a b : ℤ} (hshape : D.shape = ae6.finite a b)
    (hstart : D.b9 a = C0.j9)
    (hsep : ∀ i ∈ D.shape.active, (D.b9 i).IsSeparating)
    {t : ℝ} (ht : t ∈ Ioo (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹)
    (R : d9 g)
    (hR : R = C1.tZ ∨ R = C1.tZ.reverse)
    (lP : R.carrier ∩ C1.core = R.region (-C1.epsilon⁻¹) 0)
    (f : aZ → ℝ) (hf : Continuous f)
    (avs : ∀ q, f q ∈ Ico (0 : ℝ) C1.epsilon⁻¹)
    (oW :
      range (fun q : aZ => (D.b9 b).cO (q, t)) =
      range (fun q : aZ => R.cO (q, f q)))
    (y : M) (aMC : y ∈ C1.core)
    (a3k : y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹))
    (aoF : y ∉ C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)) :
    let L := C0.epsilon⁻¹
    let N := D.b9 b
    let S := range (fun q : aZ => N.cO (q, t))
    let q := (N.dD N.center).1
    let A := connectedComponentIn Sᶜ (N.cO (q, (t - L) / 2))
    let B := connectedComponentIn Sᶜ (N.cO (q, (t + L) / 2))
    let K0 := C0.carrier \ C0.j9.region (L / 2) L
    K0 ⊆ A ∧ C1.vQ ⊆ closure B ∧
      Disjoint K0 C1.vQ ∧ Disjoint C0.vQ C1.vQ := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := C0.epsilon⁻¹
  let N := D.b9 b
  let S := range (fun q : aZ => N.cO (q, t))
  let q := (N.dD N.center).1
  let A := connectedComponentIn Sᶜ (N.cO (q, (t - L) / 2))
  let B := connectedComponentIn Sᶜ (N.cO (q, (t + L) / 2))
  let K0 := C0.carrier \ C0.j9.region (L / 2) L
  let A0 : ℤ → ℝ → Set M := fun i s =>
    connectedComponentIn (range (fun v : aZ =>
      (D.b9 i).cO (v, s)))ᶜ
      ((D.b9 i).cO (((D.b9 i).dD
        (D.b9 i).center).1, (s - L) / 2))
  change K0 ⊆ A ∧ C1.vQ ⊆ closure B ∧
    Disjoint K0 C1.vQ ∧ Disjoint C0.vQ C1.vQ
  have hL : 0 < L := inv_pos.mpr C0.epsilon_pos
  have aaD (i : ℤ) : i ∈ D.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ D.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ D.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have fzI : t ∈ Ioo (L / 2) L := ht
  have e6g : t ∈ Ioo (-L) L := by
    exact ⟨by linarith only [hL, fzI.1], fzI.2⟩
  obtain ⟨H, _, hH, _, _, aqt, horder⟩ :=
    D.fgI hsep
  let F := H b
  let K := connectedComponent N.center
  have hFc : Continuous F := (hH b hb).1
  have aL7 (x : M) (hx : x ∈ N.carrier) : F x = (N.dD x).2 :=
    (hH b hb).2.1 x hx
  have bu5 (x : M) (hx : x ∈ K \ N.carrier) : F x = -L ∨ F x = L :=
    (hH b hb).2.2.1 x hx
  obtain ⟨aH8, aUp, _⟩ := aqt b hb t e6g
  change A = K ∩ F ⁻¹' Iio t at aH8
  change B = K ∩ F ⁻¹' Ioi t at aUp
  have i5K {s : ℝ} (hs : L / 2 < s) :
      K0 ⊆ C0.vQ ∪ C0.j9.region (-L) s := by
    intro x hx
    by_cases hxN : x ∈ C0.j9.carrier
    · apply Or.inr
      have jU := (C0.j9.aa3 x hxN).2
      have hlo : -L < (C0.j9.dD x).2 := by
        simpa only [C0.afa] using jU.1
      have hhi : (C0.j9.dD x).2 < L := by
        simpa only [C0.afa] using jU.2
      have kF : (C0.j9.dD x).2 ≤ L / 2 := by
        by_contra h
        exact hx.2 ⟨hxN, lt_of_not_ge h, hhi⟩
      exact ⟨hxN, hlo, kF.trans_lt hs⟩
    · apply Or.inl
      rw [C0.al8]
      exact ⟨hx.1, hxN⟩
  have j8 (s : ℝ) (hs : s ∈ Ioo (-L) L) :
      C0.vQ ∪ C0.j9.region (-L) s = A0 a s := by
    simpa only [A0, hstart] using (C0.nn3 hs).1
  have gf0 : K0 ⊆ A := by
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hsub : K0 ⊆ A0 a t := by
        rw [← j8 t e6g]
        exact i5K fzI.1
      simpa only [heq] using hsub
    · have hs : 5 * L / 8 ∈ Ioo (-L) L := by
        constructor <;> linarith only [hL]
      have i5L : 5 * L / 8 ∈ Ioo (L / 2) L := by
        constructor <;> linarith only [hL]
      have hsub : K0 ⊆ A0 a (5 * L / 8) := by
        rw [← j8 (5 * L / 8) hs]
        exact i5K i5L.1
      have aj4 := (horder a ha b hb hlt (5 * L / 8) i5L t fzI).1
      change closure (A0 a (5 * L / 8)) ⊆ A at aj4
      exact hsub.trans (subset_closure.trans aj4)
  have gfU : closure (N.region 0 L) ⊆ K :=
    closure_minimal (fun _ hx => N.a86 hx.1)
      isClosed_connectedComponent
  have noD : closure (N.region 0 L) ⊆ {x | 0 ≤ F x} := by
    apply closure_minimal ?_ (isClosed_le continuous_const hFc)
    intro x hx
    change 0 ≤ F x
    rw [aL7 x hx.1]
    exact hx.2.1.le
  have hyN : y ∉ N.carrier := by
    intro hy
    apply aoF
    exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, hy⟩)
  have hFy : F y = L := by
    rcases bu5 y ⟨gfU a3k, hyN⟩ with abH | mo
    · have hnonneg := noD a3k
      change 0 ≤ F y at hnonneg
      rw [abH] at hnonneg
      exact (not_le_of_gt hL (by linarith only [hnonneg])).elim
    · exact mo
  have hyB : y ∈ B := by
    rw [aUp]
    refine ⟨gfU a3k, ?_⟩
    change t < F y
    rw [hFy]
    exact fzI.2
  let r := (R.dD R.center).1
  let AR := connectedComponentIn
    (range (fun v : aZ => R.cO (v, f v)))ᶜ
    (R.cO (r, -C1.epsilon⁻¹ / 2))
  have kH := C1.fzF R hR lP f hf avs
  have hC1A : C1.vQ ⊆ closure AR := kH.2.2.2.2.1
  have hyAR : y ∈ AR := by
    dsimp only [AR, r]
    rw [← kH.1]
    exact Or.inl aMC
  have adbx : y ∈ connectedComponentIn Sᶜ
      (R.cO (r, -C1.epsilon⁻¹ / 2)) := by
    dsimp only [S, N]
    rw [oW]
    exact hyAR
  have hARB : AR = B := by
    dsimp only [AR]
    rw [← oW]
    exact (connectedComponentIn_eq adbx).trans (connectedComponentIn_eq hyB).symm
  have kwH : C1.vQ ⊆ closure B := by
    rw [← hARB]
    exact hC1A
  have izG : closure B ⊆ {x | t ≤ F x} := by
    apply closure_minimal ?_ (isClosed_le continuous_const hFc)
    intro x hx
    rw [aUp] at hx
    exact (show t < F x from hx.2).le
  have hdisj : Disjoint K0 C1.vQ := by
    apply disjoint_left.mpr
    intro x hx0 hx1
    have hxA := gf0 hx0
    rw [aH8] at hxA
    exact (not_le_of_gt (show F x < t from hxA.2)) (izG (kwH hx1))
  have adbz : C0.vQ ⊆ K0 := by
    intro x hx
    rw [C0.al8] at hx
    exact ⟨hx.1, fun h => hx.2 h.1⟩
  exact ⟨gf0, kwH, hdisj, hdisj.mono_left adbz⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.adaW
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C C' : nJ g) (D : aaz g C.epsilon)
    {a b : ℤ} (hshape : D.shape = ae6.finite a b)
    (hstart : D.b9 a = C.j9)
    (hsep : ∀ i ∈ D.shape.active, (D.b9 i).IsSeparating)
    (R : d9 g) (f : aZ → ℝ)
    (hR : R = C'.tZ ∨ R = C'.tZ.reverse)
    (avs : ∀ q, f q ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹)
    (kwO : ∀ q, f q < 0)
    (r7 :
      range (fun q : aZ =>
        (D.b9 b).cO (q, 3 * C.epsilon⁻¹ / 4)) =
      range (fun q : aZ => R.cO (q, f q)))
    (y z : M) (aMC : y ∈ C'.core)
    (a3k : y ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹))
    (aoF : y ∉ C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier))
    (gPo : z ∈ C'.aa4)
    (dDN : z ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹))
    (byN : z ∉ (D.b9 b).carrier) :
    let L := C.epsilon⁻¹
    let N := D.b9 b
    let t := 3 * L / 4
    let S := range (fun q : aZ => N.cO (q, t))
    let q := (N.dD N.center).1
    let A := connectedComponentIn Sᶜ (N.cO (q, (t - L) / 2))
    let B := connectedComponentIn Sᶜ (N.cO (q, (t + L) / 2))
    let K0 := C.carrier \ C.j9.region (L / 2) L
    K0 ⊆ A ∧ C'.aa4 ⊆ B ∧ y ∈ B ∧ y ≠ z ∧
      (S ⊆ C'.j9.carrier ∨ (A ⊆ C'.core ∧ K0 ⊆ C'.core)) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := C.epsilon⁻¹
  let N := D.b9 b
  let t := 3 * L / 4
  let S := range (fun q : aZ => N.cO (q, t))
  let q := (N.dD N.center).1
  let A := connectedComponentIn Sᶜ (N.cO (q, (t - L) / 2))
  let B := connectedComponentIn Sᶜ (N.cO (q, (t + L) / 2))
  let K0 := C.carrier \ C.j9.region (L / 2) L
  let A0 : ℤ → ℝ → Set M := fun i s =>
    connectedComponentIn (range (fun v : aZ =>
      (D.b9 i).cO (v, s)))ᶜ
      ((D.b9 i).cO (((D.b9 i).dD
        (D.b9 i).center).1, (s - L) / 2))
  change K0 ⊆ A ∧ C'.aa4 ⊆ B ∧ y ∈ B ∧ y ≠ z ∧
    (S ⊆ C'.j9.carrier ∨ (A ⊆ C'.core ∧ K0 ⊆ C'.core))
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have aaD (i : ℤ) : i ∈ D.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ D.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ D.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = C.epsilon := D.aaX b hb
  have ht : t ∈ Ioo (-L) L := by
    dsimp only [t]
    constructor <;> linarith only [hL]
  have fzI : t ∈ Ioo (L / 2) L := by
    dsimp only [t]
    constructor <;> linarith only [hL]
  have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [heN] using ht
  obtain ⟨H, _, hH, _, _, aqt, horder⟩ :=
    D.fgI hsep
  let F := H b
  let K := connectedComponent N.center
  have hFc : Continuous F := (hH b hb).1
  have aL7 (x : M) (hx : x ∈ N.carrier) : F x = (N.dD x).2 :=
    (hH b hb).2.1 x hx
  have bu5 (x : M) (hx : x ∈ K \ N.carrier) : F x = -L ∨ F x = L :=
    (hH b hb).2.2.1 x hx
  obtain ⟨aH8, aUp, cW, _, _⟩ := aqt b hb t ht
  change A = K ∩ F ⁻¹' Iio t at aH8
  change B = K ∩ F ⁻¹' Ioi t at aUp
  change frontier A = S at cW
  have i5K {s : ℝ} (hs : L / 2 < s) :
      K0 ⊆ C.vQ ∪ C.j9.region (-L) s := by
    intro x hx
    by_cases hxN : x ∈ C.j9.carrier
    · apply Or.inr
      have jU := (C.j9.aa3 x hxN).2
      have hlo : -L < (C.j9.dD x).2 := by
        simpa only [C.afa] using jU.1
      have hhi : (C.j9.dD x).2 < L := by
        simpa only [C.afa] using jU.2
      have kF : (C.j9.dD x).2 ≤ L / 2 := by
        by_contra h
        exact hx.2 ⟨hxN, lt_of_not_ge h, hhi⟩
      exact ⟨hxN, hlo, kF.trans_lt hs⟩
    · apply Or.inl
      rw [C.al8]
      exact ⟨hx.1, hxN⟩
  have j8 (s : ℝ) (hs : s ∈ Ioo (-L) L) :
      C.vQ ∪ C.j9.region (-L) s = A0 a s := by
    simpa only [A0, hstart] using (C.nn3 hs).1
  have gf0 : K0 ⊆ A := by
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hsub : K0 ⊆ A0 a t := by
        rw [← j8 t ht]
        exact i5K fzI.1
      simpa only [heq] using hsub
    · have hs : 5 * L / 8 ∈ Ioo (-L) L := by
        constructor <;> linarith only [hL]
      have i5L : 5 * L / 8 ∈ Ioo (L / 2) L := by
        constructor <;> linarith only [hL]
      have hsub : K0 ⊆ A0 a (5 * L / 8) := by
        rw [← j8 (5 * L / 8) hs]
        exact i5K i5L.1
      have aj4 := (horder a ha b hb hlt (5 * L / 8) i5L t fzI).1
      change closure (A0 a (5 * L / 8)) ⊆ A at aj4
      exact hsub.trans (subset_closure.trans aj4)
  have kwR : S = range (fun v : aZ => R.cO (v, f v)) := r7
  have hSN : S ⊆ N.carrier := by
    rintro x ⟨v, rfl⟩
    exact N.acj ⟨mem_univ _, htN⟩
  have hSR : S ⊆ R.carrier := by
    rw [kwR]
    rintro x ⟨v, rfl⟩
    exact R.acj ⟨mem_univ _, avs v⟩
  have hpS : N.cO (q, t) ∈ S := ⟨q, rfl⟩
  have xO : connectedComponent R.center = K :=
    (connectedComponent_eq (R.a86 (hSR hpS))).trans
      (connectedComponent_eq (N.a86 (hSN hpS))).symm
  have hRK : R.carrier ⊆ K := by
    rw [← xO]
    exact R.a86
  have gfZ : R.carrier = C'.tZ.carrier := by
    rcases hR with rfl | rfl <;> rfl
  have rQu : R.lK = C'.aa4 := by
    rcases hR with rfl | rfl <;> exact C'.ar5.symm
  have b0t : R.carrier ⊆ C'.carrier := by
    rw [gfZ]
    exact C'.aEz
  have adbC : C'.aa4 ⊆ R.carrier := by
    rw [← rQu]
    exact R.abQ
  have rQv : C'.aa4 ⊆ K := adbC.trans hRK
  have fxS : Disjoint S C'.aa4 := by
    apply disjoint_left.mpr
    intro x hxS noE
    have gf3 : x ∈ R.lK := by rw [rQu]; exact noE
    have amE := ((R.aDr x).mp gf3).2
    rw [kwR] at hxS
    obtain ⟨v, hv⟩ := hxS
    rw [← hv, R.aon (v, f v) (avs v)] at amE
    exact (kwO v).ne amE
  have gfU : closure (N.region 0 L) ⊆ K :=
    closure_minimal (fun _ hx => N.a86 hx.1)
      isClosed_connectedComponent
  have noD : closure (N.region 0 L) ⊆ {x | 0 ≤ F x} := by
    apply closure_minimal ?_ (isClosed_le continuous_const hFc)
    intro x hx
    change 0 ≤ F x
    rw [aL7 x hx.1]
    exact hx.2.1.le
  have rQw {x : M} (hx : x ∈ closure (N.region 0 L))
      (atQ : x ∉ N.carrier) : F x = L := by
    rcases bu5 x ⟨gfU hx, atQ⟩ with abH | mo
    · have hnonneg := noD hx
      change 0 ≤ F x at hnonneg
      rw [abH] at hnonneg
      exact (not_le_of_gt hL (by linarith only [hnonneg])).elim
    · exact mo
  have hyN : y ∉ N.carrier := by
    intro hy
    apply aoF
    exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, hy⟩)
  have hFy : F y = L := rQw a3k hyN
  have hFz : F z = L := rQw dDN byN
  have oW (x : M) (hxK : x ∈ K) : F x = t ↔ x ∈ S := by
    by_cases hxN : x ∈ N.carrier
    · rw [aL7 x hxN]
      constructor
      · intro hxt
        refine ⟨(N.dD x).1, ?_⟩
        have heq : ((N.dD x).1, t) = N.dD x :=
          Prod.ext rfl hxt.symm
        change N.cO ((N.dD x).1, t) = x
        rw [heq]
        exact N.an7 hxN
      · rintro ⟨v, rfl⟩
        exact congrArg Prod.snd (N.aon (v, t) htN)
    · have hne : F x ≠ t := by
        intro hxt
        rcases bu5 x ⟨hxK, hxN⟩ with abH | mo
        · exact (ne_of_lt ht.1) (abH.symm.trans hxt)
        · exact (ne_of_gt ht.2) (mo.symm.trans hxt)
      exact iff_of_false hne (fun hxS => hxN (hSN hxS))
  have adbD : IsConnected C'.aa4 := by
    rw [C'.ar5]
    exact C'.tZ.e9t
  have rQx (x : M) (hx : x ∈ C'.aa4) : t < F x := by
    apply adbD.isPreconnected.lt_of_ne hFc.continuousOn ?_ ?_ hx
    · intro w hw heq
      exact disjoint_left.mp fxS ((oW w (rQv hw)).mp heq) hw
    · exact ⟨z, gPo, by rw [hFz]; exact ht.2⟩
  have adbE : C'.aa4 ⊆ B := by
    intro x hx
    rw [aUp]
    exact ⟨rQv hx, rQx x hx⟩
  have hyB : y ∈ B := by
    rw [aUp]
    refine ⟨gfU a3k, ?_⟩
    change t < F y
    rw [hFy]
    exact ht.2
  have hyz : y ≠ z := by
    intro heq
    have adbF : y ∈ interior C'.vQ := by
      rw [← C'.ar6]
      exact aMC
    have adbG : y ∈ frontier C'.vQ := by
      rw [C'.aFw, heq]
      exact gPo
    exact disjoint_left.mp disjoint_interior_frontier adbF adbG
  have es3 : Disjoint A C'.aa4 := by
    apply disjoint_left.mpr
    intro x hxA noE
    rw [aH8] at hxA
    exact lt_asymm (show F x < t from hxA.2) (rQx x noE)
  refine ⟨gf0, adbE, hyB, hyz, ?_⟩
  by_cases adX : S ⊆ C'.j9.carrier
  · exact Or.inl adX
  · apply Or.inr
    obtain ⟨p, hpS, aKQ⟩ := Set.not_subset.mp adX
    have adbH : p ∈ C'.vQ := by
      rw [C'.al8]
      exact ⟨b0t (hSR hpS), aKQ⟩
    have gy9 : p ∈ C'.core := by
      rw [C'.ar6]
      by_contra f8o
      have kwI : p ∈ C'.aa4 := by
        rw [← C'.aFw]
        exact ⟨subset_closure adbH, f8o⟩
      exact disjoint_left.mp fxS hpS kwI
    have nol : p ∈ closure A := by
      apply frontier_subset_closure
      rw [cW]
      exact hpS
    have kwJ : A ⊆ C'.core := C'.kwA
      isPreconnected_connectedComponentIn es3 ⟨p, nol, gy9⟩
    exact ⟨kwJ, gf0.trans kwJ⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ.bnP
variable {M : Type u} [Qb M] [Qc E3 M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T3Space M] {g : RiemannianMetric 3 M} (C : bnP g)
abbrev cO : e8 → M := C.aB4
abbrev dD : M → e8 := C.aB4.symm
def acG : Set e8 := univ ×ˢ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹
abbrev aMz : Qk e8 M := C.aB4
def region (a b : ℝ) : Set M :=
  {x | x ∈ C.aB4.target ∧ (C.dD x).2 ∈ Ioo a b}
noncomputable def bYY : M := by
  have hq := (NormedSpace.sphere_nonempty (E := E3) (x := 0) (r := 1)).mpr
    (by norm_num)
  exact C.cO (⟨Classical.choose hq, Classical.choose_spec hq⟩, 0)
theorem acj {z : e8} (hz : z ∈ C.acG) :
    C.cO z ∈ C.aB4.target :=
  C.aB4.map_source (C.c6o.symm ▸ hz)
theorem aa3 (x : M) (hx : x ∈ C.aB4.target) :
    C.dD x ∈ C.acG := by
  rw [acG, ← C.c6o]
  exact C.aB4.map_target hx
theorem aib {z : e8}
    (hz : z ∈ C.acG) : C.dD (C.cO z) = z :=
  C.aB4.left_inv (C.c6o.symm ▸ hz)
theorem aon (z : e8)
    (hz : z.2 ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    C.dD (C.cO z) = z :=
  C.aib ⟨mem_univ _, hz⟩
theorem aif {x : M} (hx : x ∈ C.aB4.target) :
    C.cO (C.dD x) = x := C.aB4.right_inv hx
theorem an7 {x : M} (hx : x ∈ C.aB4.target) :
    C.cO (C.dD x) = x := C.aif hx
theorem acz :
    Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ C.cO C.acG := by
  rw [acG, ← C.c6o]
  exact C.ggn
theorem afX :
    Qj (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      C.dD C.aB4.target := C.ggo
theorem cnr {a b : ℝ} (ha : -C.epsilon⁻¹ ≤ a) (hb : b ≤ C.epsilon⁻¹) :
    C.region a b = C.cO '' (univ ×ˢ Ioo a b) := by
  ext x
  constructor
  · intro hx
    exact ⟨C.dD x, ⟨mem_univ _, hx.2⟩, C.an7 hx.1⟩
  · rintro ⟨z, hz, rfl⟩
    have hzs : z ∈ C.acG :=
      ⟨mem_univ _, ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
    refine ⟨C.acj hzs, ?_⟩
    rw [C.aib hzs]
    exact hz.2
theorem rRa {t : ℝ}
    (ht : t ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    C.region t C.epsilon⁻¹ = C.aB4.aJZ C.epsilon⁻¹ t :=
  C.cnr ht.1.le le_rfl
theorem cFu {t : ℝ}
    (ht : t ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    Qf (C.carrier \ C.region t C.epsilon⁻¹) := by
  rw [C.rRa ht]
  exact C.i6k t ht
theorem bNQ {t : ℝ}
    (ht : t ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    let L := C.epsilon⁻¹
    let Kt := C.carrier \ C.region t L
    let Ut := C.vQ ∪ C.region (-L) t
    let St := C.cO '' (univ ×ˢ ({t} : Set ℝ))
    Kt ⊆ C.carrier ∧ IsOpen Ut ∧ closure Ut = Kt ∧ interior Kt = Ut ∧
      frontier Ut = St ∧ frontier Kt = St ∧
      frontier C.carrier ⊆ closure (C.region t L) := by
  dsimp only
  rw [C.rRa ht, C.cnr le_rfl ht.2.le]
  exact C.kw0 t ht
end PoincareMT.M25.abJ.bnP
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem adfm
    {M : Type u} [Qb M] [Qc E3 M]
    {U : Set M} (hU : IsOpen U)
    {kind : bkU} {p : akp}
    (R : aRl kind p U)
    (ayi : kind = bkU.bcw) :
    Nonempty (PoincareMT.ata M p U) := by
  let : Qb R.model := R.az6
  let : Qc E3 R.model := R.aEV
  let : Qd (𝓡 3) ∞ R.model := R.aKT
  have oq : Nonempty
      (PoincareMT.ata R.model p univ) := by
    have h := R.aZO
    split at h
    · simp_all only [reduceCtorEq]
    · exact h
  obtain ⟨P⟩ := oq
  let e : Qp (𝓡 3) (𝓡 3) M R.model ∞ :=
    { toFun := R.forward
      invFun := R.inverse
      source := U
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun y _ => R.auh y
      left_inv' := R.tA
      right_inv' := fun y _ => R.z7 y
      open_source := hU
      open_target := isOpen_univ
      contMDiffOn_toFun := R.aa6
      contMDiffOn_invFun := R.yF }
  have yQ : Function.Injective R.inverse := by
    intro x y hxy
    exact (R.z7 x).symm.trans
      ((congrArg R.forward hxy).trans (R.z7 y))
  refine ⟨{
    cover := R.inverse ∘ P.cover
    image_eq := ?_
    fibers := ?_
    aHq := ?_ }⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, _, rfl⟩
      exact R.auh (P.cover x)
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := P.image_eq.symm.subset (mem_univ (R.forward y))
      refine ⟨x, hx, ?_⟩
      change R.inverse (P.cover x) = y
      rw [hxy, R.tA y hy]
  · intro x y hx hy
    exact yQ.eq_iff.trans (P.fibers x y hx hy)
  · intro x
    exact (P.aHq x).comp (𝓡 3) M
      ⟨e.symm, mem_univ _, fun _ _ => rfl⟩
theorem nqc
    {M : Type u} [Qb M] [Qc E3 M]
    [Qd (𝓡 3) ∞ M] [Qe M] [Qh M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : bnP g)
    (ayi : C.aqJ = bkU.bcw) :
    Nonempty (PoincareMT.ata
      M C.puncture C.carrier) :=
  adfm
    C.rO C.aIN ayi
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
namespace PoincareMT.aY
theorem aaZR : q0d := by
  constructor
  · intro L _ _ α e
    exact aaZS L e
  · intro L _ _ α e
    exact aaZT L e
theorem aakA : gTu :=
  ⟨aaZR, aaZU⟩
end PoincareMT.aY
end
