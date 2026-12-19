/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PoincareCore.Part112
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => DifferentiableAt
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContDiffAt
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => MDifferentiableAt
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => NormedSpace
local notation:max "Qo" => ContinuousOn
local notation:max "Qp" => HasDerivWithinAt
local notation:max "Qq" => HasCompactSupport
local notation:max "Qr" => ContMDiffAt
local notation:max "Qs" => IsCompact
local notation:max "Qt" => ContMDiff
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => TendstoUniformlyOn
local notation:max "Qw" => HasFDerivAt
local notation:max "Qx" => MeasurableSet
local notation:max "Qy" => LocallyCompactSpace
local notation:max "Qz" => BorelSpace
local notation:max "Ja" => IntervalIntegrable
local notation:max "Jb" => InnerProductSpace
local notation:max "Jc" => ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X] [T2Space X]
set_option backward.isDefEq.respectTransparency false in
theorem aeRO
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    (R : Compacts ↥(U ∪ V))
    (hR : (R : Set ↥(U ∪ V)) ⊆ Set.range (bKF U V hU))
    (A : Compacts U) (B : Compacts V)
    (hRA : (R : Set ↥(U ∪ V)) ⊆
      (aMQ U V hU) '' (A : Set U))
    (hRB : (R : Set ↥(U ∪ V)) ⊆
      (aMb U V hV) '' (B : Set V))
    (c : aRE (R : Set ↥(U ∪ V)) (q + 1))
    (hcA : arR hRA (q + 1) c = 0)
    (hcB : arR hRB (q + 1) c = 0) :
    ∃ x : a6e ↥(U ∪ V) q,
      cFQ U V hU hV q x =
        cNQ
          (bKF U V hU)
          (cXP U V hU hV) R hR (q + 1) c := by
  let K := A.map (aMQ U V hU)
    (aMQ U V hU).continuous
  let L := B.map (aMb U V hV)
    (aMb U V hV).continuous
  have hRI : (R : Set ↥(U ∪ V)) ⊆ (K : Set ↥(U ∪ V)) ∩ L :=
    subset_inter hRA hRB
  let c' := arR hRI (q + 1) c
  have hK : arR
      (inter_subset_left : (K : Set ↥(U ∪ V)) ∩ L ⊆ K) (q + 1) c' = 0 := by
    exact (congrArg (fun k => k.hom c)
      (c6T hRI inter_subset_left (q + 1))).trans hcA
  have hL : arR
      (inter_subset_right : (K : Set ↥(U ∪ V)) ∩ L ⊆ L) (q + 1) c' = 0 := by
    exact (congrArg (fun k => k.hom c)
      (c6T hRI inter_subset_right (q + 1))).trans hcB
  obtain ⟨a, ha⟩ := aeRw
    (K : Set ↥(U ∪ V)) (L : Set ↥(U ∪ V)) K.isCompact.isClosed L.isCompact.isClosed
    q c' hK hL
  refine ⟨aJr
    (bim U V hU hV A B) q a, ?_⟩
  have alR := congrArg (fun k => k.hom a)
    (aeRP U V hU hV q A B)
  have agz := congrArg (cNQ
    (bKF U V hU)
    (cXP U V hU hV)
    (c6U U V hU hV A B)
    (eGH U V hU hV A B) (q + 1)).hom ha
  have hn := congrArg (fun k => k.hom c)
    (nJF
      (bKF U V hU)
      (cXP U V hU hV)
      (show R ≤ c6U U V hU hV A B from hRI)
      hR (eGH U V hU hV A B) (q + 1))
  exact alR.trans (agz.trans hn)
set_option backward.isDefEq.respectTransparency false in
theorem aeRQ
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat)
    (z : a6e ↥(U ∩ V) (q + 1))
    (hzU : aMP
      (bZp U V hU)
      (dwL U V hU hV) (q + 1) z = 0)
    (hzV : aMP
      (bRG U V hV)
      (djk U V hU hV) (q + 1) z = 0) :
    ∃ x : a6e ↥(U ∪ V) q,
      cFQ U V hU hV q x = z := by
  let t := bKF U V hU
  let ht := cXP U V hU hV
  obtain ⟨S, c, hc⟩ := aeRR t ht (q + 1) z
  let R := S.map t t.continuous
  have hR : (R : Set ↥(U ∪ V)) ⊆ Set.range t := image_subset_range _ _
  let iU := bZp U V hU
  let iV := bRG U V hV
  let gU := aMQ U V hU
  let gV := aMb U V hV
  let A := S.map iU iU.continuous
  let B := S.map iV iV.continuous
  have hRA : (R : Set ↥(U ∪ V)) ⊆ gU '' (A : Set U) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨iU x, ⟨x, hx, rfl⟩, rfl⟩
  have hRB : (R : Set ↥(U ∪ V)) ⊆ gV '' (B : Set V) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨iV x, ⟨x, hx, rfl⟩, Subtype.ext rfl⟩
  have heq : t = gV.comp iV := by
    ext x
    rfl
  obtain ⟨A', hA, f8h⟩ :=
    sk2
      iU gU t (dwL U V hU hV)
      (djl U V hU hV) ht rfl R hR A hRA (q + 1) c
      ((congrArg (aMP iU
        (dwL U V hU hV) (q + 1)).hom hc).trans hzU)
  obtain ⟨B', hB, bx7⟩ :=
    sk2
      iV gV t (djk U V hU hV)
      (dwM U V hU hV) ht heq R hR B hRB (q + 1) c
      ((congrArg (aMP iV
        (djk U V hU hV) (q + 1)).hom hc).trans hzV)
  obtain ⟨x, hx⟩ := aeRO
    U V hU hV q R hR A' B' (hRA.trans (image_mono hA)) (hRB.trans (image_mono hB))
    c f8h bx7
  exact ⟨x, hx.trans hc⟩
def aeRS
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    ShortComplex (ModuleCat.{u} Int) :=
  ShortComplex.mk (cFQ U V hU hV q)
    (cjW U V hU hV (q + 1))
    (aeRT U V hU hV q)
theorem sk3
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    (aeRS U V hU hV q).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  let HU := a6e U (q + 1)
  let HV := a6e V (q + 1)
  have hU0 := congrArg (biprod.fst : HU ⊞ HV ⟶ HU).hom hz
  have hV0 := congrArg (biprod.snd : HU ⊞ HV ⟶ HV).hom hz
  change (cjW U V hU hV (q + 1) ≫ biprod.fst).hom z =
    (biprod.fst : HU ⊞ HV ⟶ HU).hom 0 at hU0
  change (cjW U V hU hV (q + 1) ≫ biprod.snd).hom z =
    (biprod.snd : HU ⊞ HV ⟶ HV).hom 0 at hV0
  rw [cjW, biprod.lift_fst, map_zero] at hU0
  rw [cjW, biprod.lift_snd, map_zero] at hV0
  have hV1 : aMP
      (bRG U V hV)
      (djk U V hU hV) (q + 1) z = 0 := by
    change -(aMP
      (bRG U V hV)
      (djk U V hU hV) (q + 1)).hom z = 0 at hV0
    exact neg_eq_zero.mp hV0
  exact aeRQ U V hU hV q z hU0 hV1
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {Y : Type u} [Qb Y] [T2Space Y] [RegularSpace Y]
  [Qy Y]
theorem aeTe
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    [Qy U] [Qy V]
    [Qy ↥(U ∩ V)] [Qy ↥(U ∪ V)]
    (hDY : ∀ L : Set Y, Qs L → aTK L 3)
    (ade : ∀ y : Y, aiG ({y} : Set Y) 3)
    (alY : ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
      ∃ c : aiG B 3, ∀ z : Y, ∀ hz : z ∈ B,
        ahH (singleton_subset_iff.mpr hz) 3 c = ade z)
    (nKd : IsIso (beP
      (an8 U hDY hU)
      (akm hU ade)
      (an9 hU ade alY)))
    (nKe : IsIso (beP
      (an8 V hDY hV)
      (akm hV ade)
      (an9 hV ade alY)))
    (jdb : IsIso (beP
      (an8 (U ∩ V) hDY (hU.inter hV))
      (akm (hU.inter hV) ade)
      (an9 (hU.inter hV) ade alY)))
    (hC4 : IsZero (a6e (↥(U ∩ V)) 4)) :
    IsIso (beP
      (an8 (U ∪ V) hDY (hU.union hV))
      (akm (hU.union hV) ade)
      (an9 (hU.union hV) ade alY)) := by
  let d3U := beP
    (an8 U hDY hU)
    (akm hU ade)
    (an9 hU ade alY)
  let d3V := beP
    (an8 V hDY hV)
    (akm hV ade)
    (an9 hV ade alY)
  let d3I := beP
    (an8 (U ∩ V) hDY (hU.inter hV))
    (akm (hU.inter hV) ade)
    (an9 (hU.inter hV) ade alY)
  let fB5 := beP
    (an8 (U ∪ V) hDY (hU.union hV))
    (akm (hU.union hV) ade)
    (an9 (hU.union hV) ade alY)
  let cFS := cjW U V hU hV 3
  let e8f := b4c U V hU hV 3
  let kET := cFQ U V hU hV 3
  let djm := cdV U V 0
  let fB6 := b39 U V 0
  let b8I := biprod.map d3U d3V
  let : IsIso d3U := nKd
  let : IsIso d3V := nKe
  let : IsIso d3I := jdb
  let : IsIso b8I := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · apply (ModuleCat.mono_iff_injective _).mp
      infer_instance
    · apply (ModuleCat.epi_iff_surjective _).mp
      infer_instance
  apply aeTf cFS e8f kET djm fB6 d3I b8I fB5
  · intro a
    exact congrArg (fun f => f.hom a)
      (sk4 U V hU hV 3)
  · intro a
    have h := congrArg (fun f => f.hom a)
      (slS U V hU hV hDY ade alY)
    simpa [b8I, d3I, cFS, djm] using h.symm
  · intro v
    have h := congrArg (fun f => f.hom v)
      (aeS3 U V hU hV hDY ade alY)
    simpa [b8I, d3U, d3V, e8f, fB6] using h
  · intro x hx
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (nJH U V hU hV 3) x hx
    exact ⟨w, hw⟩
  · intro w hw
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (gjJ U V hU hV 0) w hw
    exact ⟨z, hz⟩
  · exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  · exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  · exact (ModuleCat.mono_iff_injective _).mp inferInstance
  · exact (ModuleCat.epi_iff_surjective _).mp
      (aeSS U V hU hV)
  · exact hC4
end Poincare.Topology
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aem4
    {O U : Set E} (hO : IsOpen O) (hU : Qx U) (hUO : U ⊆ O)
    {I : Set ℝ} (hI : Qx I)
    {u : E × ℝ → ℝ} {L : ℝ≥0} (hu : LipschitzOnWith L u (O ×ˢ I)) (i : Fin d) :
    MemLp (fun z : ℝ × E =>
      fderiv ℝ (fun y => u (y, z.1)) z.2 (EuclideanSpace.single i 1))
      ∞ ((volume.restrict I).prod (volume.restrict U)) := by
  apply memLp_top_of_bound
    (nEw hO hU hUO hI hu i) (L : ℝ)
  have hmem : ∀ᵐ z ∂(volume.restrict I).prod (volume.restrict U), z ∈ I ×ˢ U := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hI.prod hU)
  filter_upwards [hmem] with z hz
  have hl : LipschitzOnWith L (fun y => u (y, z.1)) O := by
    simpa only [mul_one, Function.comp_def] using hu.comp
      (LipschitzWith.prodMk_right z.1).lipschitzOnWith (fun y hy => ⟨hy, hz.1⟩)
  exact fpp hO hl (hUO hz.2) i
theorem p38
    {O U : Set E} (hO : IsOpen O) (hU : Qx U) (hUO : U ⊆ O)
    {I : Set ℝ} (hI : Qx I)
    {u : E × ℝ → ℝ} {L : ℝ≥0} (hu : LipschitzOnWith L u (O ×ˢ I))
    {A : ℝ × E → Fin d → Fin d → ℝ}
    (hA : ∀ i j, MemLp (fun z => A z i j) ∞
      ((volume.restrict I).prod (volume.restrict U))) :
    MemLp (fun z : ℝ × E => ∑ i, ∑ j, A z i j *
      fderiv ℝ (fun y => u (y, z.1)) z.2 (EuclideanSpace.single j 1) *
      fderiv ℝ (fun y => u (y, z.1)) z.2 (EuclideanSpace.single i 1))
      ∞ ((volume.restrict I).prod (volume.restrict U)) := by
  have hd (i) := aem4 hO hU hUO hI hu i
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro j _
  simpa only [Pi.mul_def] using (hd i).mul' (r := ∞)
    ((hd j).mul' (r := ∞) (hA i j))
theorem yBp
    {X Y : Type*} [Qm X] [Qm Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X × Y → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = 0) : ∀ᵐ z ∂μ.prod ν, f z = 0 := by
  have hm : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, hf.mk f (x, y) = 0 := by
    filter_upwards [hs, Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx hxm
    filter_upwards [hx, hxm] with y hy hym
    exact hym.symm.trans hy
  have hm0 := (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hf.stronglyMeasurable_mk.measurable measurable_const)).mpr hm
  exact hf.ae_eq_mk.trans hm0
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
open Set
open scoped ContDiff
namespace Poincare.ODE.Plane
theorem aeyg
    {V : Qa ℝ (Fin 2) → Qa ℝ (Fin 2)}
    (hV : Jc ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {γ : ℝ → Qa ℝ (Fin 2)}
    (hγ : ∀ t, 0 ≤ t → Qu γ (V (γ t)) t) :
    ¬ Bornology.IsBounded (γ '' Ici 0) := by
  intro hbounded
  obtain ⟨W, hW, bxy, hWV, S, v, hS, hfix⟩ :=
    sf8 hV hne hbounded.isCompact_closure
  have hγW (t : ℝ) (ht : 0 ≤ t) : Qu γ (W (γ t)) t := by
    rw [hWV (subset_closure (mem_image_of_mem γ ht))]
    exact hγ t ht
  obtain ⟨β, hβ0, hβ⟩ :=
    Poincare.ODE.nFZ hW hS hfix (γ 0)
  have heq (t : ℝ) (ht : 0 ≤ t) : β t = γ t := by
    have h := Poincare.ODE.jbJ (hW.of_le (by simp))
      (fun s (_ : s ∈ Icc 0 t) => hβ s)
      (fun s hs => hγW s hs.1) hβ0
    exact h ⟨ht, le_rfl⟩
  apply aeyn hW bxy hβ
  apply hbounded.subset
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ht, (heq t ht).symm⟩
end Poincare.ODE.Plane
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.atB
open amO
theorem tSu
    {g : RiemannianMetric 3 lQ} (D : aO g)
    {H : ℂ → lQ} {r : ℝ} (hr : 0 < r)
    {c : ℝ → lQ} {I J : Set ℝ} {U : Set lQ}
    {sigma : lQ → ℝ} {V : lQ → lQ} (j : Fin 3)
    (hI : IsOpen I) (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c I)
    (oO : ContDiffOn ℝ ∞ sigma U) (hV : ContDiffOn ℝ ∞ V U)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHi : ContDiffOn ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hHU : MapsTo H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) U)
    (u7 : ∀ q ∈ U, sigma q ∈ I)
    (hinv : ∀ s ∈ J, sigma (c s) = s)
    (hVeq : ∀ q ∈ U, V q = deriv c (sigma q))
    (hj : ∀ q ∈ U, V q j ≠ 0)
    (afn : ∀ s : ℝ, ‖(s : ℂ)‖ ≤ r → H (s : ℂ) ∈ c '' J)
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T Complex.I) (T Complex.I) ∧
        g.inner (H z) (T 1) (T Complex.I) = 0)
    (heq : ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im},
      ahO (amD H) z = bfp D H z (amD H z))
    (hnot : ¬∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0,
      fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z = 0) :
    ∃ (d : ℝ) (m : ℕ) (q : ℂ → Fin 3 → ℂ), 0 < d ∧ d < r ∧
      ContinuousOn q (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) ∧
      ContDiffOn ℝ 1 q (ball (0 : ℂ) d ∩ {z | 0 < z.im}) ∧
      (∀ z ∈ closedBall (0 : ℂ) d ∩ {w | 0 ≤ w.im}, q z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) d ∩ {w | 0 ≤ w.im},
        aEQ H r z = z ^ m • q z) ∧
      MemLp (fun z => fderiv ℝ q z 1)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      MemLp (fun z => fderiv ℝ q z Complex.I)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
        ∀ w ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
          ‖q z - q w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let K2 := closedBall (0 : ℂ) (r / 2) ∩ {z | 0 ≤ z.im}
  let W2 := ball (0 : ℂ) (r / 2) ∩ {z | 0 < z.im}
  have hr2 : 0 < r / 2 := half_pos hr
  have hK2 : K2 ⊆ K :=
    inter_subset_inter (closedBall_subset_closedBall (by linarith)) Subset.rfl
  have hW2 : W2 ⊆ ball (0 : ℂ) r ∩ {z | 0 < z.im} :=
    inter_subset_inter (ball_subset_ball (by linarith)) Subset.rfl
  have hWK : W2 ⊆ K2 := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hder (z : ℂ) (hz : z ∈ K2) :
      fderivWithin ℝ H K2 z = fderivWithin ℝ H K z :=
    fderivWithin_subset hK2 ((bsY hr2).2.2.1 z hz)
      ((hH z (hK2 hz)).differentiableWithinAt one_ne_zero)
  have oR (z : ℂ) (hz : z ∈ K2) :
      aEQ H (r / 2) z = aEQ H r z := by
    change aTt (fderivWithin ℝ H K2 z 1) -
        Complex.I • aTt (fderivWithin ℝ H K2 z Complex.I) =
      aTt (fderivWithin ℝ H K z 1) -
        Complex.I • aTt (fderivWithin ℝ H K z Complex.I)
    rw [hder z hz]
  let L := fun q => bOS (cQe (g.inner q) (V q) j)
  let F := b92 H L (r / 2)
  let A := gsJ D H L (r / 2)
  have hG : ContDiffOn ℝ ∞ g.jd U :=
    (contDiff_iff_contDiffAt.mpr g.afL).contDiffOn
  have hL : ContDiffOn ℝ ∞ L U := bOS.contDiff.comp_contDiffOn
    (oll j hG hV hj)
  have hunit (z : ℂ) (hz : z ∈ K2) : IsUnit (L (H z)) :=
    olp _ _ j (hj _ (hHU (hK2 hz))) (g.pos _)
  have hH2 := hH.mono hK2
  have omp := hHi.mono hW2
  have k2X := hHU.mono hK2 Subset.rfl
  obtain ⟨_hFc, hAc⟩ := k2r D hr2 hU hL hH2 k2X hunit
  obtain ⟨_hFi, hAi, hFeq⟩ := k2s D hU hL omp
    (k2X.mono hWK Subset.rfl) (fun z hz => hunit z (hWK hz))
    (fun z hz => heq z (hW2 hz))
  have hreal (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r / 2)) (hi : z.im = 0) :
      c9s j (F z) = F z := by
    have b93 : ‖z‖ < r := (mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have hz2 : z ∈ K2 := ⟨hz, by simp [hi]⟩
    have hzK : z ∈ K := hK2 hz2
    have hmr : (z.re : ℂ) ∈ K := he.symm ▸ hzK
    have hh := olq j hI hU hc oO hH hHU u7 hinv hVeq hj afn
      (by simpa only [he] using b93)
      (abP (z.re : ℂ) hmr).1 (abP (z.re : ℂ) hmr).2
    have hh' : c9s j (b92 H L r z) =
        b92 H L r z :=
      Eq.mp (congrArg (fun w => c9s j (b92 H L r w) =
        b92 H L r w) he) hh
    simpa only [F, b92, oR z hz2] using hh'
  have tTs : ¬∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, fderivWithin ℝ H K2 z = 0 := by
    intro hn
    apply hnot
    have hball : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ball (0 : ℂ) (r / 2) :=
      isOpen_ball.mem_nhds (mem_ball_self hr2)
    filter_upwards [hn, hball.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hb hi
    rwa [hder z ⟨ball_subset_closedBall hb, hi⟩] at hz
  obtain ⟨d, m, q, hd, jqN, hqc, hqi, a7I, xg, hq1, hqI, aru⟩ :=
    omh (c9s j) (olm j)
      (oln j) hr2 hH2 omp
      ((hL.of_le (by simp)).comp hH2 k2X) hunit hAc hAi
      (fun z hz hi => hFeq z ⟨hz, hi⟩) hreal tTs
  refine ⟨d, m, q, hd, jqN.trans (by linarith), hqc, hqi, a7I, ?_, hq1, hqI, aru⟩
  intro z hz
  rw [← oR z ⟨closedBall_subset_closedBall jqN.le hz.1, hz.2⟩]
  exact xg z hz
end PoincareMT.atB
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology Manifold
namespace PoincareMT.dF0
variable {n : ℕ}
abbrev Form (n : ℕ) :=
  Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ
def density (B : Form n) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin n =>
    B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
def iCo (B : Form n) (i j : Fin n) : ℝ :=
  density B * EuclideanSpace.proj i (B.inverse (EuclideanSpace.proj j))
theorem p4f : Continuous (density (n := n)) := by
  unfold density
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
theorem yA5 :
    Qo (iCo (n := n)) {B | B.IsInvertible} := by
  intro B hB
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact p4f.continuousAt.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
      ((hB.contDiffAt_map_inverse (n := 0)).continuousAt.clm_apply continuousAt_const))
theorem mcT
    {X Y Z : Type*} [Qb X] [MetricSpace Y] [Qy Y]
    [UniformSpace Z] {K : Set X} (hK : Qs K)
    {U : Set Y} (hU : IsOpen U) {g : X → Y} (hg : Qo g K)
    (hgU : MapsTo g K U) {aa1 : ℕ → X → Y}
    (hconv : Qv aa1 g atTop K)
    {H : Y → Z} (hH : Qo H U) :
    Qv (fun k x => H (aa1 k x)) (fun x => H (g x)) atTop K := by
  obtain ⟨T, hT, hTU, p4g⟩ :=
    Poincare.Analysis.Calculus.evL
      hK hU hg hgU hconv
  have hgT : MapsTo g K T := by
    intro x hx
    exact hT.isClosed.mem_of_tendsto (hconv.tendsto_at hx)
      (p4g.mono fun k hk => hk hx)
  exact (hT.uniformContinuousOn_of_continuous (hH.mono hTU)).comp_tendstoUniformlyOn_eventually
    p4g hgT hconv
theorem yA6
    {X : Type*} [Qb X] {K : Set X} (hK : Qs K)
    {B : X → Form n} (hB : Qo B K) {apT : ℕ → X → Form n}
    (hconv : Qv apT B atTop K) :
    Qv (fun k x => density (apT k x)) (fun x => density (B x))
      atTop K := by
  let := FiniteDimensional.proper ℝ (Form n)
  exact mcT hK isOpen_univ hB (mapsTo_univ _ _)
    hconv p4f.continuousOn
theorem mcS
    {X Y : Type*} [Qb X] [Qe Y]
    {K : Set X} (hK : Qs K) {g : X → Y} (hg : Qo g K)
    {aa1 : ℕ → X → Y} (hconv : Qv aa1 g atTop K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ‖aa1 k x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv 1 (by norm_num)] with k hk x hx
  have hd : ‖aa1 k x - g x‖ ≤ 1 := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le
  calc
    ‖aa1 k x‖ ≤ ‖aa1 k x - g x‖ + ‖g x‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + C := add_le_add hd (hC x hx)
    _ ≤ max C 0 + 1 := by linarith [le_max_left C 0]
theorem p4e
    {X : Type*} [Qb X] {K : Set X} (hK : Qs K)
    {B : X → Form n} (hB : Qo B K)
    (hinv : ∀ x ∈ K, (B x).IsInvertible) {apT : ℕ → X → Form n}
    (hconv : Qv apT B atTop K) :
    Qv (fun k x => iCo (apT k x))
      (fun x => iCo (B x)) atTop K := by
  let := FiniteDimensional.proper ℝ (Form n)
  have hU : IsOpen {B : Form n | B.IsInvertible} := ContinuousLinearEquiv.isOpen
  exact mcT (Y := Form n)
    (U := {B : Form n | B.IsInvertible}) (g := B) hK hU hB
    (fun x hx => hinv x hx) hconv yA5
variable {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem p4h (g : RiemannianMetric n M)
    (e : Qg (Qa ℝ (Fin n)) M)
    (x : Qa ℝ (Fin n)) :
    density (g.c7 e x) = g.zR e x := by
  simp only [density, RiemannianMetric.zR,
    EuclideanSpace.basisFun_apply]
  rfl
theorem p4d (g : RiemannianMetric n M)
    (e : Qg (Qa ℝ (Fin n)) M)
    (x : Qa ℝ (Fin n)) :
    iCo (g.c7 e x) =
      aO.Dirichlet.as3 g e x := by
  ext i j
  unfold iCo aO.Dirichlet.as3
  rw [p4h]
end PoincareMT.dF0
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
variable {M : Type} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qm M] [Qz M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem yFD
    (F : bY 3 M (Iic 0)) (p : M) {δ B r : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ t ∈ Icc (-δ) 0, ∀ x ∈ (F.metric 0).ball p r,
      (F.connection t).iQ x ≤ B) :
    (F.metric 0).e6 ((F.metric 0).ball p r) ≤
      ENNReal.ofReal (Real.exp (27 * B * δ)) ^ 3 *
        (F.metric (-δ)).e6
          ((F.metric (-δ)).ball p (Real.exp (27 * B * δ) * r)) := by
  let U := (F.metric 0).ball p r
  let c := Real.exp (27 * B * δ)
  have hc : 0 < c := Real.exp_pos _
  have hzero : (0 : ℝ) ∈ Icc (-δ) 0 := ⟨by linarith, le_rfl⟩
  have aBW : -δ ∈ Icc (-δ) 0 := ⟨le_rfl, neg_nonpos.mpr hδ⟩
  have m5 (t : ℝ) (ht : t ∈ Icc (-δ) 0) (x : M) (hx : x ∈ U)
      (v : Qd (𝓡 3) x) :
      |(F.connection t).e4 x v v| ≤ (27 * B) * (F.metric t).inner x v v := by
    have h := (F.connection t).bxt x v
    have hv : 0 ≤ (F.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.metric t).pos x v hv).le
    have hdim : Module.finrank ℝ (Qd (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound t ht x hx) (by norm_num)) hv)
  have yI (x : M) (hx : x ∈ U) (v : Qd (𝓡 3) x) :
      (F.metric 0).cV x v ≤ c * (F.metric (-δ)).cV x v := by
    simpa only [zero_sub, abs_neg, abs_of_nonneg hδ] using
      F.cHS (convex_Icc (-δ) 0) (fun _ ht ↦ ht.2)
        x v (27 * B) (fun t ht ↦ m5 t ht x hx v) aBW hzero
  have aEm (x : M) (hx : x ∈ U) (v : Qd (𝓡 3) x) :
      (F.metric (-δ)).cV x v ≤ c * (F.metric 0).cV x v := by
    simpa only [sub_zero, abs_neg, abs_of_nonneg hδ] using
      F.cHS (convex_Icc (-δ) 0) (fun _ ht ↦ ht.2)
        x v (27 * B) (fun t ht ↦ m5 t ht x hx v) hzero aBW
  have hsubset : U ⊆ (F.metric (-δ)).ball p (c * r) :=
    (F.metric 0).dxi (F.metric (-δ)) p r c hc aEm
  have hU : IsOpen U := by
    let := (F.metric 0).toMetricSpace
    rw [show U = Metric.ball p r from ((F.metric 0).toMetricSpace_ball p r).symm]
    exact Metric.isOpen_ball
  have hvol := (F.metric (-δ)).ckW
    (F.metric 0) (OpenPartialHomeomorph.refl M) hU (subset_univ U)
    contMDiffOn_id hc (by
      intro x hx v
      change (F.metric 0).cV x (mfderiv (𝓡 3) (𝓡 3) id x v) ≤ _
      rw [mfderiv_id]
      exact yI x hx v)
    hU.measurableSet (Subset.refl U)
  change (F.metric 0).e6 (id '' U) ≤ _ at hvol
  rw [image_id] at hvol
  exact hvol.trans (mul_le_mul_right (MeasureTheory.measure_mono hsubset) _)
namespace ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance (C : d5 3) : ConnectedSpace C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {kappa : ℝ} (S : ami kappa)
theorem yFr
    {B ν δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ∀ t : ℝ, t ≤ 0 → ∀ x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base r,
        |((S.term k).flow.flow.connection t).iQ x| ≤ B)
    (z9 : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ENNReal.ofReal (ν * r ^ 3) ≤ m7 ((S.term k).flow.flow.metric 0)
        (((S.term k).flow.flow.metric 0).ball (S.term k).base r)) :
    ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ENNReal.ofReal ((ν / Real.exp (27 * B * δ) ^ 6) * r ^ 3) ≤
        m7 ((S.term k).flow.flow.metric (-δ))
          (((S.term k).flow.flow.metric (-δ)).ball (S.term k).base r) := by
  intro r hr
  let c := Real.exp (27 * B * δ)
  have hc : 0 < c := Real.exp_pos _
  have hrc : 0 < r / c := div_pos hr hc
  filter_upwards [hbound (r / c) hrc, z9 (r / c) hrc] with k hk hv
  have aE3 := yFD
    (S.term k).flow.flow (S.term k).base hδ
    (r := r / c) (B := B) (fun t ht x hx ↦ (le_abs_self _).trans (hk t ht.2 x hx))
  change ((S.term k).flow.flow.metric 0).e6
      (((S.term k).flow.flow.metric 0).ball (S.term k).base (r / c)) ≤
    ENNReal.ofReal c ^ 3 * ((S.term k).flow.flow.metric (-δ)).e6
      (((S.term k).flow.flow.metric (-δ)).ball (S.term k).base (c * (r / c))) at aE3
  rw [mul_div_cancel₀ r hc.ne', ← auP,
    ← auP] at aE3
  have mdI : ENNReal.ofReal c ^ 3 ≠ 0 := pow_ne_zero _ (by positivity)
  have mdJ : ENNReal.ofReal c ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hdiv := (ENNReal.div_le_iff' mdI mdJ).mpr (hv.trans aE3)
  rw [← ENNReal.ofReal_pow hc.le,
    ← ENNReal.ofReal_div_of_pos (pow_pos hc 3)] at hdiv
  have heq : ν * (r / c) ^ 3 / c ^ 3 = (ν / c ^ 6) * r ^ 3 := by
    field_simp
  rw [heq] at hdiv
  exact hdiv
end ami
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle Poincare.aPh
open PoincareMT.bY.Frame
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace PoincareMT.bfX
private theorem yzk
    {B : Type*} {V : B → Type*} [∀ x, Qe (V x)]
    [∀ x, Jb ℝ (V x)] [∀ x, FiniteDimensional ℝ (V x)]
    (hn : ∀ x, Module.finrank ℝ (V x) = 3) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ x,
      LipschitzOnWith C (byZ (E := V x)) (Metric.closedBall 0 R) := by
  obtain ⟨C, hC⟩ := yzl
    (E := Qa ℝ (Fin 3)) (Metric.closedBall 0 R)
    (isCompact_closedBall 0 R) (convex_closedBall 0 R)
  refine ⟨C, fun x => ?_⟩
  let b : OrthonormalBasis (Fin 3) ℝ (V x) :=
    (stdOrthonormalBasis ℝ (V x)).reindex (finCongr (hn x))
  let e := aei.transport b.repr 2
  apply LipschitzOnWith.of_dist_le_mul
  intro T hT S hS
  have hT' : e T ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hT
  have hS' : e S ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hS
  have h := hC.dist_le_mul (e T) hT' (e S) hS'
  simpa only [e, iB9, LinearIsometryEquiv.dist_map] using h
variable {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (Qd (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
omit [T2Space M] [CompactSpace M] [Qh (𝓡 3) ∞ M] in
private theorem cCN (x : M) :
    Module.finrank ℝ (Qd (𝓡 3) x) = 3 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
  simp
theorem yzm
    (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (hscalar : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (Ico a b ×ˢ univ))
    (ay2 : ∀ t ∈ Ico a b, ∀ x : M,
      ∀ u v w z : TangentSpace (𝓡 3) x,
      HasDerivWithinAt (fun s => (F.connection s).jW x u v w z)
        ((F.connection t).agS (F.connection t).wX x ![u, v, w, z] +
          (F.connection t).aMV x u v w z) (Ico a b) t)
    {c : ℝ} (hc : 1 ≤ c)
    (oC : ∀ x : M,
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨(F.metric a).toRiemannianMetric⟩
      (F.connection a).a4s (aDO a) x ∈ a1Q c)
    {t : ℝ} (ht : t ∈ Ico a b) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    dFV F aDO t x ∈ a1Q c := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  have hab : a < b := ht.1.trans_lt ht.2
  obtain ⟨O, hO, hpO, e, heK, hU⟩ :=
    yy2 F aDO hscalar c ht.2
  have cmp := @Poincare.acI.p3s M _ _ _
    (fun y : M => aei (TangentSpace (𝓡 3) y) 2)
    (fun y => inferInstance) (fun y => inferInstance) (fun y => inferInstance)
    (fun _ => a1Q c)
  have mch := @cmp
    (fun y => p3t (E := TangentSpace (𝓡 3) y) c)
    (fun y => p3u (E := TangentSpace (𝓡 3) y) c)
    (fun y => p3v (E := TangentSpace (𝓡 3) y) c) O hO hpO e heK
  have mci := @mch
    (fun y s => dFV F aDO s y)
    (fun y s => iB8 F aDO s y)
    (fun y _ => byZ (E := TangentSpace (𝓡 3) y)) a t
  apply (mci hU) ?_ ?_ ?_ ?_ ?_ x t ⟨ht.1, le_rfl⟩
  · intro y s hs
    exact (yzn F aDO ay2
      ⟨hs.1, hs.2.trans_lt ht.2⟩ y).hasDerivWithinAt
  · intro R
    obtain ⟨C, hC⟩ := yzk
      (B := M) (V := (TangentSpace (𝓡 3) : M → Type _)) cCN R
    exact ⟨C, fun y _ _ => hC y⟩
  · intro y s hs q hq
    exact yzo (cCN y) hc hq
  · intro y s hs q hq _ aaD hmax
    exact yy9 F aDO hab
      ⟨hs.1.le, hs.2.trans_lt ht.2⟩ y c q hq aaD (Filter.Eventually.of_forall hmax)
  · intro y
    have iCa : dFV F aDO a y =
        (F.connection a).a4s (aDO a) y := by
      apply aei.ext
      intro v
      simp only [mb9, lGv F hab,
        ContinuousLinearMap.id_apply, aO.cJR]
    rw [iCa]
    exact oC y
omit [T2Space M] [CompactSpace M] in
private theorem yzp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : RiemannianMetric 3 M} (x : M)
    (e : E ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w)
    (T : aei (TangentSpace (𝓡 3) x) 2) (c : ℝ) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    aei.toMultilinear.symm
        ((aei.toMultilinear T).compLinearMap (fun _ => e.toLinearMap)) ∈
          a1Q c ↔ T ∈ a1Q c := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact jZN (e.isometryOfInner he).symm c T
theorem lEU
    (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (hscalar : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (Ico a b ×ˢ univ))
    (ay2 : ∀ t ∈ Ico a b, ∀ x : M,
      ∀ u v w z : TangentSpace (𝓡 3) x,
      HasDerivWithinAt (fun s => (F.connection s).jW x u v w z)
        ((F.connection t).agS (F.connection t).wX x ![u, v, w, z] +
          (F.connection t).aMV x u v w z) (Ico a b) t)
    {c : ℝ} (hc : 1 ≤ c)
    (oC : ∀ x : M,
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨(F.metric a).toRiemannianMetric⟩
      (F.connection a).a4s (aDO a) x ∈ a1Q c)
    {t : ℝ} (ht : t ∈ Ico a b) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    (F.connection t).a4s (aDO t) x ∈ a1Q c := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  have hmem := yzm
    F aDO hscalar ay2 hc oC ht x
  have hiff := yzp (E := TangentSpace (𝓡 3) x) x
    (dDA F t x).toLinearEquiv
    (fky F (ht.1.trans_lt ht.2) ht x)
    ((F.connection t).a4s (aDO t) x) c
  exact hiff.mp hmem
end PoincareMT.bfX
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {n : ℕ} (D : ℕ → d5.{0} n)
local instance aftX (k : ℕ) :
    Qb (D k).carrier := (D k).topologicalSpace
local instance aftY (k : ℕ) :
    Qf (Qa ℝ (Fin n)) (D k).carrier :=
  (D k).chartedSpace
local instance aftZ (k : ℕ) :
    Qh (𝓡 n) ∞ (D k).carrier := (D k).isManifold
noncomputable def zlX
    {ι : Type} [Countable ι]
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    (hclosed : ∀ i j, IsClosed {q : Piece U i × Piece U j |
      O.Rel ⟨i, q.1⟩ ⟨j, q.2⟩})
    [ConnectedSpace (Quotient O.setoid)]
    {T : ℝ} (hT : 0 < T)
    {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (D k).carrier (J k))
    (p : ∀ k, (D k).carrier)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (F : letI := atE U hU O
      letI := aQU U hU O hO
      bY n (Quotient O.setoid) (Iio T))
    (q : Quotient O.setoid)
    (ayB : ℝ → ∀ i, a7w U hU i)
    (lV : ∀ t, bK7 U hU O (ayB t))
    (hF : letI := atE U hU O
      letI := aQU U hU O hO
      F.metric = fun t => bof U hU O hO (ayB t) (lV t))
    {E : ℕ → Set (Quotient O.setoid)}
    (hE : ∀ k, IsOpen (E k)) (hEc : ∀ k, IsConnected (E k))
    (hEK : ∀ k, IsCompact (closure (E k)))
    (a4k : Monotone E) (a1g : (⋃ k, E k) = univ)
    (f : ∀ k, Quotient O.setoid → (D k).carrier)
    (hemb : ∀ k, Topology.IsOpenEmbedding (fun x : E k => f k x))
    (hf : letI := atE U hU O
      ∀ k, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (f k) (E k))
    (hbase : ∀ k, q ∈ E k) (gM8 : ∀ k, f k q = p k)
    (B : ι → ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (bka : ∀ i, ContinuousOn (B i) (Iio T ×ˢ U i))
    (hB : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
      ∀ t ∈ Iio T, ∀ i (x : Piece U i) v w,
        (ayB t i).inner x v w = B i (t, x) v w)
    (qO : ∀ i m K, IsCompact K → K ⊆ Iio T ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN k).metric z.1).c7
            (aeT U hU (f k ∘ O.include i)) z.2))
      (iteratedFDeriv ℝ m (B i)) atTop K)
    (alQ : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      ∀ x ∈ frontier (E j), ENNReal.ofReal A ≤
        ((D k).bck ((aeN k).metric 0)).edist (p k) (f k x)) :
    {G : al3 D (fun k ↦ (aeN k).metric) p T //
      letI := G.f9.topologicalSpace
      letI := G.f9.chartedSpace
      letI := G.f9.isManifold
      G.f9.aio (G.m4.metric 0)} := by
  classical
  let C := O.cl1 U hU hO hclosed
  letI := atE U hU O
  letI := aQU U hU O hO
  let window (a b : ℝ) (hw : a < 0 ∧ 0 < b) (hb : b ≤ T)
      (N : ℕ) (hsub : ∀ k, Ioo a b ⊆ J (k + N)) :=
    zl4 D U hU O hO hclosed hw hb aeN p N hsub
      F q ayB lV hF hE hEc hEK a4k a1g f hemb hf hbase
      gM8 B bka hB qO alQ
  refine ⟨{
    f9 := C
    m4 := F
    base := q
    subsequence := id
    ahP := strictMono_id
    exhaustion := E
    ae9 := hE
    bhm := hEc
    aWt := hEK
    aM9 := fun j ↦ a4k (Nat.le_succ j)
    aR6 := a1g
    embedding := f
    bCJ := hemb
    aRj := hf
    a1H := hbase
    ay7 := gM8
    b12 := ?_
    aWC := ?_ }, ?_⟩
  · intro j K I hK hKj hI hIT ε hε
    obtain ⟨a, b, ha, hb0, hbT, zl6⟩ := cmY hT hI hIT
    obtain ⟨N, hsub⟩ := dpi (htime a b hbT)
    let W := window a b ⟨ha, hb0⟩ hbT.le N hsub
    obtain ⟨M, hjM, hM⟩ := W.val.b12 j K I hK hKj hI zl6 ε hε
    refine ⟨M + N, by omega, ?_⟩
    intro k hk t ht x hx v w hv hw
    have hidx : k - N + N = k := Nat.sub_add_cancel (by omega)
    have hh := hM (k - N) (by omega) t ht x hx v w hv hw
    change |bX6 C (D (k - N + N)) ((aeN (k - N + N)).metric t)
        (f (k - N + N)) x v w - C.aGK (F.metric t) x v w| < ε at hh
    exact hidx ▸ hh
  · intro q' j r K hK hKJ ε hε
    have hKT : Prod.fst '' K ⊆ Iio T := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hKJ hz).1
    obtain ⟨a, b, ha, hb0, hbT, zl7⟩ := cmY hT
      (hK.image continuous_fst) hKT
    obtain ⟨N, hsub⟩ := dpi (htime a b hbT)
    let W := window a b ⟨ha, hb0⟩ hbT.le N hsub
    obtain ⟨M, hjM, hM⟩ := W.val.aWC q' j r K hK
      (fun z hz ↦ ⟨zl7 (mem_image_of_mem _ hz), (hKJ hz).2⟩) ε hε
    refine ⟨M + N, by omega, ?_⟩
    intro k hk i l z hz
    have hidx : k - N + N = k := Nat.sub_add_cancel (by omega)
    have hh := hM (k - N) (by omega) i l z hz
    change ‖bUm r (C.ahT q'
        (fun t x v w ↦ bX6 C (D (k - N + N))
          ((aeN (k - N + N)).metric t) (f (k - N + N)) x v w) i l) K z -
        bUm r (C.ahT q'
          (fun t x v w ↦ C.aGK (F.metric t) x v w) i l) K z‖ < ε at hh
    exact hidx ▸ hh
  · obtain ⟨N, hsub⟩ := dpi (htime (-1) (T / 2) (by linarith))
    exact (window (-1) (T / 2) ⟨by norm_num, by linarith⟩ (by linarith) N hsub).property
end PoincareMT.adN
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aaI
open abq
variable {E : Type*} [Qe E] [Jb ℝ E]
  [FiniteDimensional ℝ E]
def j4p (u v : E) :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (show (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) from
    { toFun := fun A => asL A u v
      map_add' := by intros; ext w; simp [asL]; ring
      map_smul' := by intros; ext w; simp [asL]; ring }).toContinuousLinearMap
theorem zmJ (u v : E) :
    ‖j4p u v‖ ≤ (3 / 2 : ℝ) * ‖u‖ * ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  change ‖asL A u v‖ ≤ _
  exact (jjU A u v).trans_eq (by ring)
theorem zmK
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qi ℝ ∞ B x) (q : ℕ) (u v : E) :
    ‖iteratedFDeriv ℝ q (fun y => asL (fderiv ℝ B y) u v) x‖ ≤
      (3 / 2 : ℝ) * ‖iteratedFDeriv ℝ (q + 1) B x‖ * ‖u‖ * ‖v‖ := by
  have h := (j4p u v).norm_iteratedFDeriv_comp_left
    (hB.fderiv_right (by simp)) (show (q : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ q (fun y => asL (fderiv ℝ B y) u v) x‖ ≤ _ at h
  rw [norm_iteratedFDeriv_fderiv] at h
  calc
    _ ≤ ‖j4p u v‖ * ‖iteratedFDeriv ℝ (q + 1) B x‖ := h
    _ ≤ ((3 / 2 : ℝ) * ‖u‖ * ‖v‖) * ‖iteratedFDeriv ℝ (q + 1) B x‖ :=
      mul_le_mul_of_nonneg_right (zmJ u v) (norm_nonneg _)
    _ = _ := by ring
theorem zmI
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qi ℝ ∞ B x) (hi : (B x).IsInvertible) (q : ℕ) (u v : E) :
    ‖iteratedFDeriv ℝ q (fun y => aaZ B y u v) x‖ ≤
      (3 / 2 : ℝ) * (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => (B y).inverse) x‖ *
        ‖iteratedFDeriv ℝ (q - i + 1) B x‖) * ‖u‖ * ‖v‖ := by
  have hInv := hi.contDiffAt_map_inverse.comp x hB
  have zmL : Qi ℝ ∞
      (fun y => asL (fderiv ℝ B y) u v) x :=
    (j4p u v).contDiff.contDiffAt.comp x (hB.fderiv_right (by simp))
  have h := fGD
    (ContinuousLinearMap.id ℝ ((E →L[ℝ] ℝ) →L[ℝ] E)) hInv zmL q
  have cZD : 0 ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun y => (B y).inverse) x‖ *
      ‖iteratedFDeriv ℝ (q - i) (fun y => asL (fderiv ℝ B y) u v) x‖ :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have h' := h.trans (mul_le_of_le_one_left cZD (ContinuousLinearMap.norm_id_le))
  change ‖iteratedFDeriv ℝ q (fun y => aaZ B y u v) x‖ ≤ _ at h'
  apply h'.trans
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => (B y).inverse) x‖ *
        ((3 / 2 : ℝ) * ‖iteratedFDeriv ℝ (q - i + 1) B x‖ * ‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (zmK hB (q - i) u v)
        (by positivity)
    _ = _ := by ring
end PoincareMT.aaI
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ}
def domain (J : Set ℝ) (e : Qg (Qa ℝ (Fin n)) M) :
    Set (l9 n) := e.source ×ˢ ((fun τ : ℝ => -τ) ⁻¹' interior J)
theorem cyL (e : Qg (Qa ℝ (Fin n)) M) :
    IsOpen (domain J e) :=
  e.open_source.prod (isOpen_interior.preimage continuous_neg)
theorem eSH (e : Qg (Qa ℝ (Fin n)) M) :
    domain (Iio 0) e = e.source ×ˢ Ioi 0 := by
  ext z
  simp [domain]
def density (F : bY n M J)
    (e : Qg (Qa ℝ (Fin n)) M) (z : l9 n) : ℝ :=
  (F.metric (-z.2)).zR e z.1
def principal (F : bY n M J)
    (e : Qg (Qa ℝ (Fin n)) M)
    (i j : Fin n) (z : l9 n) : ℝ :=
  EuclideanSpace.proj i (((F.metric (-z.2)).c7 e z.1).inverse
    (EuclideanSpace.proj j))
def bMp (F : bY n M J)
    (e : Qg (Qa ℝ (Fin n)) M)
    (i j : Fin n) (z : l9 n) : ℝ :=
  aO.Dirichlet.as3 (F.metric (-z.2)) e z.1 i j
theorem lGG (F : bY n M J)
    (e : Qg (Qa ℝ (Fin n)) M)
    (i j : Fin n) (z : l9 n) :
    bMp F e i j z = density F e z * principal F e i j z := rfl
def drift (F : bY n M J)
    (e : Qg (Qa ℝ (Fin n)) M)
    (i : Fin n) (z : l9 n) : ℝ :=
  (density F e z)⁻¹ * ∑ j, Canonical.wW j (bMp F e j i) z
end PoincareMT.bY.aAD
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
abbrev u1A := @bIH
structure dQ1
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} (P : aMw D.flow T W)
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    (B : aGH)
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    (X : boD D W P K C H B A q ag7 ari) where
  alpha : ∀ s : Set.Icc (0 : ℝ) T,
    HomotopyGroup.Pi 2
      (yW (M := (P.component s).carrier.carrier))
      (aky (P.component s).basepoint)
  oMP : ∀ s, alpha s = (X.slice s).alpha
  u1x :
    (X.slice ⟨0, ⟨le_rfl, X.fNa⟩⟩).cH2
        (alpha ⟨0, ⟨le_rfl, X.fNa⟩⟩) ≠ 1
  bhi : ∀ {a b : ℝ}
      (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
      (hJ : Disjoint D.flow.lG (Set.Ioc a b)),
      u1A B
      (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).basepoint
        (P.component ⟨b, ⟨ha.trans hab.le, hb⟩⟩).basepoint
        (bAt
          (P.bhi
            ⟨a, ⟨ha, hab.le.trans hb⟩⟩
            ⟨b, ⟨ha.trans hab.le, hb⟩⟩ hab hJ))
        (alpha ⟨a, ⟨ha, hab.le.trans hb⟩⟩)
        (alpha ⟨b, ⟨ha.trans hab.le, hb⟩⟩)
  dQW : ∀ (S : Set.Icc (0 : ℝ) T)
      (hS : S.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice S.1).carrier),
      ∀ hdelta : D.flow.parameters.delta S.1 <
        bST D.flow.aj5,
      ∀ hh : D.flow.parameters.h S.1 <
        bSU D.flow.aj5,
      ∀ (eta : ℝ) (jh : 0 < eta),
      ∀ s : Set.Icc (0 : ℝ) T,
        ∀ iJ : S.1 - (X.dQW S hS hpost hdelta hh eta jh).delta < s.1,
        ∀ aeP : s.1 < S.1,
        ∀ aw7 : (D.flow.event S.1 hS).kQ < s.1,
        ∀ hJ : Disjoint D.flow.lG
          (Set.Ioc (D.flow.event S.1 hS).kQ s.1),
        let E := (X.dQW S hS hpost hdelta hh eta jh).transport
          s iJ aeP aw7 hJ
        And (HEq E.pre.alpha (alpha s))
          (And (HEq E.post.alpha (alpha S))
            (bfF.map
              (B.transport 2) E.jzT.loop
              (aBg (n := 2) E.loop.map
                (E.loop.caT (rfl :
                  E.f (P.component s).basepoint =
                    E.f (P.component s).basepoint)) E.pre.alpha) =
                E.post.alpha))
noncomputable def ljM
    {g₀ : k5}
    {D : ayb.{u} g₀}
    (W : aFb D.flow)
    {T : ℝ} (P : aMw D.flow T W)
    (mK : dBo D.flow (Set.Icc 0 T))
    (hscalar : esu D.flow (Set.Icc 0 T))
    (K : aO9 D)
    (C : aRf D K)
    (H : aUv D W P K C)
    (B : aGH)
    (A : baw D W P K C H B)
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    (ag7 : b5R.{u} S.quotient)
    {aoN : aLi.{u}}
    (ari : a1z ag7.toaVC aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7.toaVC aPI ari)
    (bhg : ffZ.{u}) :
    {X : boD D W P K C H B A S.quotient
        ag7.toaVC ari //
      jzO S initial X} :=
  Classical.choice
    (bhg D W P mK hscalar K C H B A S initial ag7 ari aPI bAs)
structure cRd
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    (X : boD D W P K C H B A q ag7 ari)
    (L : dQ1 P B X) where
  T₁ : ℝ
  T₂ : ℝ
  ordered : 0 ≤ T₁ ∧ T₁ ≤ T₂ ∧ T₂ ≤ T
  esz : jzS
    (↑P.lG : Set ℝ) T₁ T₂
  oMQ :
    ff9 q
      (X.slice ⟨T₁, ⟨ordered.1, ordered.2.1.trans ordered.2.2⟩⟩).metric
      (P.component ⟨T₁, ⟨ordered.1, ordered.2.1.trans ordered.2.2⟩⟩).basepoint
      (X.slice ⟨T₁, ⟨ordered.1, ordered.2.1.trans ordered.2.2⟩⟩).alpha
  u1y :
    ff9 q
      (X.slice ⟨0, ⟨le_rfl, X.fNa⟩⟩).metric
      (P.component ⟨0, ⟨le_rfl, X.fNa⟩⟩).basepoint
      (X.slice ⟨0, ⟨le_rfl, X.fNa⟩⟩).alpha
def cRd.profile
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    (L : dQ1 P B X)
    (I : cRd X L)
    (HX : cAt X) : bWX X HX :=
  { T₁ := I.T₁
    T₂ := I.T₂
    ordered := I.ordered
    esz := I.esz }
structure icp
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    (L : dQ1 P B X) (I : cRd X L)
    (HX : cAt X) where
  profile : oMw (cRd.profile L I HX)
  ae1X :
    X.width (bWX.start (cRd.profile L I HX)) =
      b04
        (X.slice (bWX.start (cRd.profile L I HX))).metric
        (X.slice (bWX.start (cRd.profile L I HX))).family
  ae1Y : ∀ s : Set.Icc (0 : ℝ) T,
    (X.slice s).cH2 (L.alpha s) ≠ 1
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
universe u
namespace PoincareMT
def gwS : Prop :=
  ∀ {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    (X : boD D W P K C H B A q ag7 ari)
    (HX : cAt X)
    (I : bWX X HX),
    Nonempty (oMw I)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Topology
universe u
namespace PoincareMT
private theorem u3N
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    {HX : cAt X}
    (I : bWX X HX) (t : Set.Icc I.T₁ I.T₂) :
    0 < 1 + 4 * t.1 := by
  have hT₁ : 0 ≤ I.T₁ := I.ordered.1
  have ht : I.T₁ ≤ t.1 := t.2.1
  linarith
theorem jAt
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    {HX : cAt X}
    (I : bWX X HX) (t : Set.Icc I.T₁ I.T₂) :
    Qu (bLW I) (-2 * Real.pi +
      3 * bLW I t.1 / (1 + 4 * t.1)) t.1 := by
  have hA : 0 < 1 + 4 * t.1 := u3N I t
  have hA1 : 0 < 1 + 4 * I.T₁ := by linarith [I.ordered.1]
  have hnum : Qu (fun x : ℝ => 1 + 4 * x) 4 t.1 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id t.1).const_mul 4).add_const 1
  have hquot : Qu
      (fun x : ℝ => (1 + 4 * x) / (1 + 4 * I.T₁))
      (4 / (1 + 4 * I.T₁)) t.1 := by
    simpa using hnum.div_const (1 + 4 * I.T₁)
  have kMQ := hquot.rpow_const (p := (3 : ℝ) / 4)
    (Or.inl (ne_of_gt (div_pos hA hA1)))
  have u3O := hnum.rpow_const (p := (3 : ℝ) / 4) (Or.inl (ne_of_gt hA))
  have fO := kMQ.const_mul (bLW I I.T₁)
  have kJ := (u3O.const_mul
      (2 * Real.pi * Real.rpow (1 + 4 * I.T₁) ((1 : ℝ) / 4)))
  have apq := hnum.const_mul (2 * Real.pi)
  have oC : bLW I I.T₁ = X.width I.start := by
    dsimp [bLW]
    rw [div_self (ne_of_gt hA1)]
    rw [Real.one_rpow, mul_assoc, ← Real.rpow_add hA1]
    norm_num
  dsimp [bLW]
  convert (fO.add kJ).sub apq using 1 <;> try rfl
  · funext x
    rw [oC]
    dsimp [bLW]
  · rw [oC]
    have hratio : 0 < (1 + 4 * t.1) / (1 + 4 * I.T₁) := div_pos hA hA1
    rw [Real.rpow_sub hratio, Real.rpow_sub hA]
    rw [Real.div_rpow hA.le hA1.le, Real.div_rpow hA.le hA1.le]
    ring_nf
    simp only [Real.rpow_one, inv_inv]
    have hAt : 1 + t.1 * 4 ≠ 0 := by nlinarith [hA]
    have u3P : 1 + I.T₁ * 4 ≠ 0 := by nlinarith [hA1]
    field_simp [hAt, u3P] <;> ring_nf
    have u3Q : (1 + I.T₁ * 4) ^ ((1 : ℝ) / 4) =
        Real.rpow (1 + I.T₁ * 4) ((1 : ℝ) / 4) := rfl
    rw [u3Q]
    ring
theorem oNu
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    {HX : cAt X}
    (I : bWX X HX) :
    bLW I I.T₁ = X.width I.start := by
  have hA1 : 0 < 1 + 4 * I.T₁ := by linarith [I.ordered.1]
  dsimp [bLW]
  rw [div_self (ne_of_gt hA1)]
  rw [Real.one_rpow, mul_assoc, ← Real.rpow_add hA1]
  norm_num
theorem u3R
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    {HX : cAt X} (I : bWX X HX)
    {a b : ℝ} (ha : I.T₁ ≤ a) (hab : a ≤ b) (hb : b ≤ I.T₂)
    (f : ℝ → ℝ) (hf : Qo f (Set.Icc a b))
    (lB : ∀ t : Set.Icc a b, 0 < 1 + 4 * t.1)
    (yI : ∀ s : ℝ, s ∈ Set.Icc a b → s < b → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Set.Icc a b → s < t →
        t < s + δ →
        (f t - f s) / (t - s) ≤
          -2 * Real.pi + 3 * f s / (1 + 4 * s) + ε)
    (oC : f a ≤ bLW I a) :
    ∀ t : Set.Icc a b, f t.1 ≤ bLW I t.1 := by
  have u3S : Qo (bLW I) (Set.Icc a b) := by
    intro s hs
    have hsI : s ∈ Set.Icc I.T₁ I.T₂ :=
      ⟨ha.trans hs.1, hs.2.trans hb⟩
    exact (jAt I ⟨s, hsI⟩).continuousAt.continuousWithinAt
  let J : lkq a b :=
    { ordered := hab
      f := f
      ffC := hf
      G := bLW I
      fNd := by
        intro t ht
        exact lB ⟨t, ht⟩
      oNv := oC
      oNw := u3S
      icH := by
        intro s hs hslt ε hε
        exact yI s hs hslt ε hε
      jzX := by
        intro t ht
        have htI : t ∈ Set.Icc I.T₁ I.T₂ :=
          ⟨ha.trans ht.1, ht.2.trans hb⟩
        exact (jAt I ⟨t, htI⟩).hasDerivWithinAt }
  intro t
  exact (Classical.choice (u3T a b J)).comparison t t.2
theorem u3K
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {X : boD D W P K C H B A q ag7 ari}
    (HX : cAt X) (I : bWX X HX)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ I.T₂)
    (hI : I.T₁ ≤ a) (hJ : Disjoint D.flow.lG (Set.Ioc a b))
    (oC : X.width (bWX.time I ⟨a, ⟨hI, hab.le.trans hb⟩⟩) ≤ bLW I a) :
    ∀ t : Set.Icc a b,
      X.width ⟨t.1, ha.trans t.2.1,
        t.2.2.trans (hb.trans I.ordered.2.2)⟩ ≤ bLW I t.1 := by
  have hbT : b ≤ T := hb.trans I.ordered.2.2
  let R := Classical.choice (X.icG ha hab hbT hJ)
  let Q := R.input
  let MC := R.conclusion
  let embed : Set.Icc a b → Set.Icc (0 : ℝ) T :=
    fun s => ⟨s.1, ha.trans s.2.1, s.2.2.trans hbT⟩
  have oT (s : Set.Icc a b) : X.width (embed s) = bhh Q s := by
    have h := R.ff8 s
    have heq : R.interval s = embed s := by
      ext
      exact R.ff7 s
    simpa [embed, heq] using h
  let f : ℝ → ℝ := fun x =>
    if hx : x ∈ Set.Icc a b then bhh Q ⟨x, hx.1, hx.2⟩ else 0
  have hcont : Qo f (Set.Icc a b) := by
    apply continuousOn_iff_continuous_restrict.mpr
    have heq : (Set.Icc a b).domRestrict f =
        (fun s : Set.Icc a b => bhh Q s) := by
      funext s
      dsimp [Set.domRestrict, f]
      split
      · rfl
      · rename_i hfalse
        exact (hfalse s.property).elim
    rw [heq]
    exact continuous_iff_continuousAt.mpr (fun s => MC.jzK s)
  have lB : ∀ t : Set.Icc a b, 0 < 1 + 4 * t.1 := by
    intro t
    have : 0 ≤ t.1 := ha.trans t.2.1
    linarith
  have yI : ∀ s : ℝ, s ∈ Set.Icc a b → s < b → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Set.Icc a b → s < t →
        t < s + δ →
        (f t - f s) / (t - s) ≤
        -2 * Real.pi + 3 * f s / (1 + 4 * s) + ε := by
    intro s hs hsb ε hε
    let ss : Set.Icc (0 : ℝ) T := embed ⟨s, hs.1, hs.2⟩
    obtain ⟨δ, hδ, hquot⟩ := HX.icH ss
      (by dsimp [ss, embed]; exact lt_of_lt_of_le hsb hbT) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro t ht hst hts
    have icY := hquot (embed ⟨t, ht.1, ht.2⟩) hst hts
    have hwt := oT ⟨t, ht.1, ht.2⟩
    have hws := oT ⟨s, hs.1, hs.2⟩
    have hws' : X.width ss = bhh Q ⟨s, hs.1, hs.2⟩ := by simpa [ss] using hws
    have hnonneg := HX.gwX ss
    have nW := X.clO ss
    change -6 / (1 + 4 * s) ≤ X.d7I ss at nW
    have hden : 0 < 1 + 4 * s := by linarith [ha.trans hs.1]
    simp only [f, dif_pos ht, dif_pos hs]
    rw [← hwt, ← hws]
    have hmul : 0 ≤ ((6 / (1 + 4 * s) + X.d7I ss) / 2) *
        bhh Q ⟨s, hs.1, hs.2⟩ := by
      have guT : 0 ≤ 6 / (1 + 4 * s) + X.d7I ss := by
        have hid : 6 / (1 + 4 * s) = -(-6 / (1 + 4 * s)) := by ring
        rw [hid]
        linarith
      have u3U : 0 ≤ bhh Q ⟨s, hs.1, hs.2⟩ :=
        MC.gwX ⟨s, hs.1, hs.2⟩
      exact mul_nonneg (div_nonneg guT (by norm_num)) u3U
    change (X.width (embed ⟨t, ht.1, ht.2⟩) - X.width ss) / (t - s) ≤
      -2 * Real.pi - X.d7I ss / 2 * X.width ss + ε at icY
    rw [hws] at icY
    rw [hwt] at icY
    have hrel : -X.d7I ss / 2 * bhh Q ⟨s, hs.1, hs.2⟩ ≤
        3 * bhh Q ⟨s, hs.1, hs.2⟩ / (1 + 4 * s) := by
      field_simp [ne_of_gt hden] at hmul ⊢
      nlinarith [hmul]
    rw [hws, hwt]
    linarith
  have cRi : f a ≤ bLW I a := by
    dsimp [f]
    rw [dif_pos ⟨le_rfl, hab.le⟩]
    rw [← oT ⟨a, le_rfl, hab.le⟩]
    simpa [bWX.time, embed] using oC
  have hbound := u3R I hI hab.le hb f hcont lB yI cRi
  intro t
  rw [oT t]
  simpa only [f, dif_pos t.property] using hbound t
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
theorem u2k
    (X : boD D W P K C H B A q ag7 ari)
    (s : Set.Icc (0 : ℝ) T) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ t : Set.Icc (0 : ℝ) T,
        s.1 ≤ t.1 → t.1 < s.1 + delta →
          |X.width t - X.width s| < epsilon := by
  by_cases hs : s.1 < T
  · obtain ⟨b, hsb, hb, hJ⟩ := oMZ P s hs
    obtain ⟨J⟩ := X.icG s.2.1 hsb hb hJ
    let s' : Set.Icc s.1 b := ⟨s.1, le_rfl, hsb.le⟩
    obtain ⟨delta, hd, lZ⟩ :=
      Metric.continuousAt_iff.mp (J.conclusion.jzK s') epsilon hepsilon
    refine ⟨min delta (b - s.1), lt_min hd (sub_pos.mpr hsb), ?_⟩
    intro t hst ht
    have htb : t.1 ≤ b := by
      have := min_le_right delta (b - s.1)
      linarith
    let t' : Set.Icc s.1 b := ⟨t.1, hst, htb⟩
    have hdist : dist t' s' < delta := by
      change dist t.1 s.1 < delta
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
      have := min_le_left delta (b - s.1)
      linarith
    have oT := lZ hdist
    have hs_eq : J.interval s' = s := Subtype.ext (J.ff7 s')
    have ht_eq : J.interval t' = t := Subtype.ext (J.ff7 t')
    rw [← J.ff8 t', ← J.ff8 s', ht_eq, hs_eq,
      Real.dist_eq] at oT
    exact oT
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t hst _ht
    have hts : t = s := Subtype.ext (by linarith [t.2.2])
    simpa [hts] using hepsilon
theorem u2l
    (X : boD D W P K C H B A q ag7 ari)
    (s : Set.Icc (0 : ℝ) T)
    (hs : s.1 ∉ (↑P.lG : Set ℝ)) : ContinuousAt X.width s := by
  apply Metric.continuousAt_iff.mpr
  intro epsilon hepsilon
  by_cases hT : 0 < T
  · obtain ⟨a, b, ha, hab, hb, hsab, hJ, rho, jD, iJ⟩ :=
      u2m P hT s hs
    obtain ⟨J⟩ := X.icG ha hab hb hJ
    let s' : Set.Icc a b := ⟨s.1, hsab⟩
    obtain ⟨delta, hd, lZ⟩ :=
      Metric.continuousAt_iff.mp (J.conclusion.jzK s') epsilon hepsilon
    refine ⟨min delta rho, lt_min hd jD, ?_⟩
    intro t ht
    have hdist : |t.1 - s.1| < min delta rho := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using ht
    let t' : Set.Icc a b := ⟨t.1, iJ t (hdist.trans_le (min_le_right _ _))⟩
    have u2n : dist t' s' < delta := by
      change dist t.1 s.1 < delta
      rw [Real.dist_eq]
      exact hdist.trans_le (min_le_left _ _)
    have oT := lZ u2n
    have hs_eq : J.interval s' = s := Subtype.ext (J.ff7 s')
    have ht_eq : J.interval t' = t := Subtype.ext (J.ff7 t')
    rwa [← J.ff8 t', ← J.ff8 s', ht_eq, hs_eq] at oT
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t _ht
    have hts : t = s := Subtype.ext (by linarith [t.2.1, t.2.2, s.2.1, s.2.2])
    simpa [hts] using hepsilon
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {q : aGf}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
theorem u2r
    (X : boD D W P K C H B A q ag7 ari)
    (s : Set.Icc (0 : ℝ) T) (x : (P.component s).carrier.carrier) :
    (X.slice s).connection.aF x =
      (D.flow.connection s.1).aF ((P.component s).inclusion x) := by
  apply (X.slice s).connection.av9
    (D.flow.connection s.1) isOpen_univ (P.component s).aBh.contMDiffOn
    (fun y _ v w => ?_) (Set.mem_univ x)
  rw [← X.oMj s]
  exact ((X.slice s).amg y v w).symm
theorem u2s
    (X : boD D W P K C H B A q ag7 ari)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint D.flow.lG (Set.Ioc a b))
    (x : (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).carrier.carrier) :
    ((X.icF ha hab hb hJ).connection a).aF x =
      (X.slice ⟨a, ⟨ha, hab.le.trans hb⟩⟩).connection.aF x := by
  let s : Set.Icc (0 : ℝ) T := ⟨a, ⟨ha, hab.le.trans hb⟩⟩
  let slab := D.flow.am3 a b hab
    (fun _u hu => P.afN ⟨ha.trans hu.1, hu.2.trans hb⟩) hJ
  let a' : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
  have hscalar := (slab.flow.connection a).av9
    (D.flow.connection a) isOpen_univ (slab.identify a').contMDiff.contMDiffOn
    (fun y _ v w => (slab.amg a' y v w).symm)
    (Set.mem_univ ((P.component s).inclusion x))
  rw [slab.bqI] at hscalar
  exact (X.oMk ha hab hb hJ a' x).trans
    (hscalar.trans (u2r X s x).symm)
theorem u2t
    (X : boD D W P K C H B A q ag7 ari)
    (s : Set.Icc (0 : ℝ) T) (hs : s.1 < T)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ t : Set.Icc (0 : ℝ) T, s.1 < t.1 → t.1 < s.1 + delta →
        (X.width t - X.width s) / (t.1 - s.1) ≤
          -2 * Real.pi - X.d7I s / 2 * X.width s + epsilon := by
  obtain ⟨b, hsb, hb, hJ⟩ := oMZ P s hs
  obtain ⟨J⟩ := X.icG s.2.1 hsb hb hJ
  let s' : Set.Icc s.1 b := ⟨s.1, le_rfl, hsb.le⟩
  have hscalar : aSJ J.input.flow s.1 = X.d7I s := by
    rw [X.oMl, J.oMh]
    unfold aSJ
    congr 2
    funext x
    exact u2s X s.2.1 hsb hb hJ x
  obtain ⟨delta, hd, hbound⟩ :=
    J.conclusion.oMe s' hsb epsilon hepsilon
  refine ⟨min delta (b - s.1), lt_min hd (sub_pos.mpr hsb), ?_⟩
  intro t hst ht
  have htb : t.1 ≤ b := by
    have := min_le_right delta (b - s.1)
    linarith
  let t' : Set.Icc s.1 b := ⟨t.1, hst.le, htb⟩
  have dyQ : t.1 < s.1 + delta := by
    have := min_le_left delta (b - s.1)
    linarith
  have h := hbound t' hst dyQ
  have hs_eq : J.interval s' = s := Subtype.ext (J.ff7 s')
  have ht_eq : J.interval t' = t := Subtype.ext (J.ff7 t')
  rw [← J.ff8 t', ← J.ff8 s', ht_eq, hs_eq] at h
  exact hscalar ▸ h
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT
theorem u2h
    {A : l5.{u}}
    (C : aAY A)
    (S : aPQ.{u})
    (slice : b05 S.quotient C)
    {a b T : ℝ}
    (ag7 : aVC.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7 aPI ari)
    (eOB : bY 3 C.carrier.carrier (Set.Icc a b))
    (ff6 : Set.Icc (0 : ℝ) T → ℝ)
    (events : Set ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint events (Set.Ioc a b))
    (input : bLt C.carrier.carrier a b)
    (anc : input.flow = eOB)
    (acg : input.family = slice.family)
    (u2i : ∀ t : Set.Icc a b, ∃ x : C.carrier.carrier,
      (input.flow.connection t.1).aF x =
        aSJ input.flow t.1)
    (u2j : Continuous (fun t : Set.Icc a b =>
      aSJ input.flow t.1))
    (oT : ∀ s : Set.Icc a b,
      ff6 ⟨s.1, ⟨ha.trans s.2.1, s.2.2.trans hb⟩⟩ = bhh input s) :
    Nonempty (jzR ag7 ari eOB ff6 events
      (a := a) (b := b) (T := T)) := by
  have hrep : bLY S.quotient C.basepoint slice.alpha input.family := by
    rw [acg]
    exact slice.represents
  let eOC := u2d input hab C.connected
    C.basepoint slice.aRI
    S
    slice.alpha hrep slice.cH2 slice.jzU
    u2i u2j
  exact u2g ag7 ari aPI bAs eOB ff6
    events ha hab hb hJ input anc eOC oT
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
  {H : alT G T τ x E}
theorem u5v
    (A : bFL G T τ x E H) {c : ℝ} (hc : 0 < c) :
    (∫ Z, Real.exp (-c * G.e9.q8.inner x Z Z)
      ∂A.bvL.btp) = Real.rpow (Real.pi / c) ((n : ℝ) / 2) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (G.Horizontal x) :=
    A.bvL.bcm.finiteDimensional_of_finite
  rw [A.bvL.idh]
  exact oOm (n := n) (E := G.Horizontal x)
    A.bvL.bcm
    (G.e9.q8.inner x) A.bvL.fNA hc
theorem oOn
    (A : bFL G T τ x E H) {c : ℝ} (hc : 0 < c) :
    Integrable (fun Z => Real.exp (-c * G.e9.q8.inner x Z Z))
      A.bvL.btp := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (G.Horizontal x) :=
    A.bvL.bcm.finiteDimensional_of_finite
  rw [A.bvL.idh]
  exact u5w (n := n) (E := G.Horizontal x)
    A.bvL.bcm
    (G.e9.q8.inner x) A.bvL.fNA hc
theorem u5x
    (S : esO G)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : Qx W) (hWH : W ⊆ H.carrier)
    {a : ℝ} (ha : ∀ Z ∈ W, a ≤ G.e9.q8.inner x Z Z) :
    bvK A W ≤
      (Real.rpow 2 (n : ℝ) * Real.rpow (2 * Real.pi) ((n : ℝ) / 2)) *
        Real.exp (-a / 2) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have oOo : (fun Z => Real.exp (-G.e9.q8.inner x Z Z / 2)) =
      (fun Z => Real.exp (-(1 / 2 : ℝ) * G.e9.q8.inner x Z Z)) := by
    funext Z
    congr 1
    ring
  have kF : Integrable
      (fun Z => Real.exp (-G.e9.q8.inner x Z Z / 2))
      A.bvL.btp := by
    rw [oOo]
    exact oOn A (by norm_num)
  have heval : (∫ Z, Real.exp (-G.e9.q8.inner x Z Z / 2)
      ∂A.bvL.btp) =
      Real.rpow (2 * Real.pi) ((n : ℝ) / 2) := by
    rw [oOo, u5v A (by norm_num)]
    congr 1
    ring
  have zQ : Measurable (fun Z => G.e9.q8.inner x Z Z) := by
    have hcont : Continuous (fun Z => G.e9.q8.inner x Z Z) := by
      fun_prop
    exact hcont.measurable
  have htail := u5y zQ hW kF ha
  rw [heval] at htail
  have u5z : Integrable
      (fun Z => Real.exp (-G.e9.q8.inner x Z Z))
      A.bvL.btp := by
    simpa only [neg_one_mul] using oOn A (c := 1) zero_lt_one
  have oOp : A.fgm =
      (fun Z => Real.rpow 2 (n : ℝ) *
        Real.exp (-G.e9.q8.inner x Z Z)) :=
    funext A.oOq
  have z5 : Integrable A.fgm A.bvL.btp := by
    rw [oOp]
    exact u5z.const_mul _
  calc
    bvK A W ≤
        ∫ Z in W, A.fgm Z ∂A.bvL.btp :=
      u5g S A hW hWH z5.integrableOn
    _ = Real.rpow 2 (n : ℝ) *
        ∫ Z in W, Real.exp (-G.e9.q8.inner x Z Z)
          ∂A.bvL.btp := by
      rw [oOp, integral_const_mul]
    _ ≤ Real.rpow 2 (n : ℝ) *
        (Real.exp (-a / 2) * Real.rpow (2 * Real.pi) ((n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left htail.2 (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by ring
theorem u5k (n : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ {X : Type u} [Qb X] {time : X → ℝ} {I : mO}
        {G : wN n X time I}
        {T τ : ℝ} {x : G.Point} {E : acB G T x}
        {H : alT G T τ x E}
        (_S : esO G)
        (A : bFL G T τ x E H)
        {W : Set (G.Horizontal x)},
        Qx W → W ⊆ H.carrier →
        (∀ Z ∈ W, 1 / (64 * ε) ≤ G.e9.q8.inner x Z Z) →
        bvK A W ≤ Real.rpow ε ((n : ℝ) / 2) := by
  obtain ⟨ε₀, hε₀, cQ⟩ := Real.u5A
    (Real.rpow 2 (n : ℝ) * Real.rpow (2 * Real.pi) ((n : ℝ) / 2))
    ((n : ℝ) / 2) (b := (1 / 128 : ℝ)) (by norm_num)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε jAK X instX time I G T τ x E H S A W hW hWH ha
  have htail := u5x S A hW hWH ha
  have cya : -(1 / (64 * ε)) / 2 = -(1 / 128 : ℝ) / ε := by
    field_simp
    ring
  rw [cya] at htail
  exact htail.trans (cQ ε hε jAK)
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem oOr {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y) (hp : ajV p) :
    aMx G T τ₁ τ₂ x y = ag5 G p := by
  apply IsLeast.csInf_eq
  refine ⟨⟨p, rfl⟩, ?_⟩
  rintro a ⟨q, rfl⟩
  exact hp q
theorem u5B {T τ K : ℝ} {x y : G.Point}
    (p : zH G T 0 τ x y) (hp : ajV p)
    (hscalar : ∀ s ∈ Set.Ioo 0 τ,
      -K ≤ afA G.wC (p.curve s)) :
    -K * τ / 3 ≤ aQx G T 0 τ x y := by
  have hτ : 0 < τ := p.ad4
  have heval : (∫ s in (0 : ℝ)..τ, Real.sqrt s) =
      (2 / 3 : ℝ) * τ * Real.sqrt τ := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [Real.rpow_add hτ]
    norm_num
    ring
  have aOh (s : ℝ) : 0 ≤ G.e9.q8.inner (p.curve s)
      (p.zP s) (p.zP s) := by
    by_cases hzero : p.zP s = 0
    · simp [hzero]
    · exact (G.e9.q8.pos _ _ hzero).le
  have afT : -K * ((2 / 3 : ℝ) * τ * Real.sqrt τ) ≤
      ag5 G p := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hτ.le
      ((Real.continuous_sqrt.const_mul (-K)).intervalIntegrable 0 τ)
      p.a7U (fun s hs => show -K * Real.sqrt s ≤
        aD5 G p.curve p.zP s from by
          change -K * Real.sqrt s ≤ Real.sqrt s *
            (afA G.wC (p.curve s) +
              G.e9.q8.inner (p.curve s)
                (p.zP s) (p.zP s))
          rw [mul_comm (-K)]
          exact mul_le_mul_of_nonneg_left
            ((hscalar s hs).trans (le_add_of_nonneg_right (aOh s)))
            (Real.sqrt_nonneg s))
    rw [intervalIntegral.integral_const_mul, heval] at hmono
    exact hmono
  change -K * τ / 3 ≤ aMx G T 0 τ x y / (2 * Real.sqrt τ)
  rw [oOr p hp]
  apply (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hτ))).2
  calc
    (-K * τ / 3) * (2 * Real.sqrt τ) =
        -K * ((2 / 3 : ℝ) * τ * Real.sqrt τ) := by ring
    _ ≤ _ := afT
theorem u5C {T τ K : ℝ} {x : G.Point}
    {E : acB G T x} (H : alT G T τ x E)
    {Z : G.Horizontal x} (hZ : Z ∈ H.carrier)
    (hscalar : ∀ s ∈ Set.Ioo 0 τ,
      -K ≤ afA G.wC (E.gamma Z (Real.sqrt s))) :
    -K * τ / 3 ≤ aQx G T 0 τ x (H.av4 Z) := by
  obtain ⟨p, htrace, hp, _⟩ := H.c0L Z hZ
  apply u5B p hp
  intro s hs
  rw [htrace (Set.Ioo_subset_Icc_self hs)]
  exact hscalar s hs
theorem u5D {T τ K : ℝ} {x : G.Point}
    {E : acB G T x} {H : alT G T τ x E}
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hWH : W ⊆ H.carrier)
    (hscalar : ∀ Z ∈ W, ∀ s ∈ Set.Ioo 0 τ,
      -K ≤ afA G.wC (E.gamma Z (Real.sqrt s))) :
    ∀ q ∈ H.ahe '' W,
      A.density q ≤ Real.rpow τ (-(n : ℝ) / 2) * Real.exp (K * τ / 3) := by
  rintro q ⟨Z, hZ, rfl⟩
  rw [A.gxo _ ⟨Z, hWH hZ, rfl⟩, H.bPn Z (hWH hZ)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg H.ai5.le _)
  apply Real.exp_le_exp.mpr
  have h := u5C H (hWH hZ) (hscalar Z hZ)
  linarith
theorem u5E {T τ K : ℝ} {x : G.Point}
    {E : acB G T x} {H : alT G T τ x E}
    (S : esO G)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : Qx W) (hWH : W ⊆ H.carrier)
    (hscalar : ∀ Z ∈ W, ∀ s ∈ Set.Ioo 0 τ,
      -K ≤ afA G.wC (E.gamma Z (Real.sqrt s)))
    (hfinite : m7 (G.slices (T - τ)).abN
      (H.ahe '' W) ≠ ⊤) :
    bvK A W ≤
      (Real.rpow τ (-(n : ℝ) / 2) * Real.exp (K * τ / 3)) *
        (m7 (G.slices (T - τ)).abN
          (H.ahe '' W)).toReal := by
  have hmono := setIntegral_mono_on
    (A.fgn.mono_set (Set.image_mono hWH))
    (integrableOn_const hfinite) (oN9 S A hW hWH)
    (u5D A hWH hscalar)
  simpa only [bvK, setIntegral_const,
    smul_eq_mul, Measure.real, mul_comm] using hmono
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qf (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
  [T3Space C] [ConnectedSpace C] [SecondCountableTopology C]
  [Qm C] [Qz C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {T iE : ℝ}
  (D : ctB G C K e g F T iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
include D in
theorem vKl (t : (G.oZ.interval K).Point) :
    range (aFR e.toaFv G.slices t) =
      {q : (G.slices t.val).Point | q.val ∈ range e.tol9} := by
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(t, c), rfl⟩
  · intro hq
    refine ⟨D.point_map q.val, Subtype.ext ?_⟩
    exact fQL D hq t q.property
def dCF (t : (G.oZ.interval K).Point) :
    Qg C (G.slices t.val).Point where
  toFun := aFR e.toaFv G.slices t
  invFun := fun q => D.point_map q.val
  source := univ
  target := {q | q.val ∈ range e.tol9}
  map_source' := fun c _ => ⟨(t, c), rfl⟩
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun c _ => D.cIc t c
  right_inv' := fun q hq => Subtype.ext (fQL D hq t q.property)
  open_source := isOpen_univ
  open_target := by
    rw [← vKl D t]
    exact ((fQN D v8).cH7 t).isOpen_range
  continuousOn_toFun :=
    ((fQN D v8).cH7 t).contMDiff.continuous
      |>.continuousOn
  continuousOn_invFun :=
    D.ido.comp continuous_subtype_val.continuousOn (fun _ hq => hq)
theorem jGv (t : (G.oZ.interval K).Point) :
    Qt (𝓡 n) (𝓡 n) ∞ (dCF D v8 t) :=
  ((fQN D v8).cH7 t).contMDiff
theorem o2e (t : (G.oZ.interval K).Point) :
    Qj (𝓡 n) (𝓡 n) ∞ (dCF D v8 t).symm
      (dCF D v8 t).target := by
  let f := dCF D v8 t
  intro q hq
  let c := f.symm q
  have hf : f c = q := f.right_inv hq
  have hl := (fQN D v8).cH7 t c
  have hq' : q ∈ hl.localInverse.source := by
    rw [← hf]
    exact hl.localInverse_mem_source
  have hagree : (f.symm : (G.slices t.val).Point → C) =ᶠ[𝓝 q] hl.localInverse := by
    filter_upwards [hl.localInverse_open_source.mem_nhds hq'] with r hr
    have h := hl.localInverse_right_inv hr
    change f (hl.localInverse r) = r at h
    exact (congrArg f.symm h).symm.trans (f.left_inv (mem_univ _))
  exact ((hl.localInverse_contMDiffOn.contMDiffAt
    (hl.localInverse_open_source.mem_nhds hq')).congr_of_eventuallyEq hagree).contMDiffWithinAt
theorem o2f (t : (G.oZ.interval K).Point)
    (c : C) (v w : Qd (𝓡 n) c) :
    (G.slices t.val).abN.inner (dCF D v8 t c)
      (mfderiv (𝓡 n) (𝓡 n) (dCF D v8 t) c v)
      (mfderiv (𝓡 n) (𝓡 n) (dCF D v8 t) c w) =
      (F.metric t.val).inner c v w :=
  (fQN D v8).dnl t c v w
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
noncomputable def fQF
    (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    arj (M13.aLp G.e9 Q hQ a)
      (M13.bMf G.e9 G.slices Q hQ a) :=
  M13.eul G.wC Q hQ a
noncomputable def atR
    (j5 : aaM.{u} n)
    (acC : avd.{u} n)
    (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    wN n X (fun p => afw Q a (time p))
      (alD Q hQ a I) where
  e9 := M13.aLp G.e9 Q hQ a
  slices := M13.bMf G.e9 G.slices Q hQ a
  oZ := G.oZ
  jN := o1e G.e9 G.oZ G.jN Q hQ a
  wC := fQF G Q hQ a
  d7S := by
    intro p v w
    obtain ⟨v, rfl⟩ := (M13.aB1 G.e9 Q hQ a p).surjective v
    obtain ⟨w, rfl⟩ := (M13.aB1 G.e9 Q hQ a p).surjective w
    have hL := (j5.a1E X time I G.e9 G.slices
      G.oZ G.jN).2 G.wC
    have hL' := (j5.a1E X _ _
      (M13.aLp G.e9 Q hQ a)
      (M13.bMf G.e9 G.slices Q hQ a) G.oZ
      (o1e G.e9 G.oZ G.jN Q hQ a)).2
      (fQF G Q hQ a)
    rw [vH6 G.e9 Q hQ a G.slices G.wC
      (fQF G Q hQ a) hL hL',
      o1k G.e9 G.slices Q hQ a G.wC
        (fQF G Q hQ a) acC]
    exact G.d7S p v w
theorem jGk
    (j5 : aaM.{u} n)
    (acC : avd.{u} n)
    (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : G.Point) :
    afA (atR j5 acC G Q hQ a).wC p =
      Q⁻¹ * afA G.wC p :=
  vH3 G.e9 G.slices Q hQ a G.wC
    (fQF G Q hQ a) acC p
noncomputable def aX8
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) : S.Horizontal p ≃L[ℝ] (M13.aLp S Q hQ a).Horizontal p :=
  ContinuousLinearEquiv.equivOfInverse
    ((Real.sqrt Q)⁻¹ • (M13.aB1 S Q hQ a p).toContinuousLinearMap)
    (Real.sqrt Q • (M13.aB1 S Q hQ a p).symm.toContinuousLinearMap)
    (by intro v; simp [smul_smul, (Real.sqrt_pos.mpr hQ).ne'])
    (by intro v; simp [smul_smul, (Real.sqrt_pos.mpr hQ).ne'])
theorem o09
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) (v w : S.Horizontal p) :
    (M13.aLp S Q hQ a).q8.inner p
      (aX8 S Q hQ a p v) (aX8 S Q hQ a p w) =
        S.q8.inner p v w := by
  change (M13.aLp S Q hQ a).q8.inner p
    ((Real.sqrt Q)⁻¹ • M13.aB1 S Q hQ a p v)
    ((Real.sqrt Q)⁻¹ • M13.aB1 S Q hQ a p w) = _
  simp only [map_smul, smul_apply, smul_eq_mul, M13.dCC]
  have hs : (Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹ * Q = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hQ.le, inv_mul_cancel₀ hQ.ne']
  calc
    _ = ((Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹ * Q) *
        S.q8.inner p v w := by ring
    _ = _ := by rw [hs, one_mul]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Manifold ContDiff Bundle
namespace Poincare.bY.ad8
section Coordinates
variable {I J : Type*} [Fintype I] [Fintype J]
noncomputable def c2k (C : J → I → ℝ) (W : J → ℝ) : I → ℝ :=
  fun a => ∑ i, C i a * W i
noncomputable def cSK (C : J → I → ℝ)
    (U : J → J → ℝ) : I → I → ℝ :=
  fun a b => ∑ i, ∑ j, C i a * C j b * U i j
omit [Fintype I] in
lemma wzA (C : J → I → ℝ) (U : J → J → ℝ)
    (hU : ∀ i j, U i j = -U j i) :
    ∀ a b, cSK C U a b = -cSK C U b a := by
  intro a b
  simp only [cSK, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hU i j]
  ring
private lemma lJt {K L : Type*} [Fintype K] [Fintype L]
    (C : J → I → ℝ) (D : L → K → ℝ) (B : I → K → ℝ)
    (W : J → ℝ) (V : L → ℝ) :
    (∑ i, ∑ j, (∑ a, ∑ b, C i a * B a b * D j b) * W i * V j) =
      ∑ a, ∑ b, B a b * c2k C W a *
        c2k D V b := by
  simp only [c2k, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ a, ∑ b, ∑ j, C i a * B a b * D j b * W i * V j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm_cycle.symm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, C i a * B a b * D j b * W i * V j :=
      Finset.sum_comm_cycle.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
end Coordinates
open PoincareMT
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {I : Type*} [Fintype I]
noncomputable def cha (g : RiemannianMetric n M) (x : M)
    (e : I → Qd (𝓡 n) x) :
    I → Fin (Module.finrank ℝ (Qd (𝓡 n) x)) → ℝ :=
  fun i a => g.inner x (e i) (g.orthonormalBasis x a)
lemma lJu (g : RiemannianMetric n M)
    (x : M) (e : I → Qd (𝓡 n) x) (he : LinearIndependent ℝ e) (W : I → ℝ) :
    c2k (cha g x e) W = 0 ↔ W = 0 := by
  classical
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  · intro hW
    have hdecomp (i : I) : e i = ∑ a,
        cha g x e i a • g.orthonormalBasis x a := by
      have h := ((g.orthonormalBasis x).sum_repr' (e i)).symm
      change e i = ∑ a, g.inner x (g.orthonormalBasis x a) (e i) •
        g.orthonormalBasis x a at h
      simpa only [cha, g.symm] using h
    have hsum : ∑ i, W i • e i = 0 := by
      simp_rw [hdecomp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, mul_comm (W _)]
      change (∑ a, c2k (cha g x e) W a •
        g.orthonormalBasis x a) = 0
      rw [hW]
      simp
    exact funext ((Fintype.linearIndependent_iff.mp he) W hsum)
  · rintro rfl
    funext a
    simp [c2k]
lemma wzS (g : RiemannianMetric n M)
    (x : M) (e : I → Qd (𝓡 n) x) (he : LinearIndependent ℝ e)
    (U : I → I → ℝ) :
    cSK (cha g x e) U = 0 ↔ U = 0 := by
  classical
  let C := cha g x e
  constructor
  · intro hU
    have hrow (a) : (fun j => ∑ i, C i a * U i j) = 0 := by
      apply (lJu g x e he _).mp
      funext b
      have hab := congrFun (congrFun hU a) b
      change (∑ j, C j b * ∑ i, C i a * U i j) = 0
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simpa only [cSK, Pi.zero_apply, mul_left_comm, mul_assoc, C]
        using hab
    have hcol (j) : (fun i => U i j) = 0 := by
      apply (lJu g x e he _).mp
      funext a
      exact congrFun (hrow a) j
    funext i j
    exact congrFun (hcol j) i
  · rintro rfl
    funext a b
    simp [cSK]
private lemma pmj (f : I → ℝ) :
    Real.sqrt (∑ i, f i ^ 2) = 0 ↔ f = 0 := by
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg (f i))]
  constructor
  · intro h
    funext i
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).mp h i (Finset.mem_univ i))
  · rintro rfl
    simp
lemma wzT (g : RiemannianMetric n M)
    (x : M) (e : I → TangentSpace (𝓡 n) x) (he : LinearIndependent ℝ e)
    (U : I → I → ℝ) (W : I → ℝ) (hnonzero : U ≠ 0 ∨ W ≠ 0) :
    let C := cha g x e
    Real.sqrt (∑ a, ∑ b, cSK C U a b ^ 2) ≠ 0 ∨
      Real.sqrt (∑ a, c2k C W a ^ 2) ≠ 0 := by
  dsimp only
  rcases hnonzero with hU | hW
  · left
    intro hz
    have hpair := (pmj
      (fun ab : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) =>
        cSK (cha g x e) U ab.1 ab.2)).mp
        (by simpa only [Fintype.sum_prod_type] using hz)
    apply hU
    apply (wzS g x e he U).mp
    funext a b
    exact congrFun hpair (a, b)
  · right
    intro hz
    exact hW ((lJu g x e he W).mp
      ((pmj _).mp hz))
theorem wzU (g : RiemannianMetric n M)
    (x : M) (e : I → TangentSpace (𝓡 n) x) (he : LinearIndependent ℝ e)
    (z : EuclideanSpace ℝ ((I × I) ⊕ I)) (hz : ‖z‖ = 1) :
    let C := cha g x e
    let U := fun i j => z (Sum.inl (i, j))
    let W := fun i => z (Sum.inr i)
    Real.sqrt (∑ a, ∑ b, cSK C U a b ^ 2) ≠ 0 ∨
      Real.sqrt (∑ a, c2k C W a ^ 2) ≠ 0 := by
  apply wzT g x e he
  by_contra h
  push Not at h
  have hz0 : z = 0 := by
    ext (ij | i)
    · exact congrFun (congrFun h.1 ij.1) ij.2
    · exact congrFun h.2 i
  simp only [hz0, norm_zero, zero_ne_one] at hz
omit [Fintype I] in
theorem wzB (g : RiemannianMetric n M)
    (q : bXA n M)
    (he : LinearIndependent ℝ (Poincare.VectorBundle.bmX.vector q.1))
    (hq : ‖q.2‖ = 1) :
    let C := cha g q.1.val.1
      (Poincare.VectorBundle.bmX.vector q.1)
    let U := fun i j => q.2 (Sum.inl (i, j))
    let W := fun i => q.2 (Sum.inr i)
    Real.sqrt (∑ a, ∑ b, cSK C U a b ^ 2) ≠ 0 ∨
      Real.sqrt (∑ a, c2k C W a ^ 2) ≠ 0 :=
  wzU g q.1.val.1 _ he q.2 hq
lemma pmk (g : RiemannianMetric n M)
    {T : r6 n M 2} (hT : vX T)
    (x : M) (e : I → TangentSpace (𝓡 n) x) (W V : I → ℝ) :
    let C := cha g x e
    let b := g.orthonormalBasis x
    (∑ i, ∑ j, T x ![e i, e j] * W i * V j) =
      ∑ a, ∑ c, T x ![b a, b c] * c2k C W a *
        c2k C V c := by
  dsimp only
  simpa only [cha, ← pl1 g hT] using
    lJt (cha g x e) (cha g x e)
      (fun a c => T x ![g.orthonormalBasis x a, g.orthonormalBasis x c]) W V
lemma wzV (g : RiemannianMetric n M)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (e : I → TangentSpace (𝓡 n) x) (U : I → I → ℝ) (W : I → ℝ) :
    let C := cha g x e
    let b := g.orthonormalBasis x
    (∑ i, ∑ j, ∑ k, T x ![e i, e j, e k] * U i j * W k) =
      ∑ a, ∑ c, ∑ d, T x ![b a, b c, b d] * cSK C U a c *
        c2k C W d := by
  let C := cha g x e
  have h := lJt
    (fun (ij : I × I) (ac : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) => C ij.1 ac.1 * C ij.2 ac.2) C
    (fun ac d => T x ![g.orthonormalBasis x ac.1, g.orthonormalBasis x ac.2,
      g.orthonormalBasis x d]) (fun ij => U ij.1 ij.2) W
  simp only [Fintype.sum_prod_type] at h
  simpa only [C, c2k, cSK,
    cha, Fintype.sum_prod_type, ← pl2 g hT] using h
lemma pml (g : RiemannianMetric n M)
    {T : r6 n M 4} (hT : vX T)
    (x : M) (e : I → TangentSpace (𝓡 n) x) (U V : I → I → ℝ) :
    let C := cha g x e
    let b := g.orthonormalBasis x
    (∑ i, ∑ j, ∑ k, ∑ l, T x ![e i, e j, e k, e l] * U i j * V k l) =
      ∑ a, ∑ c, ∑ d, ∑ f, T x ![b a, b c, b d, b f] *
        cSK C U a c * cSK C V d f := by
  let C := cha g x e
  let D := fun (ij : I × I) (ac : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
    Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) => C ij.1 ac.1 * C ij.2 ac.2
  have h := lJt D D
    (fun ac df => T x ![g.orthonormalBasis x ac.1, g.orthonormalBasis x ac.2,
      g.orthonormalBasis x df.1, g.orthonormalBasis x df.2])
    (fun ij => U ij.1 ij.2) (fun kl => V kl.1 kl.2)
  simp only [Fintype.sum_prod_type, D, mul_assoc] at h
  have hexp (i j k l) := pl3 g hT x (e i) (e j) (e k) (e l)
  simp only [mul_assoc] at hexp
  simpa only [C, c2k, cSK,
    cha, Fintype.sum_prod_type, mul_assoc, ← hexp] using h
omit [Fintype I] in
theorem wzC {J : Set ℝ}
    (hC : ai0.{u}) (F : bY n M J) (T₀ t : ℝ)
    (φ : ℝ × M → ℝ) (ψ : ℝ → ℝ) (q : bXA n M) (s : ℝ) :
    let C := cha (F.metric t) q.1.val.1
      (Poincare.VectorBundle.bmX.vector q.1)
    let U := fun i j => q.2 (Sum.inl (i, j))
    let W := fun i => q.2 (Sum.inr i)
    dDF F T₀ φ ψ s q =
      cSJ F T₀ t q.1.val.1 (fun r y => φ (r, y)) ψ
        (cSK C U) (c2k C W) s := by
  let x := q.1.val.1
  let e := Poincare.VectorBundle.bmX.vector q.1
  let U := fun i j => q.2 (Sum.inl (i, j))
  let W := fun i => q.2 (Sum.inr i)
  let D := F.connection s
  have hD := hC.acO n M (F.metric s) D
  have hM := pmk (F.metric t)
    (ioA D hD (s - T₀)) x e W W
  have hP := wzV (F.metric t)
    (dDD D hD) x e U W
  have hR := pml (F.metric t) hD.1 x e U U
  have hg := pmk (F.metric t)
    (bES (F.metric s)) x e W W
  have hI := pml (F.metric t)
    (gD9 (F.metric s)) x e U U
  dsimp only at hM hP hR hg hI
  simp only [aO.wX, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hM hP hR hg
  change (_ + φ (s, x) * _ + ψ s * _) = _
  dsimp only [dDF, fTv]
  change ((∑ i, ∑ j, aLs D (s - T₀) x (e i) (e j) * W i * W j) +
    2 * (∑ i, ∑ j, ∑ k, akR D x (e i) (e j) (e k) * U i j * W k) +
    (∑ i, ∑ j, ∑ k, ∑ l, D.jW x (e i) (e j) (e k) (e l) * U i j * U k l) +
    φ (s, x) * (∑ i, ∑ j, (F.metric s).inner x (e i) (e j) * W i * W j) +
    ψ s * (∑ i, ∑ j, ∑ k, ∑ l,
      bq7 (F.metric s) x ![e i, e j, e k, e l] * U i j * U k l)) = _
  rw [hM, hP, hR, hg, hI]
  simp only [cSJ, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  dsimp only [x, D, U, W, e]
  ring
end Poincare.bY.ad8
end
section
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.air.alU
private theorem wuP
    {E : Type*} [Qe E] [Qn ℝ E] [FiniteDimensional ℝ E]
    {U : Set (E × E)} (hU : IsOpen U) {x : E} (hx : (x, 0) ∈ U)
    {e : E × E → E} (he : Ql ℝ ∞ e U) (he0 : e (x, 0) = x)
    (hed : Qw (fun v => e (x, v)) (ContinuousLinearMap.id ℝ E) 0) :
    ∃ G : Qg (E × E) (E × E),
      (x, 0) ∈ G.source ∧ G.source ⊆ U ∧ (x, x) ∈ G.target ∧
      (∀ z, G z = (z.1, e z)) ∧ Ql ℝ ∞ G.symm G.target := by
  let A := fderiv ℝ e (x, 0)
  have hea := he.contDiffAt (hU.mem_nhds hx)
  have hA := (hea.differentiableAt (by simp)).hasFDerivAt
  have hright (v : E) : A (0, v) = v := by
    have hd := hA.comp 0 ((hasFDerivAt_const x (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
    exact congrArg (fun L : E →L[ℝ] E => L v) (hd.unique hed)
  have hsplit (u v : E) : A (u, v) = A (u, 0) + v := by
    rw [show (u, v) = (u, 0) + (0, v) by ext <;> simp, map_add, hright]
  let L : (E × E) →L[ℝ] (E × E) := (ContinuousLinearMap.fst ℝ E E).prod A
  have hLi : Function.Injective L := by
    intro a b hab
    change (a.1, A a) = (b.1, A b) at hab
    have fO := congrArg Prod.fst hab
    change a.1 = b.1 at fO
    have kJ : A a = A b := congrArg Prod.snd hab
    have hh : A (a.1, 0) + a.2 = A (b.1, 0) + b.2 := by
      simpa only [← hsplit] using kJ
    rw [fO] at hh
    exact Prod.ext fO (add_left_cancel hh)
  let L' : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hLi))
  let H : E × E → E × E := fun z => (z.1, e z)
  have hH : Ql ℝ ∞ H U := contDiffOn_fst.prodMk he
  have hHa := hH.contDiffAt (hU.mem_nhds hx)
  have hdH : Qw H (L' : (E × E) →L[ℝ] (E × E)) (x, 0) :=
    hasFDerivAt_fst.prodMk hA
  have dDx : {z : E × E | ∃ B : (E × E) ≃L[ℝ] (E × E),
      (B : (E × E) →L[ℝ] (E × E)) = fderiv ℝ H z} ∈ 𝓝 (x, 0) := by
    have hn := L'.nhds
    rw [← hdH.fderiv] at hn
    exact (hHa.fderiv_right (m := 0) (by simp)).continuousAt.preimage_mem_nhds hn
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) dDx)
  let G₀ := hHa.toOpenPartialHomeomorph H hdH (by simp)
  let G := G₀.restrOpen (Metric.ball (x, 0) r) Metric.isOpen_ball
  have hxG : (x, 0) ∈ G.source :=
    ⟨hHa.mem_toOpenPartialHomeomorph_source hdH (by simp), Metric.mem_ball_self hr⟩
  have hmap (z : E × E) : G z = (z.1, e z) := rfl
  refine ⟨G, hxG, (fun z hz => (hsub hz.2).1), ?_, hmap, ?_⟩
  · simpa only [hmap, he0] using G.map_source hxG
  · intro y hy
    have hz := G.map_target hy
    obtain ⟨B, hB⟩ := (hsub hz.2).2
    have hsm := hH.contDiffAt (hU.mem_nhds (hsub hz.2).1)
    have hd : Qw G (B : (E × E) →L[ℝ] (E × E)) (G.symm y) := by
      change HasFDerivAt H (B : (E × E) →L[ℝ] (E × E)) (G.symm y)
      rw [hB]
      exact (hsm.differentiableAt (by simp)).hasFDerivAt
    exact (G.contDiffAt_symm hy hd hsm).contDiffWithinAt
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
theorem wur
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    ∃ (W : Set (E × E)) (Γ : E × E → ℝ → M)
        (G : OpenPartialHomeomorph (E × E) (E × E)),
      IsOpen W ∧ (c p, 0) ∈ W ∧ W ⊆ c.target ×ˢ univ ∧
      (∀ z ∈ W, g.og (Γ z) (Ioo (-2 : ℝ) 2) ∧
        Γ z 0 = c.symm z.1 ∧ HasDerivAt (fun t => c (Γ z t)) z.2 0 ∧
        MapsTo (Γ z) (Ioo (-2 : ℝ) 2) U) ∧
      G.source ⊆ W ∧ (c p, c p) ∈ G.target ∧
      (∀ z ∈ G.source, G z = (z.1, c (Γ z 1))) ∧
      ContDiffOn ℝ ∞ G.symm G.target := by
  let E := EuclideanSpace ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  let B := g.c7 c.symm
  let O := c.target ∩ c.symm ⁻¹' U
  have hO : IsOpen O := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).continuousOn
    |>.isOpen_inter_preimage (isOpen_extChartAt_target (I := 𝓡 n) p) hU
  have hpO : c p ∈ O := ⟨mem_extChartAt_target p, by
    change c.symm (c p) ∈ U
    rw [c.left_inv (mem_extChartAt_source p)]
    exact hp⟩
  obtain ⟨V, δ, Φ, hV, hbase, hVO, hδ, hΦ, hΦ0, fkH⟩ :=
    PoincareMT.he9 hO
      ((g.apf p).mono inter_subset_left)
      (fun x hx => g.aDh p hx.1)
      (fun x _ v w => g.symm _ _ _) hpO (0 : E)
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  let S := abq.b9k (E := E) a⁻¹
  let W := S ⁻¹' V
  let Ψ : (E × E) × ℝ → E × E := fun z =>
    abq.b9k a (Φ (S z.1, a * z.2))
  have hW : IsOpen W := hV.preimage S.continuous
  have hxW : (c p, (0 : E)) ∈ W := by
    have hz : S (c p, 0) = (c p, 0) := by ext <;> simp [S]
    change S (c p, 0) ∈ V
    rw [hz]
    exact hbase
  have htime {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : a * t ∈ Ioo (-δ) δ := by
    have hl := mul_lt_mul_of_pos_left ht.1 ha
    have hu := mul_lt_mul_of_pos_left ht.2 ha
    dsimp [a] at *
    constructor <;> nlinarith
  have hΨ : ContDiffOn ℝ ∞ Ψ (W ×ˢ Ioo (-2 : ℝ) 2) := by
    apply (abq.b9k (E := E) a).contDiff.comp_contDiffOn
    exact hΦ.comp
      ((S.contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      (fun z hz => ⟨hz.1, htime hz.2⟩)
  have hΨ0 (z : E × E) (hz : z ∈ W) : Ψ (z, 0) = z := by
    dsimp [Ψ]
    rw [mul_zero, hΦ0 (S z) hz]
    ext <;> simp [S, smul_smul, ha.ne']
  have bXC (z : E × E) (hz : z ∈ W) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      (Ψ (z, t)).1 ∈ O ∧ HasDerivAt (fun s => Ψ (z, s))
        (aMY B (Ψ (z, t))) t := by
    exact ⟨(fkH (S z) hz (a * t) (htime ht)).1,
      abq.goa
        (fkH (S z) hz (a * t) (htime ht)).2.1⟩
  let Γ : E × E → ℝ → M := fun z t => c.symm (Ψ (z, t)).1
  have beR (z : E × E) (hz : z ∈ W) :
      g.og (Γ z) (Ioo (-2 : ℝ) 2) := by
    exact g.dx6 p isOpen_Ioo
      (q := fun t => (Ψ (z, t)).1) (w := fun t => (Ψ (z, t)).2)
      (fun t ht => ⟨(bXC z hz t ht).1.1,
        (bXC z hz t ht).2.fst, (bXC z hz t ht).2.snd⟩)
  have hΓ0 (z : E × E) (hz : z ∈ W) : Γ z 0 = c.symm z.1 := by
    dsimp [Γ]
    rw [hΨ0 z hz]
  have hΓv (z : E × E) (hz : z ∈ W) : HasDerivAt (fun t => c (Γ z t)) z.2 0 := by
    have hd : HasDerivAt (fun t => (Ψ (z, t)).1) z.2 0 := by
      have hh : HasDerivAt (fun t => (Ψ (z, t)).1) (Ψ (z, 0)).2 0 :=
        (bXC z hz 0 (by norm_num)).2.fst
      simpa only [hΨ0 z hz] using hh
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 2)] with t ht
    exact c.right_inv (bXC z hz t ht).1.1
  have iJ : ∀ᶠ v : E in 𝓝 0, (c p, v) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW.mem_nhds hxW)
  obtain ⟨ceR, io6⟩ := g.jjz p
    (fun v => Γ (c p, v))
    (iJ.mono fun v hv t ht => beR _ hv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (iJ.mono fun v hv => (hΓ0 _ hv).trans (c.left_inv (mem_extChartAt_source p)))
    (iJ.mono fun v hv => hΓv _ hv)
  let e : E × E → E := fun z => (Ψ (z, 1)).1
  have he : ContDiffOn ℝ ∞ e W := hΨ.fst.comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, by norm_num⟩)
  have heq : (fun v => e (c p, v)) =ᶠ[𝓝 0] fun v => c (Γ (c p, v) 1) := by
    filter_upwards [iJ] with v hv
    exact (c.right_inv (bXC _ hv 1 (by norm_num)).1.1).symm
  have he0 : e (c p, 0) = c p := by simpa only [ceR] using heq.self_of_nhds
  obtain ⟨G, _, hGW, hGt, a6r, apS⟩ :=
    Poincare.air.alU.wuP hW hxW he he0
      (io6.congr_of_eventuallyEq heq)
  refine ⟨W, Γ, G, hW, hxW, ?_, ?_, hGW, hGt, ?_, apS⟩
  · intro z hz
    exact ⟨(hVO hz).1.1, mem_univ _⟩
  · intro z hz
    exact ⟨beR z hz, hΓ0 z hz, hΓv z hz,
      fun t ht => (bXC z hz t ht).1.2⟩
  · intro z hz
    rw [a6r]
    exact congrArg (fun y => (z.1, y))
      (c.right_inv (bXC z (hGW hz) 1 (by norm_num)).1.1).symm
end PoincareMT.RiemannianMetric
end
end
section
open scoped BigOperators
namespace PoincareMT.bY.Local
universe u
open scoped Manifold ContDiff Bundle _root_.Topology
open Bundle Manifold Set
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 1200000 in
theorem vOY
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let theta := e.localFrameCoeff (𝓡 n) cb
    let Gamma := fun (x : M) (i j l : Fin n) =>
      theta l x (D.connection (E j) x (E i x))
    let L := fun (r : ℕ) (alpha : Fin (r + 4) → Fin n) (z : V) =>
      g.inner (c.symm z)
        (arL D r
          (fun j : Fin (r + 3) => E (alpha j.castSucc)) (c.symm z))
        (E (alpha (Fin.last (r + 3))) (c.symm z))
    ∀ (r : ℕ) (z : V), z ∈ c.target →
      ∀ (i : Fin n) (alpha : Fin (r + 4) → Fin n),
        fderiv ℝ (L r alpha) z (EuclideanSpace.single i 1) =
          L (r + 1) (Fin.cons i alpha) z +
            ∑ j : Fin (r + 4), ∑ p : Fin n,
              Gamma (c.symm z) i (alpha j) p *
                L r (Function.update alpha j p) z := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let N := fun (P A : (y : M) → TangentSpace (𝓡 n) y) y =>
    D.connection A y (P y)
  let K := arL D
  let low := fun r (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) y =>
    g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
  let Gamma := fun (x : M) (i j l : Fin n) => theta l x (N (E i) (E j) x)
  let L := fun (r : ℕ) (alpha : Fin (r + 4) → Fin n) (z : V) =>
    low r (fun j => E (alpha j)) (c.symm z)
  change ∀ (r : ℕ) (z : V), z ∈ c.target →
    ∀ (i : Fin n) (alpha : Fin (r + 4) → Fin n),
      fderiv ℝ (L r alpha) z (EuclideanSpace.single i 1) =
        L (r + 1) (Fin.cons i alpha) z +
          ∑ j : Fin (r + 4), ∑ p : Fin n,
            Gamma (c.symm z) i (alpha j) p *
              L r (Function.update alpha j p) z
  let S := fun W : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have hN (P A : (y : M) → TangentSpace (𝓡 n) y) (hP : S P) (hA : S A) :
      S (N P A) := D.baN e.open_baseSet P A hP hA
  have hK (r : ℕ) (Z : Fin (r + 3) → (y : M) → TangentSpace (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) : S (K r Z) :=
    cBg D e.open_baseSet r Z hZ
  have nW (r : ℕ) (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) :
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (low r Z) e.baseSet :=
    (hK r (Fin.init Z) (fun j => hZ j.castSucc)).inner_bundle (hZ (Fin.last (r + 3)))
  have hrec (W : (y : M) → TangentSpace (𝓡 n) y)
      {x : M} (hx : x ∈ e.baseSet) : W x = ∑ p, theta p x (W x) • E p x :=
    e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb) hx
  have aFt (r : ℕ) {x : M} (hx : x ∈ e.baseSet)
      (Z : Fin (r + 3) → (y : M) → TangentSpace (𝓡 n) y) (hZ : ∀ j, S (Z j))
      (j : Fin (r + 3)) (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
      K r (Function.update Z j W) x =
        ∑ p, theta p x (W x) • K r (Function.update Z j (E p)) x := by
    obtain ⟨A, hA⟩ := cR1 D r x
    have hev (W' : (y : M) → TangentSpace (𝓡 n) y) (hW' : S W') :
        A (Function.update (fun l => Z l x) j (W' x)) = K r (Function.update Z j W') x := by
      have he : (fun l => Function.update Z j W' l x) =
          Function.update (fun l => Z l x) j (W' x) := by
        funext l
        by_cases hl : l = j
        · subst l
          simp only [Function.update_self]
        · simp only [Function.update_of_ne hl]
      rw [← he]
      apply hA e.open_baseSet _ _ hx
      intro l
      by_cases hl : l = j
      · subst l
        simpa only [Function.update_self] using hW'
      · simpa only [Function.update_of_ne hl] using hZ l
    calc
      _ = A (Function.update (fun l => Z l x) j (W x)) := (hev W hW).symm
      _ = A (Function.update (fun l => Z l x) j (∑ p, theta p x (W x) • E p x)) :=
        congrArg (fun v => A (Function.update (fun l => Z l x) j v)) (hrec W hx)
      _ = ∑ p, theta p x (W x) • A (Function.update (fun l => Z l x) j (E p x)) := by
        rw [A.map_update_sum]
        simp only [A.map_update_smul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hev (E p) (hE p)]
  have jG2 (r : ℕ) {x : M} (hx : x ∈ e.baseSet)
      (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) (hZ : ∀ j, S (Z j))
      (j : Fin (r + 4)) (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
      low r (Function.update Z j W) x =
        ∑ p, theta p x (W x) * low r (Function.update Z j (E p)) x := by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [low, Fin.init_update_last, Function.update_self]
      have hh := congrArg (g.inner x (K r (Fin.init Z) x)) (hrec W hx)
      simpa only [map_sum, map_smul, smul_eq_mul] using hh
    · simp only [low, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_ne_last l).symm]
      rw [aFt r hx (Fin.init Z) (fun s => hZ s.castSucc) l W hW]
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  have lC (f : M → ℝ)
      (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet)
      {z : V} (hz : z ∈ c.target) (i : Fin n) :
      fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) f (c.symm z) (E i (c.symm z)) := by
    have hx : c.symm z ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
    have hcs : MDifferentiableAt 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he : e.symmL ℝ (c.symm z) = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ (c.symm z) = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm
        (c (c.symm z)) at hh
      rwa [c.right_inv hz] at hh
    have hframe : E i (c.symm z) = e.symmL ℝ (c.symm z) (EuclideanSpace.single i 1) := by
      calc
        _ = e.basisAt cb hx i := e.localFrame_apply_of_mem_baseSet cb hx
        _ = e.symm (c.symm z) (EuclideanSpace.single i 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, cb,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = _ := (e.symmL_apply hx _).symm
    rw [hframe, ← mfderiv_eq_fderiv]
    change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z (EuclideanSpace.single i 1) = _
    erw [mvfderiv_comp_apply z
      ((hf.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp))
      hcs (EuclideanSpace.single i 1), ← he]
    rfl
  intro r z hz i alpha
  let x := c.symm z
  have hx : x ∈ e.baseSet := by
    simpa only [x, e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  let Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y := fun j => E (alpha j)
  have hZ (j : Fin (r + 4)) : S (Z j) := hE (alpha j)
  have oC : Fin.init (Fin.cons (α := fun _ : Fin (r + 5) =>
      (y : M) → TangentSpace (𝓡 n) y) (E i) Z) =
      Fin.cons (α := fun _ : Fin (r + 4) => (y : M) → TangentSpace (𝓡 n) y)
        (E i) (Fin.init Z) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · simp only [Fin.init, Fin.castSucc_succ, Fin.cons_succ]
  have hnext : low (r + 1) (Fin.cons (E i) Z) x =
      g.inner x (K (r + 1) (Fin.cons (E i) (Fin.init Z)) x)
        (Z (Fin.last (r + 3)) x) := by
    simp only [low, oC, Fin.cons_last]
  have hd := o3O D e.open_baseSet r
    (E i) Z (hE i) hZ hx
  change mvfderiv (𝓡 n) (low r Z) x (E i x) -
    (∑ j, low r (Function.update Z j (N (E i) (Z j))) x) =
      g.inner x (K (r + 1) (Fin.cons (E i) (Fin.init Z)) x)
        (Z (Fin.last (r + 3)) x) at hd
  rw [← hnext] at hd
  have hup (j : Fin (r + 4)) (p : Fin n) :
      Function.update Z j (E p) = (fun l => E (Function.update alpha j p l)) := by
    funext l
    by_cases hl : l = j
    · subst l
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hl]
      rfl
  have hcons : (fun j : Fin (r + 5) =>
      E (Fin.cons (α := fun _ : Fin (r + 5) => Fin n) i alpha j)) =
      Fin.cons (α := fun _ : Fin (r + 5) => (y : M) → TangentSpace (𝓡 n) y)
        (E i) Z := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · simp only [Fin.cons_succ]
      rfl
  have fO : fderiv ℝ (L r alpha) z (EuclideanSpace.single i 1) =
      mvfderiv (𝓡 n) (low r Z) x (E i x) := lC _ (nW r Z hZ) hz i
  have kJ : mvfderiv (𝓡 n) (low r Z) x (E i x) =
      low (r + 1) (Fin.cons (E i) Z) x +
        ∑ j, low r (Function.update Z j (N (E i) (Z j))) x :=
    sub_eq_iff_eq_add.mp hd
  have apq : low (r + 1) (Fin.cons (E i) Z) x =
      L (r + 1) (Fin.cons i alpha) z := by
    dsimp only [L]
    rw [hcons]
  have g9z : (∑ j, low r (Function.update Z j (N (E i) (Z j))) x) =
      ∑ j : Fin (r + 4), ∑ p : Fin n,
        Gamma x i (alpha j) p * L r (Function.update alpha j p) z := by
    apply Finset.sum_congr rfl
    intro j _
    rw [jG2 r hx Z hZ j (N (E i) (Z j)) (hN _ _ (hE i) (hZ j))]
    apply Finset.sum_congr rfl
    intro p _
    rw [hup]
  exact fO.trans (kJ.trans (congrArg₂ (· + ·) apq g9z))
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vOZ
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let theta := e.localFrameCoeff (𝓡 n) cb
    let Gamma := fun (s : ℝ) (x : M) (i j l : Fin n) =>
      theta l x ((F.connection s).connection (E j) x (E i x))
    let G := fun x : M => ContinuousLinearMap.inCoordinates V
      (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
      (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x ((F.metric t).inner x)
    let H := fun (x : M) (i j : Fin n) =>
      (G x).inverse (EuclideanSpace.proj j) i
    let L := fun (alpha : Fin 5 → Fin n) (x : M) =>
      (F.metric t).inner x
        (arL (F.connection t) 1
          (fun j : Fin 4 => E (alpha j.castSucc)) x)
        (E (alpha (Fin.last 4)) x)
    ∀ x ∈ e.baseSet, ∀ i j l : Fin n,
      HasDerivAt (fun s => Gamma s x i j l)
        (∑ v : Fin n, H x l v *
          (-(∑ p : Fin n, ∑ q : Fin n, H x p q * L ![i,p,j,v,q] x) -
            (∑ p : Fin n, ∑ q : Fin n, H x p q * L ![j,p,v,i,q] x) +
            ∑ p : Fin n, ∑ q : Fin n, H x p q * L ![v,p,i,j,q] x)) t := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let N := fun s (i j : Fin n) (x : M) =>
    (F.connection s).connection (E j) x (E i x)
  let Gamma := fun (s : ℝ) (x : M) (i j l : Fin n) => theta l x (N s i j x)
  let G := fun x : M => ContinuousLinearMap.inCoordinates V
    (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x ((F.metric t).inner x)
  let H := fun (x : M) (i j : Fin n) =>
    (G x).inverse (EuclideanSpace.proj j) i
  let L := fun (alpha : Fin 5 → Fin n) (x : M) =>
    (F.metric t).inner x
      (arL (F.connection t) 1
        (fun j : Fin 4 => E (alpha j.castSucc)) x)
      (E (alpha (Fin.last 4)) x)
  change ∀ x ∈ e.baseSet, ∀ i j l : Fin n,
    HasDerivAt (fun s => Gamma s x i j l)
      (∑ v : Fin n, H x l v *
        (-(∑ p : Fin n, ∑ q : Fin n, H x p q * L ![i,p,j,v,q] x) -
          (∑ p : Fin n, ∑ q : Fin n, H x p q * L ![j,p,v,i,q] x) +
          ∑ p : Fin n, ∑ q : Fin n, H x p q * L ![v,p,i,j,q] x)) t
  have hE (i : Fin n) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
      (T% (E i)) e.baseSet := e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  intro x hx i j l
  have lX (v : TangentSpace (𝓡 n) x) :
      theta l x v = (e.continuousLinearMapAt ℝ x v) l := by
    have hh := e.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 n) cb hx
      (FiberBundle.extend V v) l
    rw [FiberBundle.extend_apply_self] at hh
    change theta l x v = _ at hh
    rw [hh]
    simp only [Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, cb, OrthonormalBasis.coe_toBasis_repr_apply,
      Trivialization.linearEquivAt_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    rfl
  have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞
      (fun p : ℝ × M => TotalSpace.mk' V p.2 (N p.1 i j p.2))
      (J ×ˢ e.baseSet) :=
    contMDiffOn_connection_family_apply F.smooth F.connection e.open_baseSet
      (E j) (E i) (hE j) (hE i)
  let W := deriv (fun s => N s i j x) t
  have hW : HasDerivAt (fun s => N s i j x) W t :=
    (c1C (F.metric 0) e.open_baseSet
      (fun s => N s i j) hN ht).1 x hx
  let cov := (EuclideanSpace.proj l).comp (e.continuousLinearMapAt ℝ x)
  have hcov (v : TangentSpace (𝓡 n) x) : cov v = theta l x v := (lX v).symm
  have hd : HasDerivAt (fun s => Gamma s x i j l) (theta l x W) t := by
    simpa only [Function.comp_def, hcov, Gamma] using
      cov.hasFDerivAt.comp_hasDerivAt t hW
  have d7 (u w : V) :
      G x u w = (F.metric t).inner x (e.symmL ℝ x u) (e.symmL ℝ x w) := by
    dsimp only [G]
    rw [inCoordinates_apply_eq₂ (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hx u,
      ← Trivialization.symmL_apply (R := ℝ) e hx w]
    simp only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  have bXk (v : Fin n) : E v x = e.symmL ℝ x (cb v) := by
    dsimp only [E]
    rw [e.localFrame_apply_of_mem_baseSet cb hx]
    simp only [Trivialization.basisAt, Module.Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply]
    exact (Trivialization.symmL_apply (R := ℝ) e hx (cb v)).symm
  have ays : G x (e.continuousLinearMapAt ℝ x W) =
      ∑ v : Fin n, (F.metric t).inner x W (E v x) • EuclideanSpace.proj v := by
    ext w
    rw [d7, e.symmL_continuousLinearMapAt hx]
    have hw : w = ∑ v : Fin n, w v • cb v := by
      simpa only [cb, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr] using (cb.sum_repr w).symm
    nth_rw 1 [hw]
    simp only [map_sum, map_smul, bXk, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro v _
    change w v * _ = _ * w v
    ring
  have hGi : (G x).IsInvertible :=
    (bI5 F.smooth x0).1 (t, x) hx
  have dAx : theta l x W =
      ∑ v : Fin n, H x l v * (F.metric t).inner x W (E v x) := by
    rw [lX]
    change EuclideanSpace.proj l (e.continuousLinearMapAt ℝ x W) = _
    rw [← hGi.inverse_apply_self (e.continuousLinearMapAt ℝ x W), ays]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro v _
    change (F.metric t).inner x W (E v x) * H x l v =
      H x l v * (F.metric t).inner x W (E v x)
    ring
  have hpair (v : Fin n) := o3P
    F ht x0 (E i) (E j) (E v) (hE i) (hE j) (hE v) hx
  have hp (v : Fin n) : (F.metric t).inner x W (E v x) =
      -(∑ p : Fin n, ∑ q : Fin n, H x p q * L ![i,p,j,v,q] x) -
        (∑ p : Fin n, ∑ q : Fin n, H x p q * L ![j,p,v,i,q] x) +
        ∑ p : Fin n, ∑ q : Fin n, H x p q * L ![v,p,i,j,q] x := by
    convert hpair v using 1
    rfl
  rw [dAx] at hd
  simpa only [hp] using hd
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vO0
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let G := fun (s : ℝ) (x : M) (i j : Fin n) =>
      (F.metric s).inner x (E i x) (E j x)
    let A := fun x : M => ContinuousLinearMap.inCoordinates V
      (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
      (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x ((F.metric t).inner x)
    let H := fun (x : M) (p q : Fin n) =>
      (A x).inverse (EuclideanSpace.proj q) p
    let L0 := fun (alpha : Fin 4 → Fin n) (x : M) =>
      (F.metric t).inner x
        (arL (F.connection t) 0
          (fun j : Fin 3 => E (alpha j.castSucc)) x)
        (E (alpha (Fin.last 3)) x)
    ∀ x ∈ e.baseSet, ∀ i j : Fin n,
      HasDerivAt (fun s => G s x i j)
        (-2 * (∑ p : Fin n, ∑ q : Fin n,
          H x p q * L0 ![p,i,j,q] x)) t := by
  classical
  let g := F.metric t
  let D := F.connection t
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := fun (s : ℝ) (x : M) (i j : Fin n) =>
    (F.metric s).inner x (E i x) (E j x)
  let A := fun x : M => ContinuousLinearMap.inCoordinates V
    (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x (g.inner x)
  let H := fun (x : M) (p q : Fin n) => (A x).inverse (EuclideanSpace.proj q) p
  let L0 := fun (alpha : Fin 4 → Fin n) (x : M) =>
    g.inner x (arL D 0
      (fun j : Fin 3 => E (alpha j.castSucc)) x) (E (alpha (Fin.last 3)) x)
  intro x hx i j
  change HasDerivAt (fun s => G s x i j)
    (-2 * (∑ p : Fin n, ∑ q : Fin n, H x p q * L0 ![p,i,j,q] x)) t
  let b := g.orthonormalBasis x
  have hE (p : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E p)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb p
  have hframe (W : TangentSpace (𝓡 n) x) :
      W = ∑ p : Fin n, theta p x W • E p x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V W) hx
  have jU (p : Fin n) (W : TangentSpace (𝓡 n) x) :
      theta p x W = (e.basisAt cb hx).repr W p := by
    simpa only [FiberBundle.extend_apply_self] using
      e.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 n) cb hx
        (FiberBundle.extend V W) p
  have a99 (p q : Fin n) :
      H x p q = ∑ r, theta p x (b r) * theta q x (b r) :=
    cR0 g x0 x hx p q
  have hinner (W : TangentSpace (𝓡 n) x) (r) :
      (∑ q : Fin n, theta q x (b r) * g.inner x W (E q x)) = g.inner x W (b r) := by
    nth_rw 2 [hframe (b r)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have horth (W : TangentSpace (𝓡 n) x) :
      (∑ r, g.inner x W (b r) • b r) = W := by
    have hh := b.sum_repr' W
    change (∑ r, g.inner x (b r) W • b r) = W at hh
    simpa only [g.symm x W] using hh
  have hcoeff (p : Fin n) (W : TangentSpace (𝓡 n) x) :
      (∑ q : Fin n, H x p q * g.inner x W (E q x)) = theta p x W := by
    simp only [a99, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, theta p x (b r) *
          (∑ q : Fin n, theta q x (b r) * g.inner x W (E q x)) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ r, theta p x (b r) * g.inner x W (b r) := by simp only [hinner]
      _ = theta p x (∑ r, g.inner x W (b r) • b r) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [horth]
  have htrace : D.e4 x (E i x) (E j x) =
      ∑ p : Fin n, ∑ q : Fin n, H x p q * L0 ![p,i,j,q] x := by
    calc
      _ = ∑ p : Fin n, theta p x (D.curvature x (E p x) (E i x) (E j x)) := by
        rw [cR3 D x (E i x) (E j x) (e.basisAt cb hx)]
        apply Finset.sum_congr rfl
        intro p _
        rw [jU]
        congr 2
        exact congrArg (fun W : TangentSpace (𝓡 n) x =>
          D.curvature x W (E i x) (E j x)) (e.localFrame_apply_of_mem_baseSet cb hx).symm
      _ = ∑ p : Fin n, ∑ q : Fin n, H x p q * L0 ![p,i,j,q] x := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← hcoeff]
        apply Finset.sum_congr rfl
        intro q _
        congr 1
        rw [bSd D e.open_baseSet
          (E p) (E i) (E j) (hE p) (hE i) (hE j) hx]
        rfl
  have he := (F.equation t (interior_subset ht) x (E i x) (E j x)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  change HasDerivAt (fun s => G s x i j) (-2 * D.e4 x (E i x) (E j x)) t at he
  simpa only [htrace] using he
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vO3
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) (k : ℕ) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let g := F.metric t
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let K := arL (F.connection t)
    let low := fun r (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) y =>
      g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
    let B := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) y =>
      deriv (fun s => (F.connection s).connection Q y (P y)) t
    let rho := fun i j P Q z y =>
      -low 1 ![P, E i, Q, z, E j] y - low 1 ![Q, E i, z, P, E j] y +
        low 1 ![z, E i, P, Q, E j] y
    ∀ (P z : (y : M) → TangentSpace (𝓡 n) y)
      (Y : Fin (k + 3) → (y : M) → TangentSpace (𝓡 n) y),
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) e.baseSet →
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% z) e.baseSet →
      (∀ l, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Y l)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      g.inner x (B P (K k Y) x - ∑ l, K k (Function.update Y l (B P (Y l))) x) (z x) =
        ∑ i, ∑ j, ∑ u, ∑ v, (a x i j * a x u v) *
          (rho i j P (E u) z x * low k (Fin.snoc Y (E v)) x -
            ∑ l, rho i j P (Y l) (E v) x *
              low k (Fin.snoc (Function.update Y l (E u)) z) x) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  dsimp only
  let g := F.metric t
  let D := F.connection t
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := fun y : M => ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
    (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
    x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let K := arL D
  let low := fun r (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) y =>
    g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
  let B := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) y =>
    deriv (fun s => (F.connection s).connection Q y (P y)) t
  let rho := fun i j P Q z y =>
    -low 1 ![P, E i, Q, z, E j] y - low 1 ![Q, E i, z, P, E j] y +
      low 1 ![z, E i, P, Q, E j] y
  intro P z Y hP hz hY x hx
  let S := fun Q : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Q) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have hKY : S (K k Y) :=
    cBg D e.open_baseSet k Y hY
  have hB (l : Fin (k + 3)) : S (B P (Y l)) :=
    (c1C (F.metric 0) e.open_baseSet
      (fun s y => (F.connection s).connection (Y l) y (P y))
      (contMDiffOn_connection_family_apply F.smooth F.connection e.open_baseSet
        (Y l) P (hY l) hP) ht).2
  let b := g.orthonormalBasis x
  have hframe (W : TangentSpace (𝓡 n) x) :
      W = ∑ i : Fin n, theta i x W • E i x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V W) hx
  have acN (i j : Fin n) :
      a x i j = ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  have hinner (W : TangentSpace (𝓡 n) x) (r) :
      (∑ j : Fin n, theta j x (b r) * g.inner x W (E j x)) = g.inner x W (b r) := by
    nth_rw 2 [hframe (b r)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have horth (W : TangentSpace (𝓡 n) x) :
      (∑ r, g.inner x W (b r) • b r) = W := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hh := b.sum_repr' W
    change (∑ r, g.inner x (b r) W • b r) = W at hh
    simpa only [g.symm x W] using hh
  have hcoeff (i : Fin n) (W : TangentSpace (𝓡 n) x) :
      (∑ j : Fin n, a x i j * g.inner x W (E j x)) = theta i x W := by
    simp only [acN, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, theta i x (b r) *
          (∑ j : Fin n, theta j x (b r) * g.inner x W (E j x)) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ r, theta i x (b r) * g.inner x W (b r) := by simp only [hinner]
      _ = theta i x (∑ r, g.inner x W (b r) • b r) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [horth]
  have hrec (W : TangentSpace (𝓡 n) x) :
      W = ∑ i : Fin n, ∑ j : Fin n,
        (a x i j * g.inner x W (E j x)) • E i x := by
    nth_rw 1 [hframe W]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_smul, hcoeff]
  have hpair (A C Z : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hC : S C) (hZ : S Z) :
      g.inner x (B A C x) (Z x) = ∑ i, ∑ j, a x i j * rho i j A C Z x := by
    have hh := o3P
      F ht x0 A C Z hA hC hZ hx
    change g.inner x (B A C x) (Z x) =
      -(∑ i, ∑ j, a x i j * low 1 ![A, E i, C, Z, E j] x) -
        (∑ i, ∑ j, a x i j * low 1 ![C, E i, Z, A, E j] x) +
        ∑ i, ∑ j, a x i j * low 1 ![Z, E i, A, C, E j] x at hh
    rw [hh]
    simp only [rho, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have nW (r : ℕ) (Z : Fin (r + 3) → (y : M) → TangentSpace (𝓡 n) y)
      (w : (y : M) → TangentSpace (𝓡 n) y) :
      low r (Fin.snoc Z w) x = g.inner x (K r Z x) (w x) := by
    simp only [low, Fin.init_snoc, Fin.snoc_last]
  obtain ⟨BT, hBT⟩ := vO4 F ht x
  have o3R (Q : (y : M) → TangentSpace (𝓡 n) y) (hQ : S Q) :
      B P Q x = BT (P x) (Q x) :=
    (hBT e.open_baseSet P Q hP hQ hx).symm
  have hout : g.inner x (B P (K k Y) x) (z x) =
      ∑ u, ∑ v, a x u v *
        ((∑ i, ∑ j, a x i j * rho i j P (E u) z x) * low k (Fin.snoc Y (E v)) x) := by
    rw [o3R _ hKY]
    nth_rw 1 [hrec (K k Y x)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [← o3R (E u) (hE u), hpair P (E u) z hP (hE u) hz, nW]
    ac_rfl
  obtain ⟨T, hT⟩ := cR1 D k x
  let vals := fun l => Y l x
  have hup (l : Fin (k + 3)) (W : (y : M) → TangentSpace (𝓡 n) y) (hW : S W) :
      K k (Function.update Y l W) x = T (Function.update vals l (W x)) := by
    have hh := hT e.open_baseSet (Function.update Y l W)
      (fun j => by
        by_cases hj : j = l
        · subst j; simpa only [Function.update_self] using hW
        · simpa only [Function.update_of_ne hj] using hY j) hx
    change T (fun j => Function.update Y l W j x) =
      K k (Function.update Y l W) x at hh
    refine hh.symm.trans (congrArg T ?_)
    funext j
    by_cases hj : j = l
    · subst j; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj, vals]
  have hin (l : Fin (k + 3)) :
      g.inner x (K k (Function.update Y l (B P (Y l))) x) (z x) =
        ∑ u, ∑ v, a x u v *
          ((∑ i, ∑ j, a x i j * rho i j P (Y l) (E v) x) *
            low k (Fin.snoc (Function.update Y l (E u)) z) x) := by
    rw [hup l _ (hB l)]
    nth_rw 1 [hrec (B P (Y l) x)]
    rw [T.map_update_sum]
    simp only [T.map_update_sum, T.map_update_smul, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [hpair P (Y l) (E v) hP (hY l) (hE v), nW, hup l _ (hE u)]
    ac_rfl
  have aCV (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
      (∑ u, ∑ v, ∑ i, ∑ j, f i j u v) = ∑ i, ∑ j, ∑ u, ∑ v, f i j u v := by
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have vO5 (f : Fin (k + 3) → Fin n → Fin n → Fin n → Fin n → ℝ) :
      (∑ l, ∑ u, ∑ v, ∑ i, ∑ j, f l i j u v) =
        ∑ i, ∑ j, ∑ u, ∑ v, ∑ l, f l i j u v := by
    conv_lhs => arg 2; ext l; rw [aCV]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
  change g.inner x (B P (K k Y) x - ∑ l, K k (Function.update Y l (B P (Y l))) x) (z x) =
    ∑ i, ∑ j, ∑ u, ∑ v, (a x i j * a x u v) *
      (rho i j P (E u) z x * low k (Fin.snoc Y (E v)) x -
        ∑ l, rho i j P (Y l) (E v) x *
          low k (Fin.snoc (Function.update Y l (E u)) z) x)
  rw [map_sub, sub_apply, map_sum, sum_apply, hout]
  simp only [hin, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  apply congrArg₂ (fun A B : ℝ => A - B)
  · rw [aCV]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ac_rfl
  · rw [vO5]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro l _
    ac_rfl
end PoincareMT.bY.Local
section vO6
set_option maxHeartbeats 4000000
namespace PoincareMT.bY.Local.ap6
theorem vO7 {ι V : Type*} [Fintype ι]
    (k : ℕ) (a : ι → ι → ℝ)
    (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (P : V) (Z : Fin (k + 3) → V) (z : V) :
    ((iko k).map (fun r =>
      evaluate r a low E (Fin.cons P (Fin.snoc Z z)))).sum =
      ∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 0 ![P, E (γ 0), E (γ 2), z] *
            low (k + 1) (Fin.cons (E (γ 1)) (Fin.snoc Z (E (γ 3)))) -
          low 0 ![P, E (γ 0), E (γ 1), E (γ 3)] *
            low (k + 1) (Fin.cons (E (γ 2)) (Fin.snoc Z z)) -
          (∑ l, low 0 ![P, E (γ 0), Z l, E (γ 3)] *
            low (k + 1) (Fin.cons (E (γ 1))
              (Fin.snoc (Function.update Z l (E (γ 2))) z))) +
          low 1 ![E (γ 0), P, E (γ 1), E (γ 2), z] *
            low k (Fin.snoc Z (E (γ 3))) +
          low 0 ![P, E (γ 1), E (γ 2), z] *
            low (k + 1) (Fin.cons (E (γ 0)) (Fin.snoc Z (E (γ 3)))) -
          (∑ l, low 0 ![P, E (γ 1), Z l, E (γ 3)] *
            low (k + 1) (Fin.cons (E (γ 0))
              (Fin.snoc (Function.update Z l (E (γ 2))) z))) -
          ∑ l, low 1 ![E (γ 0), P, E (γ 1), Z l, E (γ 3)] *
            low k (Fin.snoc (Function.update Z l (E (γ 2))) z)) := by
  classical
  rw [vO8]
  simp only [vO9, vPa, vPb, vPc,
    vPd, vPe, vPf]
  have hswap (f : Fin (k + 3) → (Fin 4 → ι) → ℝ) :
      (∑ l, ∑ γ, f l γ) = ∑ γ, ∑ l, f l γ := Finset.sum_comm
  simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, hswap, mul_assoc]
  ring
theorem vPg {ι V : Type*} [Fintype ι]
    (k : ℕ) (a : ι → ι → ℝ)
    (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (P : V) (Z : Fin (k + 3) → V) (z : V) :
    let rho := fun (γ : Fin 4 → ι) (A Q w : V) =>
      -low 1 ![A, E (γ 0), Q, w, E (γ 1)] -
        low 1 ![Q, E (γ 0), w, A, E (γ 1)] +
        low 1 ![w, E (γ 0), A, Q, E (γ 1)]
    ((ikp k).map (fun r =>
      evaluate r a low E (Fin.cons P (Fin.snoc Z z)))).sum =
      ∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (rho γ P (E (γ 2)) z * low k (Fin.snoc Z (E (γ 3))) -
          ∑ l, rho γ P (Z l) (E (γ 3)) *
            low k (Fin.snoc (Function.update Z l (E (γ 2))) z)) := by
  classical
  dsimp only
  rw [vPh]
  simp only [vPi, vPj, vPk,
    vPl, vPm, vPn]
  have hswap (f : Fin (k + 3) → (Fin 4 → ι) → ℝ) :
      (∑ l, ∑ γ, f l γ) = ∑ γ, ∑ l, f l γ := Finset.sum_comm
  simp only [sub_mul, add_mul, neg_mul, mul_add, mul_sub, mul_neg,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, hswap, mul_assoc]
  ring
end PoincareMT.bY.Local.ap6
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
namespace ap6
noncomputable def doL :
    (k : ℕ) → List (ap6 k)
  | 0 => [ikq, ikr, iks, ikt,
      iku, ikv, ikw]
  | k + 1 => o3S k (doL k)
end ap6
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vOj
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) (k : ℕ) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let g := F.metric t
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let K := fun s => arL (F.connection s)
    let low := fun r (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) y =>
      g.inner y (K t r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
    ∀ (X : Fin (k + 4) → (y : M) → TangentSpace (𝓡 n) y),
      (∀ j, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X j)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      g.inner x (deriv (fun s => K s k (Fin.init X) x) t -
        ∑ i, ∑ j, a x i j • K t (k + 2)
          (Fin.cons (E i) (Fin.cons (E j) (Fin.init X))) x)
          (X (Fin.last (k + 3)) x) =
        ((ap6.doL k).map (fun r =>
          ap6.evaluate r (a x) (fun m Z => low m Z x) E X)).sum := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  dsimp only
  let g := F.metric t
  let D := F.connection t
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
    (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
    x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let K := fun s => arL (F.connection s)
  let low := fun r (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) y =>
    g.inner y (K t r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
  let b1H := fun r (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) y =>
    g.inner y (deriv (fun s => K s r (Fin.init Z) y) t -
      ∑ i, ∑ j, a y i j • K t (r + 2)
        (Fin.cons (E i) (Fin.cons (E j) (Fin.init Z))) y) (Z (Fin.last (r + 3)) y)
  let ev := fun (r : ℕ) (p : ap6 r)
    (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) y =>
    ap6.evaluate p (a y) (fun m W => low m W y) E Z
  let total := fun (r : ℕ) (ps : List (ap6 r))
    (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) y =>
    (ps.map (fun p => ev r p Z y)).sum
  let S := fun Q : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Q) e.baseSet
  let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) y =>
    D.connection Q y (P y)
  change ∀ X, (∀ j, S (X j)) → ∀ {x}, x ∈ e.baseSet →
    b1H k X x = total k (ap6.doL k) X x
  induction k with
  | zero =>
    intro X hX x hx
    have h0 := vPo F ht x0 X hX hx
    change b1H 0 X x =
      ev 0 ap6.ikq X x +
      ev 0 ap6.ikr X x +
      ev 0 ap6.iks X x +
      ev 0 ap6.ikt X x +
      ev 0 ap6.iku X x +
      ev 0 ap6.ikv X x +
      ev 0 ap6.ikw X x at h0
    simpa only [total, ap6.doL,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      add_assoc] using h0
  | succ k ih =>
    intro W hW x hx
    let P := W 0
    let X := Fin.tail W
    have hP : S P := hW 0
    have hX (j : Fin (k + 4)) : S (X j) := hW j.succ
    have vPp : Fin.cons P X = W := Fin.cons_self_tail W
    rw [← vPp]
    let ps := ap6.doL k
    have hpoint {y : M} (hy : y ∈ e.baseSet) :
        b1H k X y = total k ps X y := ih X hX hy
    have acP : b1H k X =ᶠ[𝓝 x] total k ps X :=
      Filter.eventuallyEq_of_mem (e.open_baseSet.mem_nhds hx) (fun _ hy => hpoint hy)
    have hderiv : mvfderiv (𝓡 n) (b1H k X) x (P x) =
        mvfderiv (𝓡 n) (total k ps X) x (P x) := by
      exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L (P x)) acP.mfderiv_eq
    have hN (l : Fin (k + 4)) : S (N P (X l)) :=
      D.baN e.open_baseSet P (X l) hP (hX l)
    have bCc (l : Fin (k + 4)) :
        b1H k (Function.update X l (N P (X l))) x =
          total k ps (Function.update X l (N P (X l))) x := by
      apply ih _ _ hx
      intro j
      by_cases h : j = l
      · subst j
        simpa only [Function.update_self] using hN l
      · simpa only [Function.update_of_ne h] using hX j
    have hlist := ap6.vPq
      D ps x0 P X hP hX hx
    change mvfderiv (𝓡 n) (total k ps X) x (P x) -
      (∑ l, total k ps (Function.update X l (N P (X l))) x) =
      total (k + 1) (ap6.o3T ps) (Fin.cons P X) x at hlist
    let Y := Fin.init X
    let z := X (Fin.last (k + 3))
    have hY (l : Fin (k + 3)) : S (Y l) := hX l.castSucc
    have hz : S z := hX (Fin.last (k + 3))
    have jG3 : Fin.snoc Y z = X := Fin.snoc_init_self X
    let B := fun (A Q : (y : M) → TangentSpace (𝓡 n) y) y =>
      deriv (fun s => (F.connection s).connection Q y (A y)) t
    let R := fun (A Q Z : (y : M) → TangentSpace (𝓡 n) y) y =>
      D.abO A Q Z y
    let Co := fun (A C : (y : M) → TangentSpace (𝓡 n) y) y =>
      R P A (K t (k + 1) (Fin.cons C Y)) y -
      K t (k + 1) (Fin.cons (R P A C) Y) y -
      (∑ l, K t (k + 1) (Fin.cons C (Function.update Y l (R P A (Y l)))) y) +
      K t 1 ![A, P, C, K t k Y] y +
      R P C (K t (k + 1) (Fin.cons A Y)) y -
      (∑ l, K t (k + 1) (Fin.cons A (Function.update Y l (R P C (Y l)))) y) -
      ∑ l, K t k (Function.update Y l (K t 1 ![A, P, C, Y l])) y
    have hB := vO3
      F ht x0 k P z Y hP hz hY hx
    have jG4 := ap6.vPg
      k (a x) (fun m Z => low m Z x) E P Y z
    dsimp only at jG4
    rw [ap6.lyW] at jG4
    rw [jG3] at jG4
    have vPr : g.inner x
        (B P (K t k Y) x - ∑ l, K t k (Function.update Y l (B P (Y l))) x) (z x) =
        total (k + 1) (ap6.ikp k) (Fin.cons P X) x :=
      hB.trans jG4.symm
    have hCo := vPs
      D x0 k P Y z hP hY hz hx
    have jG5 := ap6.vO7
      k (a x) (fun m Z => low m Z x) E P Y z
    rw [ap6.lyW] at jG5
    conv_lhs at jG5 => rw [jG3]
    simp only [Fin.cons_snoc_eq_snoc_cons] at jG5
    have vPt : g.inner x (∑ i, ∑ j, a x i j • Co (E i) (E j) x) (z x) =
        total (k + 1) (ap6.iko k) (Fin.cons P X) x :=
      hCo.trans jG5.symm
    have hs := vPu
      F ht x0 k hx P X hP hX
    change b1H (k + 1) (Fin.cons P X) x =
      mvfderiv (𝓡 n) (b1H k X) x (P x) -
        (∑ l, b1H k (Function.update X l (N P (X l))) x) +
      g.inner x ((B P (K t k Y) x -
        ∑ l, K t k (Function.update Y l (B P (Y l))) x) +
        ∑ i, ∑ j, a x i j • Co (E i) (E j) x) (z x) at hs
    rw [hs, hderiv]
    simp only [bCc]
    rw [hlist, map_add, add_apply, vPr, vPt]
    simp only [ap6.doL,
      ap6.o3S, ap6.o3U,
      total, List.map_append, List.sum_append]
    rfl
end PoincareMT.bY.Local
end vO6
end
section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology Matrix.Norms.Elementwise
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem vZY
    (g : RiemannianMetric n M)
    (F : Fin n → (y : M) → Qd (𝓡 n) y) {x : M}
    (hF : ∀ a, Qr (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) x)
    (hdet : (aq6 g F x).value.det ≠ 0)
    (k i j : Fin n) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => bI8 (aq6 g F y) k i j) x := by
  have hG : Qr (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
      (fun y r s => (aq6 g F y).value r s) x :=
    (gBV g F hF).of_le (by simp)
  have hI : Qr (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
      (fun y => c1J (fun r s => (aq6 g F y).value r s)) x := by
    have hc : Qr 𝓘(ℝ, Fin n → Fin n → ℝ) 𝓘(ℝ, Fin n → Fin n → ℝ) 1
        c1J (fun r s => (aq6 g F x).value r s) :=
      (lA8 _ hdet).contMDiffAt
    exact hc.comp (f := fun y r s => (aq6 g F y).value r s) x hG
  have hIe (r s : Fin n) : Qk (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (aq6 g F y).value⁻¹ r s) x :=
    (contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hI r) s).mdifferentiableAt
      (by simp)
  have fO (r s t : Fin n) : Qk (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (aq6 g F y).first r s t) x :=
    (jIZ g F hF r s t).mdifferentiableAt (by simp)
  have hterm (l : Fin n) : Qk (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (aq6 g F y).value⁻¹ k l *
        ((aq6 g F y).first i l j +
          (aq6 g F y).first j l i -
          (aq6 g F y).first l i j)) x :=
    (hIe k l).mul (((fO i l j).add (fO j l i)).sub (fO l i j))
  have hsum : Qk (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => ∑ l, (aq6 g F y).value⁻¹ k l *
        ((aq6 g F y).first i l j +
          (aq6 g F y).first j l i -
          (aq6 g F y).first l i j)) x := by
    convert (MDifferentiableAt.sum (t := Finset.univ)
      (fun (l : Fin n) (_ : l ∈ Finset.univ) => hterm l)) using 1
    funext y
    simp only [Finset.sum_apply]
  exact mdifferentiableAt_const.mul hsum
theorem vZZ
    {g : RiemannianMetric n M} (D : aO g)
    (F : Fin n → (y : M) → Qd (𝓡 n) y) {x : M}
    (b : Module.Basis (Fin n) ℝ (Qd (𝓡 n) x))
    (hpoint : ∀ a, F a x = b a)
    (hF : ∀ a, Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (F a)) x)
    (a3X : ∀ a c, VectorField.mlieBracket (𝓡 n) (F a) (F c) x = 0)
    (i j : Fin n) :
    D.connection (F j) x (F i x) =
      ∑ l, bI8 (aq6 g F x) l i j • F l x := by
  classical
  calc
    D.connection (F j) x (F i x) =
        ∑ l, b.repr (D.connection (F j) x (F i x)) l • b l :=
      (b.sum_repr _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [lA9 D F b hpoint hF a3X l i j,
        hpoint l]
theorem vZ0
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (F : Fin n → (y : M) → Qd (𝓡 n) y)
    (hF : ∀ a, Qj (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) U)
    (b : (y : M) → y ∈ U → Module.Basis (Fin n) ℝ (Qd (𝓡 n) y))
    (hpoint : ∀ y (hy : y ∈ U) a, F a y = b y hy a)
    (a3X : ∀ y ∈ U, ∀ a c,
      VectorField.mlieBracket (𝓡 n) (F a) (F c) y = 0)
    {x : M} (hx : x ∈ U) (i j k l : Fin n) :
    (b x hx).repr (D.curvature x (F i x) (F j x) (F k x)) l =
      euS (aq6 g F x) i j k l := by
  let Γ : Fin n → Fin n → Fin n → M → ℝ :=
    fun r a c y => bI8 (aq6 g F y) r a c
  have jI0 (y : M) (hy : y ∈ U) (a : Fin n) :
      Qr (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) y :=
    (hF a).contMDiffAt (hU.mem_nhds hy)
  have hcoeff (y : M) (hy : y ∈ U) (a c : Fin n) :
      D.connection (F c) y (F a y) = ∑ r, Γ r a c y • F r y :=
    vZZ D F (b y hy) (hpoint y hy)
      (fun r => (jI0 y hy r).mdifferentiableAt (by simp)) (a3X y hy) a c
  have hdet : (aq6 g F x).value.det ≠ 0 :=
    ne_of_gt (euQ g F x (b x hx) (hpoint x hx)).det_pos
  have hΓ (r a c : Fin n) :
      Qk (𝓡 n) 𝓘(ℝ, ℝ) (Γ r a c) x :=
    vZY g F (jI0 x hx) hdet r a c
  calc
    _ = jI1 F Γ x i j k l :=
      vZ1 D hU F hF Γ hcoeff hx hΓ
        (b x hx) (hpoint x hx) (a3X x hx) i j k l
    _ = _ := by
      dsimp only [jI1, euS, Γ]
      rw [jI2 g F (jI0 x hx) hdet i l j k,
        jI2 g F (jI0 x hx) hdet j l i k]
theorem o7K
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (F : Fin n → (y : M) → Qd (𝓡 n) y)
    (hF : ∀ a, Qj (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) U)
    (b : (y : M) → y ∈ U → Module.Basis (Fin n) ℝ (Qd (𝓡 n) y))
    (hpoint : ∀ y (hy : y ∈ U) a, F a y = b y hy a)
    (a3X : ∀ y ∈ U, ∀ a c,
      VectorField.mlieBracket (𝓡 n) (F a) (F c) y = 0)
    {x : M} (hx : x ∈ U) (i j : Fin n) :
    D.e4 x (F i x) (F j x) = doZ (aq6 g F x) i j := by
  rw [bY.Local.cPb D x (F i x) (F j x) (b x hx)]
  unfold doZ
  apply Finset.sum_congr rfl
  intro k _
  rw [← hpoint x hx k]
  exact vZ0 D hU F hF b
    hpoint a3X hx k i j k
end PoincareMT.anS
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology InnerProductSpace
open Poincare.aPh
universe u
namespace PoincareMT.bY.Frame
variable {M : Type u} [Qb M] [T2Space M] [CompactSpace M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (Qd (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
omit [T2Space M] [CompactSpace M] [Qh (𝓡 3) ∞ M] in
private theorem cCN (x : M) :
    Module.finrank ℝ (Qd (𝓡 3) x) = 3 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
  simp
theorem yVh
    (ha : 0 ≤ a) (hab : a < b)
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (htrace : ∀ x : M, -6 / (1 + 4 * a) ≤ (F.connection a).aF x)
    (hlog : ∀ x : M, 0 < (F.connection a).agn x →
      2 * (F.connection a).agn x *
        (Real.log ((F.connection a).agn x) + Real.log (1 + a) - 3) ≤
          (F.connection a).aF x)
    {t : ℝ} (ht : t ∈ Ico a b) (x : M)
    (hn : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    (1 + t) • cCT F hC t x ∈ ba8 hn 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  obtain ⟨O, hO, hpO, e, heK, hU⟩ :=
    yU6 (M := M) F hC
      (cCN (M := M)) ht.2
  have cmp := @Poincare.acI.p3s M _ _ _
    (fun y : M => aei (TangentSpace (𝓡 3) y) 2)
    (fun y => inferInstance) (fun y => inferInstance) (fun y => inferInstance)
    (fun y => ba8 (cCN y) 0)
  have mch := @cmp
    (fun y => qaR (E := TangentSpace (𝓡 3) y)
      (cCN y) (show (0 : ℝ) ≤ 0 by rfl))
    (fun y => qaP (E := TangentSpace (𝓡 3) y)
      (cCN y) (show (0 : ℝ) ≤ 0 by rfl))
    (fun y => qaQ (E := TangentSpace (𝓡 3) y)
      (cCN y) (show (0 : ℝ) ≤ 0 by rfl)) O hO hpO e heK
  have mci := @mch
    (fun y s => (1 + s) • cCT F hC s y)
    (fun y s => (1 + s) • gL3 F hC s y)
    (fun y s => dVM (E := TangentSpace (𝓡 3) y) s)
    a t
  have yVi := mci hU
  apply yVi ?_ ?_ ?_ ?_ ?_ x t ⟨ht.1, le_rfl⟩
  · intro y s hs
    exact (yVj F hC ha
      ⟨hs.1, hs.2.trans_lt ht.2⟩ y).hasDerivWithinAt
  · intro R
    obtain ⟨C, hC⟩ := yUt
      (B := M) (V := (TangentSpace (𝓡 3) : M → Type _))
      (cCN (M := M)) R
    exact ⟨C, fun y s hs => hC y s (ha.trans hs.1.le)⟩
  · intro y s hs q hq
    exact yUv (E := TangentSpace (𝓡 3) y)
      (cCN y) (ha.trans hs.1.le) hq
  · intro y s hs q hq _ aaD hmax
    exact yVf F hC hab
      ⟨hs.1.le, hs.2.trans_lt ht.2⟩ cCN y q hq aaD
      (Filter.Eventually.of_forall hmax)
  · intro y
    exact yUP F hC ha hab y
      (cCN y) (htrace y) (hlog y)
theorem uRg
    (ha : 0 ≤ a) (hab : a < b)
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (htrace : ∀ x : M,
      -6 / (1 + 4 * a) ≤ (F.connection a).aF x)
    (hlog : ∀ x : M,
      0 < (F.connection a).agn x →
        2 * (F.connection a).agn x *
          (Real.log ((F.connection a).agn x) +
            Real.log (1 + a) - 3) ≤ (F.connection a).aF x) :
    (∀ t ∈ Ico a b, ∀ x : M,
      -6 / (1 + 4 * t) ≤ (F.connection t).aF x) ∧
    (∀ t ∈ Ico a b, ∀ x : M,
      0 < (F.connection t).agn x →
        2 * (F.connection t).agn x *
          (Real.log ((F.connection t).agn x) +
            Real.log (1 + t) - 3) ≤ (F.connection t).aF x) := by
  refine ⟨qaO ha hab F hC htrace, ?_⟩
  intro t ht x
  exact yUQ
    F hC ha hab x (cCN x) ht
    (yVh ha hab F hC htrace hlog ht x
      (cCN x))
end PoincareMT.bY.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem l1U {J U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hU : IsOpen U) (hIU : Icc a b ⊆ U) (α : ℝ → M)
    (hα : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) :
    Ja (axb F T α) volume a b := by
  have hαI := hα.mono hIU
  have hA := (drB hU α hα (1 : ℝ)).mono hIU
  have ht : Qj (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun s : ℝ ↦ T - s ^ 2) (Icc a b) :=
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
  have hg := (drA F (fun s : ℝ ↦ T - s ^ 2) α
    (jV (n := n) α) (jV (n := n) α) ht hαI hA hA htime).contDiffOn
  have hR := ((jo.azp n M J F).comp (ht.prodMk hαI)
    (fun s hs ↦ ⟨htime s hs, mem_univ _⟩)).contDiffOn
  have hL : Ql ℝ ∞ (axb F T α) (Icc a b) :=
    ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hR).add (contDiffOn_const.mul hg)
  exact hL.continuousOn.intervalIntegrable_of_Icc hab
set_option maxHeartbeats 1200000 in
theorem yYe {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE τ₂ : ℝ)
    (hτ₂ : 0 < τ₂) (hmax : τ₂ ≤ iE) (ko : Icc (T - iE) T ⊆ J)
    (α : ℝ → M)
    (hclosed : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc 0 (Real.sqrt τ₂)))
    (hα : bf7 F T α (Ioo 0 (Real.sqrt τ₂))) :
    ∃ q : adA F T 0 τ₂,
      EqOn q.curve (fun τ ↦ α (Real.sqrt τ)) (Icc 0 τ₂) ∧
      ccp F T 0 τ₂ q := by
  have hroot : 0 < Real.sqrt τ₂ := Real.sqrt_pos.mpr hτ₂
  have hT : T ∈ J := ko ⟨sub_le_self T (hτ₂.le.trans hmax), le_rfl⟩
  have htime (τ : ℝ) (hτ : τ ∈ Icc 0 τ₂) : T - τ ∈ J :=
    ko ⟨sub_le_sub_left (hτ.2.trans hmax) T, sub_le_self T hτ.1⟩
  have yYf (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt τ₂)) : T - s ^ 2 ∈ J := by
    apply htime
    refine ⟨sq_nonneg s, ?_⟩
    simpa only [Real.sq_sqrt hτ₂.le] using
      (sq_le_sq₀ hs.1 (Real.sqrt_nonneg τ₂)).mpr hs.2
  obtain ⟨β, U, hU, hIU, hβ, hβα⟩ := j1P hroot α hclosed
  have hcont : Qo β (Icc (Real.sqrt 0) (Real.sqrt τ₂)) := by
    simpa only [Real.sqrt_zero] using (hβ.mono hIU).continuousOn
  have hreg : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 β (Ioo (Real.sqrt 0) (Real.sqrt τ₂)) := by
    simpa only [Real.sqrt_zero] using
      (hβ.of_le (by simp)).mono (Ioo_subset_Icc_self.trans hIU)
  have hint : Ja (axb F T β) volume
      (Real.sqrt 0) (Real.sqrt τ₂) := by
    simpa only [Real.sqrt_zero] using
      l1U F jo T hroot.le hU hIU β hβ yYf
  let q := dFj F T 0 τ₂ le_rfl hτ₂ hT htime β hcont hreg hint
  have hagree : EqOn q.curve (fun τ ↦ α (Real.sqrt τ)) (Icc 0 τ₂) := by
    intro τ hτ
    exact hβα ⟨Real.sqrt_nonneg τ, Real.sqrt_le_sqrt hτ.2⟩
  have aek : EqOn (aB2 q.curve) α (Ioo 0 (Real.sqrt τ₂)) := by
    intro s hs
    change β (Real.sqrt (s ^ 2)) = α s
    rw [Real.sqrt_sq hs.1.le]
    exact hβα (Ioo_subset_Icc_self hs)
  have zW : bf7 F T (aB2 q.curve)
      (Ioo (Real.sqrt 0) (Real.sqrt τ₂)) := by
    simpa only [Real.sqrt_zero] using hα.congr isOpen_Ioo aek
  have yYg (s : ℝ) (hs : s ∈ Ioo (Real.sqrt 0) (Real.sqrt τ₂)) :
      T - s ^ 2 ∈ interior J :=
    eyZ ko le_rfl hτ₂ hmax hs
  obtain ⟨E, hE⟩ := qcp F jo T isOpen_Ioo zW yYg
  exact ⟨q, hagree, qbo jo q E hE⟩
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [T2Space M]
theorem qcq {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {d e c b : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hdc : d < c) (hec : e < c) (hcb : c < b)
    (htime : ∀ s ∈ Ioo 0 b, T - s ^ 2 ∈ J) {α β γ : ℝ → M}
    (hα : bf7 F T α (Ioo d b))
    (hβ : bf7 F T β (Ioo e b))
    (hαγ : EqOn α γ (Ioo c b)) (hβγ : EqOn β γ (Ioo c b)) :
    EqOn α β (Ioo (max d e) b) := by
  have yYQ : Ioo (max d e) b ⊆ Ioo d b := Ioo_subset_Ioo (le_max_left _ _) le_rfl
  have yYR : Ioo (max d e) b ⊆ Ioo e b := Ioo_subset_Ioo (le_max_right _ _) le_rfl
  let s := (c + b) / 2
  have hs : s ∈ Ioo c b := ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
  apply qcv F jo T isOpen_Ioo isPreconnected_Ioo
    (fun r hr ↦ htime r ⟨hd.trans_lt ((le_max_left d e).trans_lt hr.1), hr.2⟩)
    (hα.mono yYQ) (hβ.mono yYR)
    (show s ∈ Ioo (max d e) b from ⟨(max_lt hdc hec).trans hs.1, hs.2⟩)
  exact eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
    (fun r hr ↦ (hαγ hr).trans (hβγ hr).symm)
set_option maxHeartbeats 1400000 in
theorem yYo {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a₀ c b : ℝ}
    (ha₀ : 0 ≤ a₀) (iEV : a₀ < c) (hcb : c < b)
    (htime : ∀ s ∈ Ioo 0 b, T - s ^ 2 ∈ J) (α₀ : ℝ → M)
    (hα₀ : bf7 F T α₀ (Ioo a₀ b)) :
    ∃ a : ℝ, 0 ≤ a ∧ a < c ∧ ∃ α : ℝ → M,
      bf7 F T α (Ioo a b) ∧ EqOn α α₀ (Ioo c b) ∧
      ∀ d : ℝ, 0 ≤ d → d < c → ∀ β : ℝ → M,
        bf7 F T β (Ioo d b) → EqOn β α₀ (Ioo c b) → a ≤ d := by
  classical
  let S : Set ℝ := {d | 0 ≤ d ∧ d < c ∧ ∃ β : ℝ → M,
    bf7 F T β (Ioo d b) ∧ EqOn β α₀ (Ioo c b)}
  have hS₀ : a₀ ∈ S := ⟨ha₀, iEV, α₀, hα₀, fun _ _ ↦ rfl⟩
  have hSne : S.Nonempty := ⟨a₀, hS₀⟩
  have bqa : BddBelow S := ⟨0, fun d hd ↦ hd.1⟩
  let a := sInf S
  have ha : 0 ≤ a := le_csInf hSne (fun d hd ↦ hd.1)
  have hac : a < c := (csInf_le bqa hS₀).trans_lt iEV
  have hex (r : Ioo a b) : ∃ d : ℝ, 0 ≤ d ∧ d < c ∧ ∃ β : ℝ → M,
      bf7 F T β (Ioo d b) ∧ EqOn β α₀ (Ioo c b) ∧ d < r := by
    obtain ⟨d, hd, hdr⟩ := exists_lt_of_csInf_lt hSne r.property.1
    obtain ⟨hd0, hdc, β, hβ, eef⟩ := hd
    exact ⟨d, hd0, hdc, β, hβ, eef, hdr⟩
  choose d hd0 hdc β hβ eef hdr using hex
  let α : ℝ → M := fun r ↦ if h : r ∈ Ioo a b then β ⟨r, h⟩ r else α₀ r
  have iJ (r : Ioo a b) : α =ᶠ[𝓝 (r : ℝ)] β r := by
    filter_upwards [isOpen_Ioo.mem_nhds r.property,
      isOpen_Ioo.mem_nhds (show (r : ℝ) ∈ Ioo (d r) b from ⟨hdr r, r.property.2⟩)]
      with t ht htd
    have hcomp := qcq F jo T (hd0 ⟨t, ht⟩) (hd0 r)
      (hdc ⟨t, ht⟩) (hdc r) hcb htime (hβ ⟨t, ht⟩) (hβ r)
      (eef ⟨t, ht⟩) (eef r)
    change (if h : t ∈ Ioo a b then β ⟨t, h⟩ t else α₀ t) = β r t
    rw [dif_pos ht]
    exact hcomp ⟨max_lt (hdr ⟨t, ht⟩) htd.1, ht.2⟩
  have hα : bf7 F T α (Ioo a b) := by
    refine ⟨?_, ?_⟩
    · intro r hr
      have hr' : r ∈ Ioo (d ⟨r, hr⟩) b := ⟨hdr ⟨r, hr⟩, hr.2⟩
      exact ((((hβ ⟨r, hr⟩).smooth r hr').contMDiffAt
        (isOpen_Ioo.mem_nhds hr')).congr_of_eventuallyEq (iJ ⟨r, hr⟩)).contMDiffWithinAt
    · intro r hr x hx
      have hr' : r ∈ Ioo (d ⟨r, hr⟩) b := ⟨hdr ⟨r, hr⟩, hr.2⟩
      have hbase := (iJ ⟨r, hr⟩).self_of_nhds
      have hp := mjs F T x (iJ ⟨r, hr⟩)
      have heq := (hβ ⟨r, hr⟩).phase r hr' x (by rwa [← hbase])
      rw [← hp.self_of_nhds] at heq
      exact heq.congr_of_eventuallyEq hp
  refine ⟨a, ha, hac, α, hα, ?_, ?_⟩
  · intro r hr
    have hr' : r ∈ Ioo a b := ⟨hac.trans hr.1, hr.2⟩
    change (if h : r ∈ Ioo a b then β ⟨r, h⟩ r else α₀ r) = α₀ r
    rw [dif_pos hr']
    exact eef ⟨r, hr'⟩ hr
  · intro e he hec γ hγ mjy
    exact csInf_le bqa (show e ∈ S from ⟨he, hec, γ, hγ, mjy⟩)
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 1400000 in
theorem yYr {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u}) (T : ℝ)
    {a d b : ℝ} (ha : 0 < a) (had : a < d) (hdb : d < b)
    (htime : ∀ s ∈ Ioo 0 b, T - s ^ 2 ∈ interior J)
    (α β : ℝ → M) (hα : bf7 F T α (Ioo a b))
    (hβα : EqOn β α (Ioi a)) (x : M)
    (hsrc : MapsTo β (Icc a d) (chartAt (Qa ℝ (Fin n)) x).source)
    (aGI : ℝ → Qa ℝ (Fin n))
    (zW : ∀ s ∈ Icc a d, Qp
      (fun r ↦ (extChartAt (𝓡 n) x (β r), aGI r))
      (aSd F T x (Icc a d) s (extChartAt (𝓡 n) x (β s), aGI s))
      (Icc a d) s) :
    ∃ e : ℝ, 0 ≤ e ∧ e < a ∧ ∃ δ : ℝ → M,
      bf7 F T δ (Ioo e b) ∧ EqOn δ α (Ioo a b) := by
  classical
  let chart := extChartAt (𝓡 n) x
  let z := fun r ↦ (chart (β r), aGI r)
  have hab : a < b := had.trans hdb
  have haC : a ∈ Icc a d := ⟨le_rfl, had.le⟩
  have htarget (r : ℝ) (hr : r ∈ Icc a d) : chart (β r) ∈ chart.target := by
    apply chart.map_source
    simpa only [chart, extChartAt_source] using hsrc hr
  obtain ⟨ε, hε, γ, hWU, hγ, hγ₀, jmH⟩ :=
    yYF F jo T x isOpen_Ioo htime
      (show a ∈ Ioo 0 b from ⟨ha, hab⟩) (chart (β a)) (aGI a) (htarget a haC)
  let W := Ioo (a - 2 * ε) (a + 2 * ε)
  have haW : a ∈ W := ⟨by linarith, by linarith⟩
  have iA5 (r : ℝ) (hr : r ∈ Icc a d) : T - r ^ 2 ∈ J :=
    interior_subset (htime r ⟨ha.trans_le hr.1, hr.2.trans_lt hdb⟩)
  obtain ⟨k₀, yYM, mjx⟩ := exists_between (lt_min had (show a < a + ε by linarith))
  have qcy : k₀ < d := mjx.trans_le (min_le_left d (a + ε))
  have cQ : Icc a k₀ ⊆ Icc a d := Icc_subset_Icc_right qcy.le
  have cRK : Icc a k₀ ⊆ W := by
    intro r hr
    have hk₀ε := mjx.trans_le (min_le_right d (a + ε))
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let f := aSd F T x univ
  let w := b7b F T x γ
  have hz (r : ℝ) (hr : r ∈ Icc a k₀) :
      Qp z (f r (z r)) (Icc a k₀) r := by
    have h := (zW r (cQ hr)).mono cQ
    rw [yYE F jo T x iA5 (cQ hr)
      (htime r ⟨ha.trans_le hr.1, (hr.2.trans qcy.le).trans_lt hdb⟩)
      _ (htarget r (cQ hr))] at h
    exact h
  have hw (r : ℝ) (hr : r ∈ Icc a k₀) :
      Qp w (f r (w r)) (Icc a k₀) r :=
    (hγ.phase r (cRK hr) x (jmH (cRK hr))).hasDerivWithinAt
  have hdom : (a, z a) ∈ Ioo 0 b ×ˢ (chart.target ×ˢ univ) :=
    ⟨⟨ha, hab⟩, htarget a haC, mem_univ _⟩
  have hf : Qi ℝ 1 (Function.uncurry f) (a, z a) :=
    (((mjt F jo T x isOpen_Ioo
      (fun r hr ↦ interior_subset (htime r hr))) _ hdom).contDiffAt
      ((isOpen_Ioo.prod ((isOpen_extChartAt_target (I := 𝓡 n) x).prod isOpen_univ)).mem_nhds
        hdom)).of_le (by simp)
  obtain ⟨k, hak, qcz, hzw⟩ := yYh f yYM hf hz hw hγ₀.symm
  have hkg (r : ℝ) (hr : r ∈ Icc a k) : β r = γ r := by
    have hr₀ : r ∈ Icc a k₀ := ⟨hr.1, hr.2.trans qcz.le⟩
    have heq : chart (β r) = chart (γ r) := congrArg Prod.fst (hzw hr)
    have iED : β r ∈ chart.source := by
      simpa only [chart, extChartAt_source] using hsrc (cQ hr₀)
    have yYN : γ r ∈ chart.source := by
      simpa only [chart, extChartAt_source] using jmH (cRK hr₀)
    exact (chart.left_inv iED).symm.trans
      ((congrArg chart.symm heq).trans (chart.left_inv yYN))
  let e := a - ε
  have heW : e ∈ W := ⟨by dsimp only [e, W]; linarith, by dsimp only [e, W]; linarith⟩
  have he : 0 ≤ e := (hWU heW).1.le
  have hea : e < a := by dsimp only [e]; linarith
  let δ := fun r ↦ if r ≤ a then γ r else α r
  have hδα : EqOn δ α (Ioo a b) := by
    intro r hr
    simp only [δ, if_neg hr.1.not_ge]
  have hδγ : EqOn δ γ (Ioo e k) := by
    intro r hr
    dsimp only [δ]
    split_ifs with hra
    · rfl
    · exact (hβα (lt_of_not_ge hra)).symm.trans
        (hkg r ⟨(lt_of_not_ge hra).le, hr.2.le⟩)
  have yYO : Ioo e k ⊆ W := by
    intro r hr
    have hkε := qcz.trans (mjx.trans_le (min_le_right d (a + ε)))
    exact ⟨by dsimp only [W, e] at *; linarith [hr.1],
      by linarith [hr.2]⟩
  have hδL := (hγ.mono yYO).congr isOpen_Ioo hδγ
  have hδR := hα.congr isOpen_Ioo hδα
  refine ⟨e, he, hea, δ, (hδL.union isOpen_Ioo isOpen_Ioo hδR).mono ?_, hδα⟩
  intro r hr
  by_cases hrk : r < k
  · exact Or.inl ⟨hr.1, hrk⟩
  · exact Or.inr ⟨hak.trans_le (le_of_not_gt hrk), hr.2⟩
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local instance afqg : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqh : Qn ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqi :
    Qe (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqj :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem yYt (g : RiemannianMetric n M)
    {α β : ℝ → M} {s : ℝ} (h : β =ᶠ[𝓝 s] α) :
    apu g β s = apu g α s := by
  unfold apu jV
  rw [h.mfderiv_eq, h.self_of_nhds]
set_option maxHeartbeats 2000000 in
theorem yYq [ConnectedSpace M] [T3Space M]
    {J : Set ℝ} (F : bY n M J) (jo : kD.{u})
    (T : ℝ) (g : RiemannianMetric n M) (hg : mC g)
    {a c b L : ℝ} (hac : a < c) (hcb : c < b) (hL : 0 ≤ L)
    (α : ℝ → M) (hα : bf7 F T α (Ioo a b))
    (oM : ∀ s ∈ Ioc a c, apu g α s ≤ L)
    (htime : ∀ s ∈ Icc a c, T - s ^ 2 ∈ J) :
    ∃ (β : ℝ → M) (d : ℝ) (aGI : ℝ → Qa ℝ (Fin n)),
      Qo β (Icc a c) ∧ EqOn β α (Ioi a) ∧
      Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β (Icc a c) ∧ a < d ∧ d < c ∧
      MapsTo β (Icc a d) (chartAt (Qa ℝ (Fin n)) (β a)).source ∧
      Ql ℝ ∞ (fun s ↦ (extChartAt (𝓡 n) (β a) (β s), aGI s)) (Icc a d) ∧
      EqOn aGI (fun s ↦ aGl F T (β a)
        (s, extChartAt (𝓡 n) (β a) (β s))
        (deriv ((extChartAt (𝓡 n) (β a)) ∘ β) s)) (Ioo a d) ∧
      ∀ s ∈ Icc a d, Qp
        (fun r ↦ (extChartAt (𝓡 n) (β a) (β r), aGI r))
        (aSd F T (β a) (Icc a d) s
          (extChartAt (𝓡 n) (β a) (β s), aGI s)) (Icc a d) s := by
  classical
  letI : MetricSpace M := byY g
  letI : CompleteSpace M := mhF g hg
  have hsub : Ioc a c ⊆ Ioo a b := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hcb⟩
  have zO := yYu g hL isOpen_Ioo hsub α
    (hα.smooth.of_le (by simp)) oM
  obtain ⟨γ, hγ, hγα, _⟩ := yYv hac α zO
  let β : ℝ → M := fun s ↦ if s = a then γ a else α s
  have hβα : EqOn β α (Ioi a) := by
    intro s hs
    exact if_neg (ne_of_gt hs)
  have hβγ : EqOn β γ (Icc a c) := by
    intro s hs
    by_cases hsa : s = a
    · subst s
      simp only [β, if_pos rfl]
    · have has : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
      exact (hβα has).trans (hγα ⟨has, hs.2⟩).symm
  have hβc : Qo β (Icc a c) := hγ.congr hβγ
  have hβU : bf7 F T β (Ioo a b) :=
    hα.congr isOpen_Ioo (fun s hs ↦ hβα hs.1)
  obtain ⟨d, d', had, hdc, _, _, hsrc, _⟩ := j1O (n := n) hac β hβc
  let x := β a
  let e := extChartAt (𝓡 n) x
  let q := e ∘ β
  have cQ : Icc a d ⊆ Icc a c := Icc_subset_Icc le_rfl hdc.le
  have hopen : Ioo a d ⊆ Ioo a b := Ioo_subset_Ioo le_rfl (hdc.trans hcb).le
  have mjq : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β (Ioo a d) := hβU.smooth.mono hopen
  have aG9 : MapsTo β (Icc a d) e.source := by
    simpa only [e, x, extChartAt_source] using hsrc
  have htarget : MapsTo q (Icc a d) e.target := fun s hs ↦ e.map_source (aG9 hs)
  have hq : Qo q (Icc a d) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp (hβc.mono cQ) aG9
  have hqd (s : ℝ) (hs : s ∈ Ioo a d) : Qu q (deriv q s) s := by
    have hm := ((mjq s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp)
    exact ((mdifferentiableAt_extChartAt (hsrc (Ioo_subset_Icc_self hs))).comp s hm).differentiableAt.hasDerivAt
  have yYw (s : ℝ) (hs : s ∈ Ioo a d) : apu g β s ≤ L := by
    have iJ : β =ᶠ[𝓝 s] α :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs.1) hβα
    rw [yYt g iJ]
    exact oM s ⟨hs.1, hs.2.le.trans hdc.le⟩
  have yYx : AEStronglyMeasurable (apu g β) (volume.restrict (Icc a d)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (drd g isOpen_Ioo (mjq.of_le (by simp))).aestronglyMeasurable
      measurableSet_Ioo
  have bj8 : ∀ᵐ s ∂volume.restrict (Icc a d), ‖apu g β s‖ ≤ L := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg (bX3 g β s)] using yYw s hs
  have hE : Ja (apu g β) volume a d := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le had.le).mpr
    exact (show Integrable (fun _ : ℝ ↦ L) (volume.restrict (Icc a d)) from
      integrable_const L).mono' yYx bj8
  obtain ⟨k, hk, atg⟩ := iD4 g x
    (isCompact_Icc.image_of_continuousOn (hβc.mono cQ))
    (by rintro y ⟨s, hs, rfl⟩; exact hsrc hs)
  obtain ⟨hd, _⟩ := atg had.le β (mjq.of_le (by simp))
    (fun s hs ↦ mem_image_of_mem β hs) hE le_rfl
  have boN (s : ℝ) (hs : s ∈ Ioo a d) :
      Qu (fun r ↦ aGl F T x (r, q r) (deriv q r))
        (aQC
          (auF (Icc a d) e.target (ac9 F T x) (s, q s))
          (auF (Icc a d) e.target (ay9 F T x) (s, q s))
          (deriv q s)) s := by
    rw [c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
        _ (Icc_mem_nhds hs.1 hs.2) (htarget (Ioo_subset_Icc_self hs)),
      c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
        _ (Icc_mem_nhds hs.1 hs.2) (htarget (Ioo_subset_Icc_self hs))]
    exact qcu F T hβU (hopen hs) x (hsrc (Ioo_subset_Icc_self hs))
  obtain ⟨aGI, hP, aQg, hPd⟩ := qbp F jo T x had
    q (deriv q) hq hqd hd htarget (fun s hs ↦ htime s (cQ hs)) boN
  have yYy : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β (Icc a d) := by
    have h := (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp hP.fst.contMDiffOn htarget
    exact h.congr (fun s hs ↦ (e.left_inv (aG9 hs)).symm)
  have esk : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β (Icc a c) := by
    intro s hs
    by_cases hsa : s = a
    · subst s
      have hnhds : Icc a d ∈ 𝓝[Icc a c] a := by
        apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        refine ⟨Iio d, isOpen_Iio.mem_nhds had, ?_⟩
        intro r hr
        exact ⟨hr.2.1, hr.1.le⟩
      exact (yYy a ⟨le_rfl, had.le⟩).mono_of_mem_nhdsWithin hnhds
    · have hsU : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), hs.2.trans_lt hcb⟩
      exact ((hβU.smooth s hsU).contMDiffAt (isOpen_Ioo.mem_nhds hsU)).contMDiffWithinAt
  exact ⟨β, d, aGI, hβc, hβα, esk, had, hdc, hsrc, hP, aQg, hPd⟩
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem qcm {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J) (hτ₂ : τ₂ ≤ iE)
    (p : adA F T τ₁ τ₂) (R : bGh p) :
    bf7 F T R.path.curve (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
  let I := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)
  let C := abF τ₁ τ₂
  have hIC : I ⊆ C := Ioo_subset_Icc_self
  let E := eXi isOpen_Ioo hIC R.path.curve R.aNZ
  apply qcn F jo T isOpen_Ioo R.path.curve
    (R.path.smooth.mono (hIC.trans R.path.adn))
    (fun s hs ↦ eyZ ko p.nonnegative p.ordered hτ₂ hs) E
  intro s hs W
  have h := R.equation s (hIC hs) W
  unfold aTN at h
  change aUN F T R.path.curve I E s W = 0
  unfold aUN ajM E eXi
  rw [eXh isOpen_Ioo hIC R.path.curve hs]
  exact h
theorem qco {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J) (hτ₂ : τ₂ ≤ iE)
    (p : adA F T τ₁ τ₂) (R : bGh p) :
    bf7 F T (aB2 p.curve)
      (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
  apply (qcm jo ko hτ₂ p R).congr isOpen_Ioo
  intro s hs
  exact (R.path.agrees s (Ioo_subset_Icc_self hs)).symm
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
def cvF {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (S : Set ℝ) (s : ℝ)
    (Y P DP W : Qd (𝓡 n) (α s)) : ℝ :=
  let A := acy (n := n) α S s
  let D := F.connection (T - s ^ 2)
  (F.metric (T - s ^ 2)).inner (α s) DP W +
    D.jW (α s) Y A W A -
    2 * s * cuc D (α s) A Y W -
    2 * s ^ 2 * D.k8 D.aF (α s) Y W +
    4 * s * aOD D (α s) Y A W +
    4 * s * D.e4 (α s) P W
structure bQn {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (S : Set ℝ) (a b : ℝ)
    (z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)) : Prop where
  ordered : a < b
  adn : Icc a b ⊆ S
  bWC : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
    (fun s ↦ Bundle.TotalSpace.mk' (E := Qd (𝓡 n))
      (Qa ℝ (Fin n)) (α s) (z s).1) (Icc a b)
  caB : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
    (fun s ↦ Bundle.TotalSpace.mk' (E := Qd (𝓡 n))
      (Qa ℝ (Fin n)) (α s) (z s).2) (Icc a b)
  equations : ∃ EY : agB (Icc a b) α (fun s ↦ (z s).1),
    ∃ EP : agB (Icc a b) α (fun s ↦ (z s).2),
      (∀ s ∈ Icc a b, ajM F (fun r ↦ T - r ^ 2)
        α (fun r ↦ (z r).1) (Icc a b) EY s = (z s).2) ∧
      ∀ s ∈ Icc a b, ∀ W : Qd (𝓡 n) (α s),
        cvF F T α S s (z s).1 (z s).2
          (ajM F (fun r ↦ T - r ^ 2)
            α (fun r ↦ (z r).2) (Icc a b) EP s) W = 0
variable {J : Set ℝ} {F : bY n M J} {T : ℝ} {α : ℝ → M} {S : Set ℝ}
  {a b : ℝ} {z w : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
theorem bQn.congr (h : bQn F T α S a b z)
    (hzw : EqOn z w (Icc a b)) : bQn F T α S a b w := by
  obtain ⟨EY, EP, hY, hP⟩ := h.equations
  have aak : EqOn α α (Icc a b) := fun _ _ ↦ rfl
  have fO : ∀ s ∈ Icc a b, (z s).1 = (w s).1 := fun s hs ↦ congrArg Prod.fst (hzw hs)
  have kJ : ∀ s ∈ Icc a b, (z s).2 = (w s).2 := fun s hs ↦ congrArg Prod.snd (hzw hs)
  let EY' := dGh aak fO EY
  let EP' := dGh aak kJ EP
  refine ⟨h.ordered, h.adn, ?_, ?_, EY', EP', ?_, ?_⟩
  · apply h.bWC.congr
    intro s hs
    rw [← hzw hs]
  · apply h.caB.congr
    intro s hs
    rw [← hzw hs]
  · intro s hs
    exact (gMl F (fun r ↦ T - r ^ 2)
      aak fO EY hs).symm.trans ((hY s hs).trans (kJ s hs))
  · intro s hs W
    rw [← gMl F (fun r ↦ T - r ^ 2)
      aak kJ EP hs, ← fO s hs, ← kJ s hs]
    exact hP s hs W
theorem bQn.lvM (h : bQn F T α S a b z)
    (hα : ∀ s ∈ Icc a b, Qk (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (EY : agB (Icc a b) α (fun s ↦ (z s).1))
    (EP : agB (Icc a b) α (fun s ↦ (z s).2)) :
    (∀ s ∈ Icc a b, ajM F (fun r ↦ T - r ^ 2)
      α (fun r ↦ (z r).1) (Icc a b) EY s = (z s).2) ∧
    ∀ s ∈ Icc a b, ∀ W : Qd (𝓡 n) (α s),
      cvF F T α S s (z s).1 (z s).2
        (ajM F (fun r ↦ T - r ^ 2)
          α (fun r ↦ (z r).2) (Icc a b) EP s) W = 0 := by
  obtain ⟨EY₀, EP₀, hY, hP⟩ := h.equations
  constructor
  · intro s hs
    rw [← dp5 F (fun r ↦ T - r ^ 2)
      EY₀ EY hs (uniqueDiffOn_Icc h.ordered s hs) (hα s hs)]
    exact hY s hs
  · intro s hs W
    rw [← dp5 F (fun r ↦ T - r ^ 2)
      EP₀ EP hs (uniqueDiffOn_Icc h.ordered s hs) (hα s hs)]
    exact hP s hs W
theorem bQn.restrict (h : bQn F T α S a b z)
    (hα : ∀ s ∈ Icc a b, Qk (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    bQn F T α S c d z := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  obtain ⟨EY, EP, hY, hP⟩ := h.equations
  let EY' := deE hsub EY
  let EP' := deE hsub EP
  refine ⟨hcd, hsub.trans h.adn,
    h.bWC.mono hsub, h.caB.mono hsub, EY', EP', ?_, ?_⟩
  · intro s hs
    exact (f1s F (fun r ↦ T - r ^ 2) hsub EY
      (uniqueDiffOn_Icc h.ordered s (hsub hs)) (uniqueDiffOn_Icc hcd s hs)
      (hα s (hsub hs))).symm.trans (hY s (hsub hs))
  · intro s hs W
    rw [← f1s F (fun r ↦ T - r ^ 2) hsub EP
      (uniqueDiffOn_Icc h.ordered s (hsub hs)) (uniqueDiffOn_Icc hcd s hs)
      (hα s (hsub hs))]
    exact hP s (hsub hs) W
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem qcG {a b : ℝ} (hab : a < b)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Ql ℝ ∞ c (Icc a b))
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qd (𝓡 n) (α s))
    (hY : ∀ s ∈ Icc a b, oX x (c s) (α s) = Y s) :
    Nonempty (agB (Icc a b) α Y) := by
  obtain ⟨g, hg, hgc⟩ := fic hab c hc
  exact ⟨eec isOpen_univ (subset_univ _) x α g hg.contDiffOn hsrc Y
    (fun s hs ↦ by rw [hgc hs]; exact hY s hs)⟩
theorem iEp {C : Set ℝ}
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hα : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α C)
    (hc : Ql ℝ ∞ c C)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source) :
    Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (oX x (c s) (α s))) C := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x
  apply (e.contMDiffOn_symm.comp (hα.prodMk hc.contMDiffOn)
    (fun s hs ↦ e.mem_target.mpr (hsrc hs))).congr
  intro s hs
  rw [show oX x (c s) (α s) = e.symm (α s) (c s) from
    Bundle.Trivialization.symmL_apply e (hsrc hs) (c s)]
  exact e.mk_symm (hsrc hs) (c s)
set_option maxHeartbeats 1000000 in
theorem j2k {J S : Set ℝ}
    (F : bY n M J) (T : ℝ) {a b : ℝ} (hab : a < b)
    (hCS : Icc a b ⊆ S) (htime : ∀ s ∈ S, T - s ^ 2 ∈ J)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Ql ℝ ∞ c (Icc a b))
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ r, Qd (𝓡 n) (α r))
    (hY : ∀ r ∈ Icc a b, oX x (c r) (α r) = Y r)
    (E : agB (Icc a b) α Y)
    {s : ℝ} (hs : s ∈ Icc a b) (dc : Qa ℝ (Fin n))
    (hdc : Qp c dc (Icc a b) s)
    (hα : Qk (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) E s =
      oX x (dc + aVN F T x S (s, extChartAt (𝓡 n) x (α s))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (c s)) (α s) := by
  obtain ⟨g, hg, hgc⟩ := fic hab c hc
  have hgd : deriv g s = dc := by
    have hd : Qp g (deriv g s) (Icc a b) s :=
      ((hg.differentiable (by simp)) s).hasDerivAt.hasDerivWithinAt
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hab s hs)
      (hd.congr_of_mem (fun r hr ↦ (hgc hr).symm) hs) hdc
  have aaL : ∀ r ∈ Icc a b, oX x (g r) (α r) = Y r := by
    intro r hr
    rw [hgc hr]
    exact hY r hr
  rw [iEg F (fun r ↦ T - r ^ 2)
    isOpen_univ (subset_univ _) x α g hg.contDiffOn hsrc Y aaL E hs
      (uniqueDiffOn_Icc hab s hs) hα,
    hgd, hgc hs, doz F T htime (hsrc hs) (hCS hs)]
  exact ((trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n)) x).symmL ℝ (α s)).map_add _ _ |>.symm
local instance afqE : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqF : Qn ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance closedJacobiBilinGroup :
    Qe (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqG :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 1000000 in
theorem yY8 {J S : Set ℝ}
    (F : bY n M J) (T : ℝ) {a b : ℝ} (hab : a < b)
    (hCS : Icc a b ⊆ S) (htime : ∀ s ∈ S, T - s ^ 2 ∈ J)
    (x : M) (α : ℝ → M)
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (B : ℝ → (Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] Qa ℝ (Fin n))
    (C : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (V H : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n))
    (hz : Ql ℝ ∞ z (Icc a b))
    (EY : agB (Icc a b) α
      (fun r ↦ oX x (z r).1 (α r)))
    (EP : agB (Icc a b) α
      (fun r ↦ oX x (z r).2 (α r)))
    {s : ℝ} (hs : s ∈ Icc a b)
    (hΓ : ∀ v, C s v = aVN F T x S
      (s, extChartAt (𝓡 n) x (α s)) (deriv ((extChartAt (𝓡 n) x) ∘ α) s) v)
    (hd : Qp z (dSe (B s) (C s) (V s) (H s) (z s))
      (Icc a b) s)
    (hα : Qk (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F (fun r ↦ T - r ^ 2) α
        (fun r ↦ oX x (z r).1 (α r)) (Icc a b) EY s =
      oX x (z s).2 (α s) ∧
    ajM F (fun r ↦ T - r ^ 2) α
        (fun r ↦ oX x (z r).2 (α r)) (Icc a b) EP s =
      oX x (B s (V s (z s).1 - H s (z s).2)) (α s) := by
  have hdy : Qp (fun r ↦ (z r).1) ((z s).2 - C s (z s).1)
      (Icc a b) s := hd.fst
  have hdp : Qp (fun r ↦ (z r).2)
      (B s (V s (z s).1 - H s (z s).2) - C s (z s).2) (Icc a b) s := hd.snd
  constructor
  · rw [j2k F T hab hCS htime x α
      (fun r ↦ (z r).1) hz.fst hsrc _ (fun _ _ ↦ rfl) EY hs _ hdy hα,
      ← hΓ (z s).1, sub_add_cancel]
  · rw [j2k F T hab hCS htime x α
      (fun r ↦ (z r).2) hz.snd hsrc _ (fun _ _ ↦ rfl) EP hs _ hdp hα,
      ← hΓ (z s).2, sub_add_cancel]
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
theorem yWz {J C U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ)
    (bSD : IsClosed C) (hC : UniqueDiffOn ℝ C) (hU : IsOpen U) (hCU : C ⊆ U)
    (γ α : ℝ → M) (hα : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hαγ : EqOn α γ C) (htime : ∀ r ∈ C, T - r ^ 2 ∈ J)
    (hcover : ∀ s ∈ C, ∃ (a b : ℝ) (x : M) (aGI : ℝ → Qa ℝ (Fin n)),
      a < b ∧ s ∈ Icc a b ∧ Icc a b ⊆ C ∧ Icc a b ∈ 𝓝[C] s ∧
      MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source ∧
      ∀ r ∈ Icc a b, Qp
        (fun t ↦ (extChartAt (𝓡 n) x (γ t), aGI t))
        (aSd F T x (Icc a b) r (extChartAt (𝓡 n) x (γ r), aGI r))
        (Icc a b) r) :
    ∃ E : agB C α (acy (n := n) α C),
      ∀ s ∈ C, aTN F T α C E s := by
  apply yWk F T bSD hC hU hCU α hα
  intro s hs
  obtain ⟨a, b, x, aGI, hab, hsab, bnf, iJ, jjy, zW⟩ := hcover s hs
  let V := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hV : IsOpen V := hα.continuousOn.isOpen_inter_preimage hU
    (chartAt (Qa ℝ (Fin n)) x).open_source
  have hVU : V ⊆ U := inter_subset_left
  have j1Q : Icc a b ⊆ V := by
    intro r hr
    refine ⟨hCU (bnf hr), ?_⟩
    change α r ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source
    rw [hαγ (bnf hr)]
    exact jjy hr
  have hαV := hα.mono hVU
  have iEc : MapsTo α V (chartAt (Qa ℝ (Fin n)) x).source :=
    fun r hr ↦ hr.2
  let e := extChartAt (𝓡 n) x
  have htarget : MapsTo (e ∘ γ) (Icc a b) e.target := by
    intro r hr
    apply e.map_source
    simpa only [e, extChartAt_source] using jjy hr
  have boN := yWn F T x hV j1Q (uniqueDiffOn_Icc hab)
    (e ∘ γ) (e ∘ α) aGI (dGe x α hαV iEc)
    (fun r hr ↦ congrArg e (hαγ (bnf hr))) htarget zW
  let E := cKy hV x α hαV iEc
  have heq (r : ℝ) (hr : r ∈ Icc a b) : aTN F T α V E r := by
    intro W
    have h := yWm F jo T hV j1Q
      (uniqueDiffOn_Icc hab) x α hαV iEc (fun t ht ↦ htime t (bnf ht)) hr
        (boN r hr) W
    unfold aUN ajM iD3 at h
    rw [iD2 hV j1Q (uniqueDiffOn_Icc hab) α hαV hr] at h
    exact h
  obtain ⟨N, hN, hsN, hNC⟩ := mem_nhdsWithin.mp iJ
  let W := V ∩ N
  have hW : IsOpen W := hV.inter hN
  have hWV : W ⊆ V := inter_subset_left
  refine ⟨W, hW, ⟨j1Q hsab, hsN⟩, hWV.trans hVU,
    j1L hV hWV hW.uniqueDiffOn α hαV E, ?_⟩
  intro r hr hrC
  exact qbu F T hV hWV hW.uniqueDiffOn α hαV E hr
    (heq r (hNC ⟨hr.2, hrC⟩))
theorem yV9 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u}) (p : adA F T τ₁ τ₂)
    (hsmooth : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (aB2 p.curve)
      (abF τ₁ τ₂))
    (hcover : ∀ s ∈ abF τ₁ τ₂,
      ∃ (a b : ℝ) (x : M) (aGI : ℝ → Qa ℝ (Fin n)),
        a < b ∧ s ∈ Icc a b ∧ Icc a b ⊆ abF τ₁ τ₂ ∧
        Icc a b ∈ 𝓝[abF τ₁ τ₂] s ∧
        MapsTo (aB2 p.curve) (Icc a b)
          (chartAt (Qa ℝ (Fin n)) x).source ∧
        ∀ r ∈ Icc a b, Qp
          (fun t ↦ (extChartAt (𝓡 n) x (p.curve (t ^ 2)), aGI t))
          (aSd F T x (Icc a b) r
            (extChartAt (𝓡 n) x (p.curve (r ^ 2)), aGI r)) (Icc a b) r) :
    Nonempty (bGh p) := by
  have hab : Real.sqrt τ₁ < Real.sqrt τ₂ :=
    Real.sqrt_lt_sqrt p.nonnegative p.ordered
  obtain ⟨α, U, hU, hCU, hα, hαγ⟩ := j1P hab
    (aB2 p.curve) hsmooth
  have htime (r : ℝ) (hr : r ∈ abF τ₁ τ₂) : T - r ^ 2 ∈ J := by
    apply p.agF
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg τ₁).trans hr.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hr.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hr.2]
  obtain ⟨E, hE⟩ := yWz F jo T isClosed_Icc
    (uniqueDiffOn_Icc hab) hU hCU (aB2 p.curve) α hα hαγ htime hcover
  exact ⟨⟨⟨α, U, hU, hCU, hα, hαγ⟩, E, hE⟩⟩
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local instance afqb : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqc : Qn ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqd :
    Qe (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqe :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem yXs (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {v w : Qd (𝓡 n) y}
    (h : ∀ q : Qa ℝ (Fin n),
      g.inner y v (oX x q y) = g.inner y w (oX x q y)) : v = w := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x
  have heq := h (e.continuousLinearMapAt ℝ y (v - w))
  have hframe : oX x (e.continuousLinearMapAt ℝ y (v - w)) y = v - w :=
    e.symmL_continuousLinearMapAt hy _
  rw [hframe] at heq
  have hz : g.inner y (v - w) (v - w) = 0 := by
    calc
      _ = g.inner y v (v - w) - g.inner y w (v - w) :=
        congrArg (fun L : Qd (𝓡 n) y →L[ℝ] ℝ ↦ L (v - w))
          ((g.inner y).map_sub v w)
      _ = 0 := sub_eq_zero.mpr heq
  by_contra hne
  exact (ne_of_gt (g.pos y (v - w) (sub_ne_zero.mpr hne))) hz
theorem yXt {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (X : ∀ p : M, Qd (𝓡 n) p)
    (hX : Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (X p)) y) :
    Qr (𝓡 n) (𝓡 n) ∞
      (fun p ↦ (trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x).continuousLinearMapAt
        ℝ p (X p)) y := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x
  have h := (e.contMDiffAt_iff (x₀ := y)
    (f := fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (X p))
    (e.mem_source.mpr hy)).mp hX
  apply h.2.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hy] with p hp
  exact e.continuousLinearMapAt_apply_of_mem ℝ hp _
theorem yXu (g : RiemannianMetric n M)
    {y : M} (X W : ∀ p : M, Qd (𝓡 n) p)
    (hX : Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (X p)) y)
    (hW : Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (W p)) y) :
    Qr (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun p ↦ g.inner p (X p) (W p)) y := by
  have h : Qr (𝓡 n) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun p ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p
        (g.inner p (X p) (W p))) y := by
    apply ContMDiffAt.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    · exact g.contMDiff.contMDiffAt
    · exact hX
    · exact hW
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffAt_totalSpace.mp h).2
set_option maxHeartbeats 1600000 in
theorem j14 {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C)
    (X : ∀ p : M, Qd (𝓡 n) p)
    (hX : Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (X p)) y)
    (c : Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (hc : Qc ℝ c (extChartAt (𝓡 n) x y))
    (hrep : ∀ᶠ p in 𝓝 y, X p = oX x (c (extChartAt (𝓡 n) x p)) p)
    (v : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).connection X y (oX x v y) =
      oX x (fderiv ℝ c (extChartAt (𝓡 n) x y) v +
        aVN F T x C (s, extChartAt (𝓡 n) x y)
          v (c (extChartAt (𝓡 n) x y))) y := by
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have ht : e y ∈ e.target := e.map_source hy'
  have hinv := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x _ ht).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht)
  have j16 := hrep.self_of_nhds
  have hframe (w : Qa ℝ (Fin n)) :=
    (aXO x w y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)
  have hG := bdT (isOpen_extChartAt_target (I := 𝓡 n) x) _
    (btE F T x htime) hs ht
  apply yXs g hy
  intro w
  let f : M → ℝ := fun p ↦ g.inner p (X p) (oX x w p)
  have hf := yXu g X (oX x w) hX (hframe w)
  have heq : (fun q ↦ ac9 F T x (s, q) (c q) w) =ᶠ[𝓝 (e y)] f ∘ e.symm := by
    have cP0 : ∀ᶠ q in 𝓝 (e y),
        X (e.symm q) = oX x (c (e (e.symm q))) (e.symm q) := by
      have hcont : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
        have hh : Tendsto e.symm (𝓝 (e y)) (𝓝 (e.symm (e y))) := hinv.continuousAt.tendsto
        rwa [e.left_inv hy'] at hh
      exact hcont hrep
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht, cP0] with q hq hqX
    have hq' : e.symm q ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
      simpa only [e, extChartAt_source] using e.map_target hq
    dsimp only [Function.comp_def, f]
    rw [hqX, e.right_inv hq]
    exact cCW g hq' (c q) w
  have heval := (hG.clm_apply hc.hasFDerivAt).clm_apply (hasFDerivAt_const w (e y))
  have aJ9 := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A v)
    (heq.fderiv_eq (𝕜 := ℝ))
  rw [heval.fderiv, dGg hy f (hf.mdifferentiableAt (by simp))] at aJ9
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero, zero_add] at aJ9
  have hsp := f1n F T htime hy hs v (c (e y)) w
  have hpair := a5H F T hy s (fderiv ℝ c (e y) v) w
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hx := D.a7t.mvfderiv_inner_eq (oX x v)
    (hX.mdifferentiableAt (by simp)) ((hframe w).mdifferentiableAt (by simp))
  have hconst := D.a7t.mvfderiv_inner_eq (oX x v)
    ((hframe (c (e y))).mdifferentiableAt (by simp)) ((hframe w).mdifferentiableAt (by simp))
  change mvfderiv (𝓡 n) f y (oX x v y) =
    g.inner y (D.connection X y (oX x v y)) (oX x w y) +
      g.inner y (X y) (D.connection (oX x w) y (oX x v y)) at hx
  change mvfderiv (𝓡 n)
      (fun p ↦ g.inner p (oX x (c (e y)) p) (oX x w p)) y (oX x v y) =
    g.inner y (D.connection (oX x (c (e y))) y (oX x v y)) (oX x w y) +
      g.inner y (oX x (c (e y)) y)
        (D.connection (oX x w) y (oX x v y)) at hconst
  rw [j16] at hx
  have aeS := doz F T htime hy hs v (c (e y))
  change D.connection (oX x (c (e y))) y (oX x v y) = _ at aeS
  rw [aeS] at hconst
  change g.inner y (D.connection X y (oX x v y)) (oX x w y) = _
  rw [show oX x (fderiv ℝ c (e y) v +
        aVN F T x C (s, e y) v (c (e y))) y =
      oX x (fderiv ℝ c (e y) v) y +
        oX x (aVN F T x C (s, e y) v (c (e y))) y from
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x).symmL ℝ y |>.map_add _ _]
  simp only [map_add, ContinuousLinearMap.add_apply]
  dsimp only [g, e] at hx hconst aJ9 hpair hsp ⊢
  linarith
def eXl (x : M) (X : ∀ p : M, Qd (𝓡 n) p)
    (q : Qa ℝ (Fin n)) : Qa ℝ (Fin n) :=
  (trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x).continuousLinearMapAt
    ℝ ((extChartAt (𝓡 n) x).symm q)
      (X ((extChartAt (𝓡 n) x).symm q))
theorem qb6 {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (X : ∀ p : M, Qd (𝓡 n) p) :
    oX x (eXl x X (extChartAt (𝓡 n) x y)) y = X y := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  unfold eXl oX
  rw [(extChartAt (𝓡 n) x).left_inv hy']
  exact (trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x).symmL_continuousLinearMapAt hy _
theorem miM {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (X : ∀ p : M, Qd (𝓡 n) p)
    (hX : Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (X p)) y) :
    Qi ℝ ∞ (eXl x X) (extChartAt (𝓡 n) x y) := by
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have ht := e.map_source hy'
  have hinv := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x _ ht).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht)
  have hc := yXt hy X hX
  have hc' : Qr (𝓡 n) (𝓡 n) ∞
      (fun p ↦ (trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x).continuousLinearMapAt
        ℝ p (X p)) (e.symm (e y)) := by
    rwa [e.left_inv hy']
  exact (hc'.comp (e y) hinv).contDiffAt
theorem miN {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v : Qa ℝ (Fin n)) :
    eXl x (FiberBundle.extend (Qa ℝ (Fin n)) (oX x v y))
      (extChartAt (𝓡 n) x y) = v := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  unfold eXl
  rw [(extChartAt (𝓡 n) x).left_inv hy', FiberBundle.extend_apply_self]
  exact (trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x).continuousLinearMapAt_symmL hy v
set_option maxHeartbeats 1600000 in
theorem miO {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (f : M → ℝ)
    (hf : Qt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f)
    (v w : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).k8 f y (oX x v y) (oX x w y) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm))
          (extChartAt (𝓡 n) x y) v w -
        fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm) (extChartAt (𝓡 n) x y)
          (aVN F T x C (s, extChartAt (𝓡 n) x y) v w) := by
  let e := extChartAt (𝓡 n) x
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) (oX x w y)
  let c := eXl x Y
  let f₀ := f ∘ e.symm
  let H : M → ℝ := fun p ↦ mvfderiv (𝓡 n) f p (Y p)
  let H₀ : Qa ℝ (Fin n) → ℝ := fun q ↦ fderiv ℝ f₀ q (c q)
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have ht := e.map_source hy'
  have hinv := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x _ ht).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht)
  have hY : Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (Y p)) y :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (oX x w y)
  have hc : Qi ℝ ∞ c (e y) := miM hy Y hY
  have hc₀ : c (e y) = w := miN hy w
  have hrep : ∀ᶠ p in 𝓝 y, Y p = oX x (c (e p)) p := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy] with p hp
    exact (qb6 hp Y).symm
  have hf₀ : Qi ℝ ∞ f₀ (e y) :=
    (hf.contMDiffAt.comp (e y) hinv).contDiffAt
  have yXv : Qc ℝ (fderiv ℝ f₀) (e y) :=
    (hf₀.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hH₀ := yXv.hasFDerivAt.clm_apply (hc.differentiableAt (by simp)).hasFDerivAt
  have biO : H =ᶠ[𝓝 y] H₀ ∘ e := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy, hrep]
      with p hp hpY
    dsimp only [H, H₀, Function.comp_def]
    rw [hpY]
    exact (dGg hp f (hf.mdifferentiableAt (by simp)) (c (e p))).symm
  have hH : Qk (𝓡 n) (𝓘(ℝ, ℝ)) H y :=
    ((hH₀.differentiableAt.mdifferentiableAt).comp y
      ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hy).mdifferentiableAt (by simp))).congr_of_eventuallyEq biO
  have heq : H ∘ e.symm =ᶠ[𝓝 (e y)] H₀ := by
    have hcont : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have hh : Tendsto e.symm (𝓝 (e y)) (𝓝 (e.symm (e y))) := hinv.continuousAt.tendsto
      rwa [e.left_inv hy'] at hh
    filter_upwards [hcont biO, (isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht]
      with q hq hqt
    change H (e.symm q) = H₀ (e (e.symm q)) at hq
    simpa only [Function.comp_def, e.right_inv hqt] using hq
  have dzu := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A v)
    (heq.fderiv_eq (𝕜 := ℝ))
  rw [dGg hy H hH, hH₀.fderiv] at dzu
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    hc₀] at dzu
  have hconn := j14 F T htime hy hs Y hY c
    (hc.differentiableAt (by simp)) hrep v
  rw [hc₀] at hconn
  unfold aO.k8 aO.axg
  rw [FiberBundle.extend_apply_self]
  change mvfderiv (𝓡 n) H y (oX x v y) -
    mvfderiv (𝓡 n) f y ((F.connection (T - s ^ 2)).connection Y y (oX x v y)) = _
  rw [dzu, hconn, ← dGg hy f (hf.mdifferentiableAt (by simp))]
  simp only [map_add]
  ring
theorem yXw (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (v w z : Qd (𝓡 n) x) : D.e4 x (v + w) z = D.e4 x v z + D.e4 x w z := by
  obtain ⟨A, hA⟩ := ((jo.acO n M g D).2.1).1 x
  have heval (a b : Qd (𝓡 n) x) : D.e4 x a b = A ![a, b] := by
    simpa only [aO.v9, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hA ![a, b]
  rw [heval, heval, heval]
  simpa only [Matrix.vecCons] using A.cons_add ![z] v w
def cvG (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (q : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := by
  let y := (extChartAt (𝓡 n) x).symm q
  let R : Qa ℝ (Fin n) → Qa ℝ (Fin n) → ℝ :=
    fun v w ↦ D.e4 y (oX x v y) (oX x w y)
  have hsym (v w : Qa ℝ (Fin n)) : R v w = R w v :=
    ((jo.acO n M g D).2.2.2.1 y
      (oX x v y) (oX x w y) 0 0).2.2.2
  have hadd (v w z : Qa ℝ (Fin n)) : R (v + w) z = R v z + R w z := by
    dsimp only [R, oX]
    rw [map_add]
    exact yXw jo D y _ _ _
  have hsmul (a : ℝ) (v w : Qa ℝ (Fin n)) : R (a • v) w = a • R v w := by
    dsimp only [R, oX]
    rw [map_smul, j11 jo, smul_eq_mul]
  let B : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ R hadd hsmul
      (fun v w z ↦ by rw [hsym v (w + z), hadd, hsym w v, hsym z v])
      (fun a v w ↦ by rw [hsym v (a • w), hsmul, hsym w v])
  exact LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Qa ℝ (Fin n) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Qa ℝ (Fin n) →L[ℝ] ℝ)).toLinearMap.comp B)
theorem miC (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (q v w : Qa ℝ (Fin n)) :
    cvG jo D x q v w =
      D.e4 ((extChartAt (𝓡 n) x).symm q)
        (oX x v ((extChartAt (𝓡 n) x).symm q))
        (oX x w ((extChartAt (𝓡 n) x).symm q)) := rfl
theorem fQs (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w : Qa ℝ (Fin n)) :
    cvG jo D x (extChartAt (𝓡 n) x y) v w =
      D.e4 y (oX x v y) (oX x w y) := by
  rw [miC, (extChartAt (𝓡 n) x).left_inv
    (show y ∈ (extChartAt (𝓡 n) x).source by simpa only [extChartAt_source] using hy)]
theorem miD (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (x : M) :
    Ql ℝ ∞ (cvG jo D x) (extChartAt (𝓡 n) x).target := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have h := ((jo.acO n M g D).2.1).2
    (chartAt (Qa ℝ (Fin n)) x).source
    (chartAt (Qa ℝ (Fin n)) x).open_source
    ![oX x v, oX x w] (by
      intro i
      fin_cases i
      · exact aXO x v
      · exact aXO x w)
  have hi := contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x
  have hc := h.comp hi (fun q hq ↦ by
    simpa only [extChartAt_source, mem_preimage] using (extChartAt (𝓡 n) x).map_target hq)
  simpa only [Function.comp_def, miC, aO.v9,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hc.contDiffOn
theorem yXx {g : RiemannianMetric n M}
    (D : aO g) (y : M) (v w z : Qd (𝓡 n) y) :
    aOD D y v w z =
      mvfderiv (𝓡 n) (fun p ↦ D.e4 p
        (FiberBundle.extend (Qa ℝ (Fin n)) w p)
        (FiberBundle.extend (Qa ℝ (Fin n)) z p)) y v -
      D.e4 y (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) w) y v) z -
      D.e4 y w (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) z) y v) := by
  simp [aOD, aO.j7,
    aO.v9, Fin.sum_univ_two, Function.update_apply,
    sub_add_eq_sub_sub]
set_option maxHeartbeats 1800000 in
theorem iEw {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w z : Qa ℝ (Fin n)) :
    aOD (F.connection (T - s ^ 2)) y
        (oX x v y) (oX x w y) (oX x z y) =
      fderiv ℝ (cvG jo (F.connection (T - s ^ 2)) x)
        (extChartAt (𝓡 n) x y) v w z -
      cvG jo (F.connection (T - s ^ 2)) x (extChartAt (𝓡 n) x y)
        (aVN F T x C (s, extChartAt (𝓡 n) x y) v w) z -
      cvG jo (F.connection (T - s ^ 2)) x (extChartAt (𝓡 n) x y)
        w (aVN F T x C (s, extChartAt (𝓡 n) x y) v z) := by
  let e := extChartAt (𝓡 n) x
  let D := F.connection (T - s ^ 2)
  let B := cvG jo D x
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) (oX x w y)
  let Z := FiberBundle.extend (Qa ℝ (Fin n)) (oX x z y)
  let c := eXl x Y
  let d := eXl x Z
  let H : M → ℝ := fun p ↦ D.e4 p (Y p) (Z p)
  let H₀ := fun q ↦ B q (c q) (d q)
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have ht := e.map_source hy'
  have hinv := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x _ ht).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht)
  have hY : Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (Y p)) y :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (oX x w y)
  have hZ : Qr (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p (Z p)) y :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (oX x z y)
  have hc : DifferentiableAt ℝ c (e y) := (miM hy Y hY).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ d (e y) := (miM hy Z hZ).differentiableAt (by simp)
  have hc₀ : c (e y) = w := miN hy w
  have hd₀ : d (e y) = z := miN hy z
  have hrep (X : ∀ p : M, Qd (𝓡 n) p) :
      ∀ᶠ p in 𝓝 y, X p = oX x (eXl x X (e p)) p := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy] with p hp
    exact (qb6 hp X).symm
  have hB : Qc ℝ B (e y) :=
    (((miD jo D x) _ ht).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht)).differentiableAt (by simp)
  have hH₀ := (hB.hasFDerivAt.clm_apply hc.hasFDerivAt).clm_apply hd.hasFDerivAt
  have biO : H =ᶠ[𝓝 y] H₀ ∘ e := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy,
      hrep Y, hrep Z] with p hp hpY hpZ
    dsimp only [H, H₀, Function.comp_def]
    rw [hpY, hpZ]
    exact (fQs jo D hp _ _).symm
  have hH : Qk (𝓡 n) (𝓘(ℝ, ℝ)) H y :=
    ((hH₀.differentiableAt.mdifferentiableAt).comp y
      ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hy).mdifferentiableAt (by simp))).congr_of_eventuallyEq biO
  have heq : H ∘ e.symm =ᶠ[𝓝 (e y)] H₀ := by
    have hcont : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have hh : Tendsto e.symm (𝓝 (e y)) (𝓝 (e.symm (e y))) := hinv.continuousAt.tendsto
      rwa [e.left_inv hy'] at hh
    filter_upwards [hcont biO, (isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht]
      with q hq hqt
    change H (e.symm q) = H₀ (e (e.symm q)) at hq
    simpa only [Function.comp_def, e.right_inv hqt] using hq
  have dzu := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A v)
    (heq.fderiv_eq (𝕜 := ℝ))
  rw [dGg hy H hH, hH₀.fderiv] at dzu
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    hc₀, hd₀] at dzu
  have qb7 := j14 F T htime hy hs Y hY c hc (hrep Y) v
  have qb8 := j14 F T htime hy hs Z hZ d hd (hrep Z) v
  rw [hc₀] at qb7
  rw [hd₀] at qb8
  rw [yXx]
  change mvfderiv (𝓡 n) H y (oX x v y) -
    D.e4 y (D.connection Y y (oX x v y)) (oX x z y) -
    D.e4 y (oX x w y) (D.connection Z y (oX x v y)) = _
  rw [dzu, qb7, qb8, ← fQs jo D hy,
    ← fQs jo D hy]
  dsimp only [B, D, e]
  simp only [map_add, add_apply]
  ring
end PoincareMT.acL
end
end
section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem mh9 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J) (hτ₂ : τ₂ ≤ iE)
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) :
    Qu (brw V)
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
  have z8 : Qo raw C :=
    (b0C hC isOpen_Ioo (aME V)
      (b6e jo V)).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, hzero⟩)
  have hB : Ql ℝ ∞ B C := gzZ V
  have hdB : ContinuousOn dB C := (hB.derivWithin hC (m := ∞) (by simp)).continuousOn
  have dCu : Ja raw volume a b := z8.intervalIntegrable_of_Icc hab.le
  have b1E : Ja dB volume a b := hdB.intervalIntegrable_of_Icc hab.le
  have hid (s : ℝ) (hs : s ∈ Ioo a b) : raw s = dB s - R s :=
    gz0 jo ko hτ₂ V D hs
  have mia : Ja R volume a b := by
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
  have h := mh5 jo V hzero
  change HasDerivAt (brw V) (∫ s in a..b, raw s) 0 at h
  rwa [hvalue] at h
theorem yVD {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J) (hτ₂ : τ₂ ≤ iE)
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p) :
    ∃ D : aHY V,
      Qu (brw V)
        (dex V + dVN V D) 0 := by
  obtain ⟨D⟩ := cgG V
  exact ⟨D, mh9 jo ko hτ₂ V D⟩
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
section Interior
variable {E H : Type*} [Qe E] [Qn ℝ E]
  [Qe H] [Qn ℝ H]
theorem mio {C : Set ℝ} {U : Set E}
    (f : ℝ × E → H) {z : ℝ × E} (hz : C ×ˢ U ∈ 𝓝 z) (v : E) :
    auF C U f z v = fderiv ℝ f z (0, v) := by
  unfold auF
  rw [fderivWithin_of_mem_nhds hz]
  rfl
theorem qbK {C : Set ℝ} {U : Set E}
    (f : ℝ × E → H) {z : ℝ × E} (hz : C ×ˢ U ∈ 𝓝 z) :
    aYK C U f z = fderiv ℝ f z (1, 0) := by
  unfold aYK
  rw [fderivWithin_of_mem_nhds hz]
end Interior
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local instance afpH :
    Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpI :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afpJ :
    Qe (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpK :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 1000000 in
theorem qbL {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (u v w : Qa ℝ (Fin n)) :
    auF C (extChartAt (𝓡 n) x).target (ac9 F T x)
        (s, extChartAt (𝓡 n) x y) u v w =
      ac9 F T x (s, extChartAt (𝓡 n) x y)
        (aVN F T x C (s, extChartAt (𝓡 n) x y) u v) w +
      ac9 F T x (s, extChartAt (𝓡 n) x y)
        v (aVN F T x C (s, extChartAt (𝓡 n) x y) u w) := by
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hframe (z : Qa ℝ (Fin n)) :=
    ((aXO x z y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
        (by simp)
  have h := D.a7t.mvfderiv_inner_eq (oX x u) (hframe v) (hframe w)
  change mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
      (oX x u y) =
    g.inner y (D.connection (oX x v) y (oX x u y)) (oX x w y) +
      g.inner y (oX x v y) (D.connection (oX x w) y (oX x u y)) at h
  dsimp only [D, g] at h
  rw [doz F T htime hy hs u v,
    doz F T htime hy hs u w] at h
  rw [f1n F T htime hy hs,
    a5H F T hy s, a5H F T hy s]
  exact h
theorem fQk {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (s : ℝ) (v w : Qa ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y) v w =
      ac9 F T x (s, extChartAt (𝓡 n) x y) w v := by
  rw [a5H F T hy s, a5H F T hy s]
  exact (F.metric (T - s ^ 2)).symm y _ _
theorem qbM {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    (R : bGh p) {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (W : Qd (𝓡 n) (V.ac1 s)) :
    aUN F T V.ac1 (abF τ₁ τ₂)
      D.aNZ s W = 0 := by
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have heq : EqOn V.ac1 R.path.curve (abF τ₁ τ₂) := by
    intro r hr
    exact ((V.azL r hr 0 hzero).trans (V.at_zero (r ^ 2))).trans
      (R.path.agrees r hr).symm
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hR := ((R.path.smooth s (R.path.adn hs)).contMDiffAt
    (R.path.acq.mem_nhds (R.path.adn hs))).mdifferentiableAt (by simp)
  rw [iEq F T heq D.aNZ R.aNZ hs
    (hC s hs) hR]
  exact R.equation s hs W
end PoincareMT.acL
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
variable [ConnectedSpace M]
set_option backward.isDefEq.respectTransparency false in
theorem y0r (hL : an6 F T iE)
    (G : alj F T iE p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Function.Surjective (aym G τ) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  intro q
  obtain ⟨Z, hZ, _⟩ := f1K hL G q τ hτ hmax
  refine ⟨(apY (F.metric T) p).symm Z, ?_⟩
  rw [drE, LinearIsometryEquiv.apply_symm_apply, hZ]
set_option backward.isDefEq.respectTransparency false in
theorem y0s
    (hL : an6 F T iE) (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hinj : Function.Injective (aym G τ))
    (hD : ∀ x, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (aym G τ) x)) :
    (aym G τ).source = univ := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := apY (F.metric T) p
  have kN : Function.Injective (fun Z ↦ G.gamma Z τ) := by
    intro Z W hZW
    apply β.symm.injective
    apply hinj
    simpa only [drE, β, LinearIsometryEquiv.apply_symm_apply] using hZW
  rw [dGi, eq_univ_iff_forall]
  intro x
  change G.toapa.dCG (β x) τ ∧
    Function.Bijective (G.toapa.aGm (β x) τ)
  obtain ⟨Z, hZ, hmin, _⟩ := f1K hL G (G.gamma (β x) τ) τ hτ hmax
  have hZx : Z = β x := kN hZ
  rw [hZx] at hmin
  refine ⟨⟨hτ, hmax, hmin, ?_⟩, ?_⟩
  · intro q hq0 hqτ aKC
    obtain ⟨W, hW, _⟩ := G.fQP τ hτ hmax q hq0 aKC
    have hWx : W = β x := kN ((hW ⟨hτ.le, le_rfl⟩).symm.trans hqτ)
    simpa only [hWx] using hW
  · have hcomp : Function.Bijective (fun v : Qa ℝ (Fin n) ↦
        G.toapa.aGm (β x) τ (β v)) := by
      constructor
      · intro a b hab
        apply (hD x).1
        rw [ey4 G hτ hmax,
          ey4 G hτ hmax]
        exact hab
      · intro w
        obtain ⟨a, ha⟩ := (hD x).2 w
        refine ⟨a, ?_⟩
        rw [ey4 G hτ hmax] at ha
        exact ha
    constructor
    · intro v w hvw
      obtain ⟨a, rfl⟩ := β.surjective v
      obtain ⟨b, rfl⟩ := β.surjective w
      exact congrArg β (hcomp.1 hvw)
    · intro w
      obtain ⟨v, hv⟩ := hcomp.2 w
      exact ⟨β v, hv⟩
variable [T3Space M] [Qm M] [Qz M]
theorem j2w
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE)
    (heq : bjB F T p τ = bFY n) :
    (aym G τ).source = univ ∧
      (aym G τ).target = univ := by
  have hae := qc4 hL akk G hmax
    hT ko acn hτ aaJ heq
  have afr := qc5 G hτ aaJ hae
  have hD (x : Qa ℝ (Fin n)) :
      Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (aym G τ) x) :=
    y0t (F.metric (T - τ))
      (y0u G hτ afr x)
  have hdense : Dense (aym G τ).source :=
    Measure.dense_of_ae (μ := volume) (qc6 G hae)
  have hinj := y0v
    (mjE G hτ aaJ).continuous
    (y0w (mjE G hτ aaJ) hD)
    (aym G τ).open_source hdense (aym G τ).injOn
  have hsource := y0s hL G hτ aaJ hinj hD
  refine ⟨hsource, eq_univ_iff_forall.mpr ?_⟩
  intro q
  obtain ⟨x, rfl⟩ := y0r hL G hτ aaJ q
  exact (aym G τ).map_source (hsource.symm ▸ mem_univ x)
end PoincareMT.abG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter VectorField
open Poincare.Geometry.Riemannian.Convexity
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem fET
    (g : RiemannianMetric n M) (a : M) {y : M}
    (hy : y ∈ (extChartAt (𝓡 n) a).source) (v w : Qd (𝓡 n) y) :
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
    {F : M → M} {x : M} (hF : ContMDiffAt (𝓡 n) (𝓡 n) ∞ F x)
    (a : M) (ha : F x ∈ (extChartAt (𝓡 n) a).source)
    (v w : TangentSpace (𝓡 n) x) :
    let c := extChartAt (𝓡 n) a
    let d := extChartAt (𝓡 n) x
    g.c7 c.symm (c (F x))
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) v)
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) w) =
        g.inner (F x) (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) := by
  let c := extChartAt (𝓡 n) a
  let d := extChartAt (𝓡 n) x
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) c (F x) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) d.symm (d x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
        (extChartAt_target_mem_nhds x)).mdifferentiableAt (by simp)
  have d31 : mfderiv (𝓡 n) (𝓡 n) d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hFd : MDifferentiableAt (𝓡 n) (𝓡 n) F (d.symm (d x)) := by
    simpa only [d, extChartAt_to_inv] using hF.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 n) (𝓡 n) c (F (d.symm (d x))) := by
    simpa only [d, extChartAt_to_inv] using hc
  have hderiv := mfderiv_comp (d x) hcd (hFd.comp (d x) hd)
  rw [mfderiv_comp (d x) hFd hd, d31, ContinuousLinearMap.comp_id] at hderiv
  rw [mfderiv_eq_fderiv] at hderiv
  change fderiv ℝ (c ∘ F ∘ d.symm) (d x) =
    (mfderiv (𝓡 n) (𝓡 n) c (F (d.symm (d x)))).comp
      (mfderiv (𝓡 n) (𝓡 n) F (d.symm (d x))) at hderiv
  rw [show d.symm (d x) = x from extChartAt_to_inv x] at hderiv
  dsimp only
  rw [hderiv]
  exact fET g a ha _ _
private theorem zgd
    (X : (x : M) → Qd (𝓡 n) x) (a : M)
    {z : Qa ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm X z =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a)
        ((extChartAt (𝓡 n) a).symm z) (X ((extChartAt (𝓡 n) a).symm z)) := by
  let c := extChartAt (𝓡 n) a
  have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hz
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 n) (c.map_target hz)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hcomp
  change (mfderiv (𝓡 n) (𝓡 n) c.symm (c (c.symm z))).comp
    (mfderiv (𝓡 n) (𝓡 n) c (c.symm z)) = ContinuousLinearMap.id ℝ _ at hcomp
  rw [c.right_inv hz] at hcomp
  apply hi.injective
  rw [mpullback, hi.self_apply_inverse]
  exact (congrArg (fun L => L (X (c.symm z))) hcomp).symm
private theorem bWa
    {X : (x : M) → Qd (𝓡 n) x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ X) (p : M) (t : ℝ)
    (hp : γ t ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qu (fun u => extChartAt (𝓡 n) p (γ u))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t) (X (γ t))) t := by
  have hc := ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hp).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h := hc.comp t (hγ t)
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply h.congr_mfderiv
  ext
  exact (congrArg (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t))
    (one_smul ℝ (X (γ t)))).trans (one_smul ℝ _).symm
private theorem zge
    {F : M → M} {x : M} (hF : ContMDiffAt (𝓡 n) (𝓡 n) ∞ F x)
    (v : TangentSpace (𝓡 n) x) :
    let c := extChartAt (𝓡 n) (F x)
    let d := extChartAt (𝓡 n) x
    mfderiv (𝓡 n) (𝓡 n) c.symm (c (F x))
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) v) = mfderiv (𝓡 n) (𝓡 n) F x v := by
  let c := extChartAt (𝓡 n) (F x)
  let d := extChartAt (𝓡 n) x
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) d.symm (d x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
        (extChartAt_target_mem_nhds x)).mdifferentiableAt (by simp)
  have hdx : d.symm (d x) = x := extChartAt_to_inv x
  have d31 : mfderiv (𝓡 n) (𝓡 n) d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hFd : MDifferentiableAt (𝓡 n) (𝓡 n) F (d.symm (d x)) := by
    rw [hdx]
    exact hF.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 n) (𝓡 n) c (F (d.symm (d x))) := by
    rw [hdx]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have he := mfderiv_comp (d x) hcd (hFd.comp (d x) hd)
  rw [mfderiv_comp (d x) hFd hd, d31, ContinuousLinearMap.comp_id,
    mfderiv_eq_fderiv, hdx] at he
  simp only [Function.comp_apply] at he
  rw [hdx] at he
  dsimp only
  rw [he]
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 n) (mem_extChartAt_source (I := 𝓡 n) (F x))
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  exact congrArg (fun L => L (mfderiv (𝓡 n) (𝓡 n) F x v)) hinv
theorem qag
    (D : aO g)
    {X : (x : M) → TangentSpace (𝓡 n) x} {Φ : ℝ → M → M}
    (hX : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    (hΦ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) X)
    (x : M) (v : TangentSpace (𝓡 n) x) (t : ℝ) :
    let w := mfderiv (𝓡 n) (𝓡 n) (Φ t) x v
    HasDerivAt (fun s => g.inner (Φ s x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v))
      (2 * g.inner (Φ t x) (D.connection X (Φ t x) w) w) t := by
  let c := extChartAt (𝓡 n) (Φ t x)
  let d := extChartAt (𝓡 n) x
  let q : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z => c (Φ z.1 (d.symm z.2))
  let G := mpullback (𝓡 n) (𝓡 n) c.symm X
  have hdx : d.symm (d x) = x := extChartAt_to_inv x
  have hqt : q (t, d x) = c (Φ t x) := by simp only [q, hdx]
  have hct : q (t, d x) ∈ c.target := by rw [hqt]; exact mem_extChartAt_target _
  have hd : ContMDiffAt (𝓡 n) (𝓡 n) ∞ d.symm (d x) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)
  have hcs (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ c.target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm z :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) (Φ t x) hz).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
  have hi (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hz
  have acg : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) => Φ z.1 (d.symm z.2)) (t, d x) := by
    have hp : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) => (z.1, d.symm z.2)) (t, d x) :=
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk
        (hd.comp (t, d x) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
    exact (hs _).comp (t, d x) hp
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (Φ t (d.symm (d x))) := by
    rw [hdx]
    exact contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : ContDiffAt ℝ ∞ q (t, d x) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp (t, d x) acg)
  have hG : DifferentiableAt ℝ G (q (t, d x)) := by
    have hp := (hX (c.symm (q (t, d x)))).mpullback_vectorField_preimage
      (hcs _ hct) (hi _ hct) (by simp)
    rw [Bundle.contMDiffAt_totalSpace] at hp
    exact (contMDiffAt_iff_contDiffAt.mp (by simpa using hp.2)).differentiableAt (by simp)
  have hF (s : ℝ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (Φ s) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hout : ∀ᶠ y in 𝓝 (d x), Φ t (d.symm y) ∈ c.source :=
    ((hF t _).comp (d x) hd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (Φ t x)).mem_nhds
        (by simpa only [Function.comp_apply, hdx] using mem_extChartAt_source (I := 𝓡 n) (Φ t x)))
  have htime : ∀ᶠ y in 𝓝 (d x),
      HasDerivAt (fun s => q (s, y)) (G (q (t, y))) t := by
    filter_upwards [hout] with y hy
    have hh := bWa (hΦ (d.symm y)) (Φ t x) t
      (by simpa only [c, extChartAt_source] using hy)
    have aaL := zgd X (Φ t x) (c.map_source hy)
    change G (c (Φ t (d.symm y))) =
      mfderiv (𝓡 n) (𝓡 n) c (c.symm (c (Φ t (d.symm y))))
        (X (c.symm (c (Φ t (d.symm y))))) at aaL
    rw [c.left_inv hy] at aaL
    change HasDerivAt (fun s => c (Φ s (d.symm y))) (G (c (Φ t (d.symm y)))) t
    rw [aaL]
    exact hh
  obtain ⟨gE, DE, V, hVo, hqV, bP9, hE⟩ :=
    RiemannianMetric.aIZ (isOpen_extChartAt_target (Φ t x)) hct
      (g.c7 c.symm) (g.apf (Φ t x))
      (fun z _ a b => g.symm _ _ _)
      (fun z hz a ha => by
        apply g.pos (c.symm z)
        intro hzero
        apply ha
        apply (hi z hz).injective
        rw [map_zero]
        exact hzero)
  have d7 : ∀ᶠ z in 𝓝 (q (t, d x)), ∀ a b : EuclideanSpace ℝ (Fin n),
      gE.inner z a b = g.inner (c.symm z)
        (mfderiv (𝓡 n) (𝓡 n) c.symm z a) (mfderiv (𝓡 n) (𝓡 n) c.symm z b) := by
    filter_upwards [hVo.mem_nhds hqV] with z hz a b
    exact congrArg (fun B => B a b) (hE z hz)
  have hinv : ∀ᶠ z in 𝓝 (q (t, d x)),
      (mfderiv (𝓡 n) (𝓡 n) c.symm z).IsInvertible :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' hct) hi
  let w := fderiv ℝ (fun y => q (t, y)) (d x) v
  have hw : mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x)) w =
      mfderiv (𝓡 n) (𝓡 n) (Φ t) x v := by
    rw [hqt]
    exact zge (hF t x) v
  have hconn := DE.bZP D (hcs _ hct) hinv d7
    ((hX _).mdifferentiableAt (by simp)) w
  have hpair := nSk DE hq hG htime v
  dsimp only at hpair ⊢
  have aYO : 2 * gE.inner (q (t, d x)) (DE.connection G (q (t, d x)) w) w =
      2 * g.inner (Φ t x)
        (D.connection X (Φ t x) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v))
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) := by
    rw [hconn, d7.self_of_nhds, (hi _ hct).self_apply_inverse, hw]
    rw [hqt, c.left_inv (mem_extChartAt_source (Φ t x))]
  have aT8 := hpair.congr_deriv aYO
  apply aT8.congr_of_eventuallyEq
  have ht : ContinuousAt (fun s => Φ s x) t :=
    (hs.comp (contMDiff_id.prodMk contMDiff_const)).continuous.continuousAt
  have bZu : ContinuousAt (fun s => q (s, d x)) t := by
    have hp : Tendsto (fun s : ℝ => (s, d x)) (𝓝 t) (𝓝 (t, d x)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (show Tendsto q (𝓝 (t, d x)) (𝓝 (q (t, d x))) from hq.continuousAt).comp hp
  filter_upwards [ht.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 n) (Φ t x)).mem_nhds
      (mem_extChartAt_source _)), bZu.preimage_mem_nhds (hVo.mem_nhds hqV)] with s hsx hsq
  have hm := hE (q (s, d x)) hsq
  change g.inner (Φ s x) _ _ = gE.jd (q (s, d x)) _ _
  rw [hm]
  simpa +instances only [q, c, d, Function.comp_def, extChartAt_to_inv] using
    (eI0 (g := g) (hF s x) (Φ t x) hsx v v).symm
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.aKp
section ibw
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem pEP (D : aO g)
    (hD : D.adt) (hR : ∀ x, 0 < D.aF x) (beta : ℝ) :
    Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x =>
      g.inner x (D.gradient D.aF x) (D.gradient D.aF x) /
        D.aF x + 240 * (D.z6 x - D.aF x ^ 2 / 3) -
          beta * D.aF x ^ 2) := by
  have hRs := hD.atH
  have hSs := bY.eUM D hD
  have hGs := lVS D hRs
  have hc (c : ℝ) : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => c) := contMDiff_const
  have aDz := hSs.sub ((hc (1 / 3)).smul (hRs.pow 2))
  have h := ((hGs.div₀ hRs (fun y => (hR y).ne')).add
    ((hc 240).smul aDz)).sub ((hc beta).smul (hRs.pow 2))
  convert h using 1
  funext y
  change _ = g.inner y (D.gradient D.aF y) (D.gradient D.aF y) /
    D.aF y + 240 * (D.z6 y - (1 / 3) * D.aF y ^ 2) -
      beta * D.aF y ^ 2
  ring
theorem xnu
    (hC : kD.{u}) {J : Set ℝ} (F : bY n M J)
    (hR : ∀ t ∈ J, ∀ x, 0 < (F.connection t).aF x) (beta : ℝ) :
    Qo (fun p : ℝ × M => (F.metric p.1).inner p.2
        ((F.connection p.1).gradient (F.connection p.1).aF p.2)
        ((F.connection p.1).gradient (F.connection p.1).aF p.2) /
          (F.connection p.1).aF p.2 +
      240 * ((F.connection p.1).z6 p.2 -
        (F.connection p.1).aF p.2 ^ 2 / 3) -
      beta * (F.connection p.1).aF p.2 ^ 2) (J ×ˢ univ) := by
  have eRi := (hC.azp n M J F).continuousOn
  have dO7 := aaH.dMY F
  have xn6 := pEO hC F
  exact ((xn6.div eRi (fun p hp => (hR p.1 hp.1 p.2).ne')).add
    (continuousOn_const.mul (dO7.sub ((eRi.pow 2).div_const 3)))).sub
      (continuousOn_const.mul (eRi.pow 2))
theorem xnv
    (hC : kD.{u}) {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (hR : 0 < (F.connection t).aF x) (beta : ℝ) :
    Qc ℝ (fun s => (F.metric s).inner x
        ((F.connection s).gradient (F.connection s).aF x)
        ((F.connection s).gradient (F.connection s).aF x) /
          (F.connection s).aF x +
      240 * ((F.connection s).z6 x - (F.connection s).aF x ^ 2 / 3) -
        beta * (F.connection s).aF x ^ 2) t := by
  have hdR := (hC.ay4 n M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hdS := F.iuX hC ht x
  have hdG := lVT hC F ht x
  exact (((hdG.div hdR hR.ne').add
    ((hdS.sub ((hdR.pow 2).div_const 3)).const_mul 240)).sub
      ((hdR.pow 2).const_mul beta)).differentiableAt
end ibw
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [T2Space M]
theorem xnx
    (hC : kD.{u}) {J : Set ℝ} (F : bY 3 M J)
    {t : ℝ} (ht : t ∈ interior J)
    (hR : ∀ y, 0 < (F.connection t).aF y) (x : M)
    (m5 : ∀ v : TangentSpace (𝓡 3) x, (F.metric t).inner x v v = 1 →
      0 ≤ (F.connection t).e4 x v v)
    {beta : ℝ} (aam : 0 ≤ beta) (iu0 : beta ≤ 1) :
    let H := fun s y => (F.metric s).inner y
      ((F.connection s).gradient (F.connection s).aF y)
      ((F.connection s).gradient (F.connection s).aF y) /
        (F.connection s).aF y +
      240 * ((F.connection s).z6 y - (F.connection s).aF y ^ 2 / 3) -
        beta * (F.connection s).aF y ^ 2
    deriv (fun s => H s x) t ≤ (F.connection t).laplacian (H t) x +
      960 * (F.connection t).aF x *
        ((F.connection t).z6 x - (F.connection t).aF x ^ 2 / 3) -
      (4 * beta / 3) * (F.connection t).aF x ^ 3 := by
  dsimp only
  let D := F.connection t
  let R := D.aF
  let S := D.z6
  let G := fun y => (F.metric t).inner y (D.gradient R y) (D.gradient R y)
  let q := fun s y => (F.metric s).inner y
    ((F.connection s).gradient (F.connection s).aF y)
    ((F.connection s).gradient (F.connection s).aF y) /
      (F.connection s).aF y
  let H := fun s y => q s y +
    240 * ((F.connection s).z6 y - (F.connection s).aF y ^ 2 / 3) -
      beta * (F.connection s).aF y ^ 2
  let A := ∑ k, ∑ i, ∑ j, (D.j7 D.v9 x
    ![(F.metric t).orthonormalBasis x k, (F.metric t).orthonormalBasis x i,
      (F.metric t).orthonormalBasis x j]) ^ 2
  let C := ∑ i, ∑ j, D.e4 x ((F.metric t).orthonormalBasis x i)
    ((F.metric t).orthonormalBasis x j) *
      (∑ a, ∑ c, D.jW x ((F.metric t).orthonormalBasis x i)
        ((F.metric t).orthonormalBasis x a) ((F.metric t).orthonormalBasis x j)
        ((F.metric t).orthonormalBasis x c) *
          D.e4 x ((F.metric t).orthonormalBasis x a) ((F.metric t).orthonormalBasis x c))
  let V := (F.metric t).inner x (D.gradient R x) (D.gradient S x)
  have hD := hC.acO 3 M (F.metric t) D
  have hRs := hD.atH
  have hSs := bY.eUM D hD
  have hGs := lVS D hRs
  have hqs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (q t) :=
    hGs.div₀ hRs (fun y => (hR y).ne')
  have hc (c : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => c) := contMDiff_const
  have hdef : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => S y - R y ^ 2 / 3) := by
    convert hSs.sub ((hc (1 / 3)).smul (hRs.pow 2)) using 1
    funext y
    change S y - R y ^ 2 / 3 = S y - (1 / 3) * R y ^ 2
    ring
  have hnorm := jSW D hD x m5
  have hG : 0 ≤ G x := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    change 0 ≤ inner ℝ (D.gradient R x) (D.gradient R x)
    exact real_inner_self_nonneg
  have hS : 0 ≤ S x := (div_nonneg (sq_nonneg _) (by norm_num)).trans hnorm.1
  have hRx : 0 < R x := hR x
  have hV := xn7 D hD x (hR x) hnorm.2
  have hV' : 4 / R x * V ≤ 4 * (A + G x) := by
    have h := mul_le_mul_of_nonneg_left hV (show 0 ≤ 4 / R x by positivity)
    change 4 / R x * V ≤ 4 / R x * (R x * (A + G x)) at h
    have hid : 4 / R x * (R x * (A + G x)) = 4 * (A + G x) := by
      field_simp [hRx.ne']
    rwa [hid] at h
  have hquot := xm5 hC F ht hR x
  have hQ : deriv (fun s => q s x) t ≤ D.laplacian (q t) x + 4 * A + 4 * G x := by
    have hnon : 0 ≤ 2 * S x * G x / R x ^ 2 := by positivity
    change deriv (fun s => q s x) t ≤ D.laplacian (q t) x +
      4 / R x * V - 2 * S x * G x / R x ^ 2 at hquot
    linarith only [hquot, hV', hnon]
  have hdR := (hC.ay4 3 M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hdS := F.iuX hC ht x
  have hdG := lVT hC F ht x
  have hdq := (hdG.div hdR hRx.ne').differentiableAt.hasDerivAt
  have htime := (((hdq.add ((hdS.sub ((hdR.pow 2).div_const 3)).const_mul 240))).sub
    ((hdR.pow 2).const_mul beta)).deriv
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at htime
  change deriv (fun s => H s x) t = deriv (fun s => q s x) t +
    240 * (D.laplacian S x - 2 * A + 4 * C -
      (2 * R x * (D.laplacian R x + 2 * S x)) / 3) -
    beta * (2 * R x * (D.laplacian R x + 2 * S x)) at htime
  have oD : D.laplacian (H t) x = D.laplacian (q t) x +
    240 * (D.laplacian S x - (2 * R x * D.laplacian R x + 2 * G x) / 3) -
    beta * (2 * R x * D.laplacian R x + 2 * G x) := by
    have pEY : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => 240 * (S y - R y ^ 2 / 3)) :=
      (hc 240).smul hdef
    have xn8 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => beta * R y ^ 2) :=
      (hc beta).smul (hRs.pow 2)
    have hsum : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => q t y + 240 * (S y - R y ^ 2 / 3)) :=
      hqs.add pEY
    have apq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (1 / 3 : ℝ) * R y ^ 2) :=
      (hc (1 / 3)).smul (hRs.pow 2)
    change D.laplacian (fun y => q t y + 240 * (S y - R y ^ 2 / 3) - beta * R y ^ 2) x = _
    rw [D.laplacian_sub hsum xn8,
      D.laplacian_add hqs pEY, D.beZ,
      D.beZ]
    have cZc : (fun y => S y - R y ^ 2 / 3) =
        fun y => S y - (1 / 3 : ℝ) * R y ^ 2 := by funext y; ring
    rw [cZc, D.laplacian_sub hSs apq,
      D.beZ, D.g8s hRs]
    ring
  have hA := xm2 D hD x
  have xn9 := mul_le_mul_of_nonneg_right iu0 hG
  have a2z := xoa D hD x (hR x) m5
  have hscalar := mul_le_mul_of_nonneg_left hnorm.1
    (show 0 ≤ 4 * beta * R x by positivity)
  change deriv (fun s => H s x) t ≤ D.laplacian (H t) x +
    960 * R x * (S x - R x ^ 2 / 3) - (4 * beta / 3) * R x ^ 3
  change (7 / 20 : ℝ) * G x ≤ A at hA
  change 4 * C - (4 / 3) * R x * S x ≤ 4 * R x * (S x - R x ^ 2 / 3) at a2z
  nlinarith only [htime, oD, hQ, hA, hG, xn9, a2z, hscalar]
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure fM3 : Prop where
  eaT : esx →
    eOw →
    eOx.{u} →
    fM1.{u} →
    ∀ eyb : ℝ, 0 < eyb →
      ∃ S : afB.{u},
        2 * S.setup.epsilon ≤ eyb
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
universe u
namespace PoincareMT.bPT
noncomputable def extension (F : kW.{u}) {a : ℝ}
    (ha : a ∈ F.vO) [IsEmpty (F.slice a).carrier] : aC8 F where
  extended := flow F ha
  bhC := F.ao7
  alW := rfl
  aZ0 := rfl
  a1T := rfl
  identify := identify F ha
  amg := lJT F ha
  bXF := fun _ _ => Iff.rfl
  eaU := fun p q hpq hJ hfree hJ' _ s t x =>
    wB8 F ha p q hpq hJ hfree hJ' s t x
  dcH := fun _ _ _ _ _ => rfl
  evS := by
    intro T hT _ aFd hNew
    let : Nonempty (slice F a T).carrier := hNew
    exact wB9 F ha T hT
  eaV := by
    intro T hT _ aFd hNew t ht _
    let : Nonempty (slice F a T).carrier := hNew
    exact wCa F ha T hT t ht
  eaW := by
    intro T hT _ aFd hNew t ht _ x _
    let : Nonempty (slice F a T).carrier := hNew
    exact wCb F ha T hT t ht x
  eTh := fun _ _ _ _ _ => rfl
@[simp] theorem ae7z (F : kW.{u}) {a : ℝ}
    (ha : a ∈ F.vO) [IsEmpty (F.slice a).carrier] :
    (extension F ha).extended.vO = Ici 0 := rfl
end PoincareMT.bPT
end
section
open Set
universe u
namespace PoincareMT.auj
theorem ipY {j : ℕ} {t : ℝ}
    (ht : t ∈ auk j) : 0 ≤ t := by
  by_cases hj : j = 0
  · subst j
    exact ht.1
  · have hlo : wO (j - 1) ≤ t :=
      (show t ∈ Ico (wO (j - 1)) (wO j) from
        by simpa [auk, hj] using ht).1
    exact (div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num)).trans hlo
variable (S : afB.{u})
  (N : aKm S) (C : a0R S N)
theorem wDR (n : ℕ) (F : kW.{u}) (delta : ℝ → ℝ)
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (schedule S N C).r j ∧
      F.parameters.kappa t = (schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (schedule S N C).Delta j) :
    (∀ t ∈ bJm (aFf S N C n).i,
      F.parameters.r t = (canonical S N C n).nO) ∧
    (∀ t ∈ bJm (aFf S N C n).i,
      F.parameters.kappa t = (cnb S N C n).bv7) ∧
    (∀ t ∈ bJm (aFf S N C n).i,
      F.parameters.h t = (aFf S N C n).setup.selector.h
        (F.parameters.delta t * F.parameters.r t) (F.parameters.delta t)) ∧
    (∀ t ∈ aOG (aFf S N C n),
      F.parameters.delta t ≤ (canonical S N C n).bo1) := by
  have hentry {t : ℝ} (ht : t ∈ bJm (aFf S N C n).i) :
      t ∈ auk (n + 2) := by
    simpa [auk, bJm, bv6] using ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (bk3 (n + 2) t (hentry ht) (ipY (hentry ht))).1.trans
      (wBB S N C n)
  · intro t ht
    exact (bk3 (n + 2) t (hentry ht) (ipY (hentry ht))).2.1.trans
      (wBC S N C n)
  · intro t ht
    rw [ipG, hdelta t (ipY (hentry ht))]
    exact (bk3 (n + 2) t (hentry ht) (ipY (hentry ht))).2.2
  · intro t ht
    have ht0 : 0 ≤ t :=
      (div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by norm_num)).trans ht.1
    rw [hdelta t ht0]
    exact wBL S N C delta
      (fun j t hj => j8 j t hj (ipY hj)) n t ht
end PoincareMT.auj
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.dpH
variable (S : afB.{u})
  (N : aKm S) (C : a0R S N)
  (delta : ℝ → ℝ) (hmono : AntitoneOn delta (Ici 0))
  (hpos : ∀ t, 0 ≤ t → 0 < delta t)
  (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
    delta t ≤ (auj.schedule S N C).Delta j)
include j8 in
theorem wCB (F : kW.{u})
    (hP : F.parameters = (auj.schedule S N C).parameters delta hmono hpos)
    (hstd : F.n5 = S.setup.n5)
    (hK : F.aj5 = S.constants) (hAd : ayj F)
    (b5o : ai7 F) (O : adG F) (hH : O.H = 1 / 16) :
    apF S.dpC F O := by
  have pnQ : F.parameters.epsilon = S.setup.epsilon := by rw [hP]; rfl
  have lKt (j : Fin (S.dpC.i + 1)) :
      (auj.schedule S N C).r j.val = S.dpC.r j ∧
      (auj.schedule S N C).kappa j.val = S.dpC.kappa j ∧
      (auj.schedule S N C).Delta j.val ≤ S.dpC.Delta j :=
    auj.gEg S N C 0 j
  have aLS {t : ℝ} (ht : t ∈ abg O) : t ≤ 1 / 16 := by
    exact (ht.2.trans_le hH.le).le
  refine {
    alW := hstd
    aZ0 := hK
    aaX := pnQ
    C_eq := by rw [hP]; rfl
    admissible := hAd
    amQ := fun t _ ht => b5o t ht
    canonical := ?_
    asd := ?_
    eaY := ?_
    dD5 := ?_
    dD6 := ?_
    eaZ := ?_ }
  · intro j _ t ht cho x bdD
    have bau := ((S.aiz.gEy F).2 t cho (aLS ht.1) x).2.1
    have hInv : 200 ≤ S.setup.epsilon⁻¹ := by
      have h := one_div_le_one_div_of_le S.setup.epsilon_pos
        (S.setup.a3g.trans (min_le_left _ _))
      norm_num [one_div] at h
      exact h
    change S.setup.epsilon⁻¹ ^ 2 ≤ (F.connection t).aF x at bdD
    exfalso
    nlinarith [le_abs_self ((F.connection t).aF x)]
  · intro j _ t ht cho x _ r hr c2t _ _ _
    exact ((S.aiz.gEy F).2 t cho (aLS ht.1) x).2.2 r hr
      (c2t.trans_eq pnQ)
  · intro j _ t ht
    rw [hP]
    exact (j8 j.val t ht.2 ht.1.1).trans (lKt j).2.2
  · intro j _ t ht
    rw [hP, byd.lJ5 _ _ _ _ ht.2]
    exact (lKt j).1
  · intro j _ t ht
    rw [hP, byd.lJ6 _ _ _ _ ht.2]
    exact (lKt j).2.1
  · intro j _ t ht
    rw [hP]
    rfl
end PoincareMT.dpH
end
section
open Set
open scoped ENNReal
universe u
namespace PoincareMT
private theorem wCk {j : ℕ} {t : ℝ}
    (ht : t ∈ auk j) : t < wO j := by
  by_cases hj : j = 0
  · subst j
    exact ht.2
  · exact (show t ∈ Ico (wO (j - 1)) (wO j) from
      by simpa [auk, hj] using ht).2
private theorem lJ7 {K : agd}
    {p : afC K} {F : kW.{u}}
    {O : adG F} (hH : O.H ≤ wO p.i)
    {t : ℝ} (ht : t ∈ abg O) :
    ∃ j : Fin (p.i + 1), t ∈ auk j.val := by
  have hj := auj.ipM (ht.2.trans_le hH)
  exact ⟨⟨auj.bJl t, Nat.lt_succ_of_le hj⟩,
    auj.pm9 ht.1⟩
theorem apF.pna
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (O' : adG F)
    (hstart : wO p.i ≤ O.H) (aLl : ai7 F) :
    apF p F O' := by
  have htime {j : Fin (p.i + 1)} {t : ℝ}
      (ht : t ∈ abg O' ∩ auk j.val) :
      t ∈ abg O ∩ auk j.val := by
    refine ⟨⟨ht.1.1, ?_⟩, ht.2⟩
    exact (wCk ht.2).trans_le
      ((auj.fk0.monotone
        (Nat.le_of_lt_succ j.isLt)).trans hstart)
  exact {
    alW := old.alW
    aZ0 := old.aZ0
    aaX := old.aaX
    C_eq := old.C_eq
    admissible := old.admissible
    amQ := fun t _ ht => aLl t ht
    canonical := fun j hj t ht => old.canonical j hj t (htime ht)
    asd := fun j hj t ht => old.asd j hj t (htime ht)
    eaY := fun j hj t ht => old.eaY j hj t (htime ht)
    dD5 := fun j hj t ht => old.dD5 j hj t (htime ht)
    dD6 := fun j hj t ht => old.dD6 j hj t (htime ht)
    eaZ := fun j hj t ht => old.eaZ j hj t (htime ht) }
theorem apF.wCl
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (hH : O.H ≤ wO p.i)
    {Q : cbO.{u} p} (R : bMu p Q) :
    apl F (abg O) R.nO := by
  intro t ht htF x hx
  obtain ⟨j, hj⟩ := lJ7 hH ht
  have hji : j.val ≤ p.i := Nat.le_of_lt_succ j.isLt
  have hr : R.nO ≤ p.r j := R.evT.trans (p.che hji)
  have hinv : (p.r j)⁻¹ ≤ R.nO⁻¹ := (inv_le_inv₀ (p.r_pos j) R.r_pos).2 hr
  have aek := pow_le_pow_left₀ (inv_nonneg.mpr (p.r_pos j).le) hinv 2
  exact old.canonical j hji t ⟨ht, hj⟩ htF x (aek.trans hx)
theorem apF.wCm
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (hH : O.H ≤ wO p.i)
    (Q : cbO.{u} p) :
    cBJ F (abg O) Q.bv7 := by
  intro t ht htF x hx r hr hre e hzero kq
  obtain ⟨j, hj⟩ := lJ7 hH ht
  have hji : j.val ≤ p.i := Nat.le_of_lt_succ j.isLt
  have hk : Q.bv7 ≤ p.kappa j := Q.lJ8.trans (p.c2n hji)
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hk (pow_nonneg hr.le 3))).trans
      (old.asd j hji t ⟨ht, hj⟩ htF x hx r hr hre e hzero kq)
theorem apF.wCn
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (hH : O.H ≤ wO p.i) :
    lJ9 F (abg O) := by
  intro t ht htF x hx r hr hre e hzero kq
  obtain ⟨j, hj⟩ := lJ7 hH ht
  have hji : j.val ≤ p.i := Nat.le_of_lt_succ j.isLt
  have hv := old.asd j hji t ⟨ht, hj⟩ htF x hx r hr hre e hzero kq
  simpa only [old.dD6 j hji t ⟨ht, hj⟩] using hv
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem btn.yss (P : btn.{u})
    {F : kW.{u}} {T : ℝ} (L : aRq F T) :
    Nonempty (apc L.cvl) :=
  P.m33.dpz F L.cvl
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u v
namespace PoincareMT.Proofs.wI
theorem ymQ
    {X : Type u} {Y : Type v} [Qb X] [Qb Y]
    [T2Space X] [T2Space Y] {f : X → Y} {B : Set X}
    (hB : Qs B) (hf : Qo f B) (q : Y)
    (e : {z : X // z ∈ B ∧ f z = q} → Qg X Y)
    (hsource : ∀ z, z.val ∈ (e z).source)
    (hvalue : ∀ z, EqOn (e z) f (e z).source) :
    ∃ J : Finset {z : X // z ∈ B ∧ f z = q},
      ∃ V : Set Y, IsOpen V ∧ q ∈ V ∧
        (∀ i ∈ J, V ⊆ (e i).target) ∧
        ∀ z ∈ B, f z ∈ V → ∃ i ∈ J, z ∈ (e i).source := by
  classical
  let : T1Space Y := T2Space.t1Space
  let K : Set X := {z | z ∈ B ∧ f z = q}
  have aB9 : IsClosed K := by
    change IsClosed (B ∩ f ⁻¹' {q})
    exact hf.preimage_isClosed_of_isClosed hB.isClosed isClosed_singleton
  have hK : Qs K := hB.of_isClosed_subset aB9 (fun _ hz => hz.1)
  obtain ⟨J, hcover⟩ := hK.elim_finite_subcover (fun i : K => (e i).source)
    (fun i => (e i).open_source) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hsource ⟨z, hz⟩⟩)
  let U := ⋃ i ∈ J, (e i).source
  have hU : IsOpen U := isOpen_iUnion (fun i => isOpen_iUnion (fun _ => (e i).open_source))
  have hbad : IsClosed (f '' (B \ U)) :=
    ((hB.diff hU).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  let V := (f '' (B \ U))ᶜ ∩ ⋂ i ∈ J, (e i).target
  have hV : IsOpen V := hbad.isOpen_compl.inter
    (isOpen_biInter_finset (fun i _ => (e i).open_target))
  have hqV : q ∈ V := by
    constructor
    · rintro ⟨z, hz, heq⟩
      exact hz.2 (hcover ⟨hz.1, heq⟩)
    · apply mem_iInter.mpr
      intro i
      apply mem_iInter.mpr
      intro _
      have htarget := (e i).map_source (hsource i)
      rwa [hvalue i (hsource i), i.property.2] at htarget
  refine ⟨J, V, hV, hqV, ?_, ?_⟩
  · intro i hi z hz
    exact mem_iInter.mp (mem_iInter.mp hz.2 i) hi
  · intro z hz htarget
    have hzU : z ∈ U := by
      by_contra hnot
      exact htarget.1 ⟨z, ⟨hz, hnot⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzU
    obtain ⟨hiJ, ymR⟩ := mem_iUnion.mp hi
    exact ⟨i, hiJ, ymR⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem iBc
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain) :
    (E.adZ Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)).curve
      (Real.sqrt tau) = (aL4 E tau kB.le q0 Z).val := by
  have hs : Real.sqrt tau ∈ nU 0 ((Real.sqrt tau) ^ 2) := by
    exact ⟨by simp, by rw [Real.sqrt_sq (Real.sqrt_nonneg tau)]⟩
  exact ((E.adZ Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)).agrees _ hs).trans
    ((E.path Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)).aQy.trans
      (c3l E kB.le q0 hZ).symm)
noncomputable def edw
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    (Z : G.Horizontal x) (hZ : (Z, Real.sqrt tau) ∈ E.domain) :
    G.Horizontal (aL4 E tau kB.le q0 Z).val :=
  iBc E kB q0 hZ ▸
    (E.adZ Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)).zP
      (Real.sqrt tau)
private theorem yns {a b : G.Point} (h : a = b)
    (v w : G.Horizontal a) :
    G.e9.q8.inner b (h ▸ v) (h ▸ w) =
      G.e9.q8.inner a v w := by
  cases h
  rfl
private theorem cIK {a b : G.Point} (h : a = b)
    (v : G.Horizontal a) :
    (show ahC n from (h ▸ v : G.Horizontal b).val) = v.val := by
  cases h
  rfl
private theorem ynt
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain)
    (h : (E.adZ Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)).curve
      (Real.sqrt tau) = E.gamma Z (Real.sqrt tau)) :
    (c3l E kB.le q0 hZ) ▸ edw E kB q0 Z hZ =
      h ▸ (E.adZ Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)).zP
        (Real.sqrt tau) := by
  apply Subtype.ext
  simp only [edw, cIK]
  rfl
theorem ynu
    (LG : bmH G)
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain) (W : G.Horizontal x) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨metric⟩
    mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ))
        (fun V => E.action V (Real.sqrt tau)) Z W =
      G.e9.q8.inner (aL4 E tau kB.le q0 Z).val
        (edw E kB q0 Z hZ)
        ((G.slices (T - tau)).aoE (aL4 E tau kB.le q0 Z)
          (mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n)
            (aL4 E tau kB.le q0) Z W)) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  obtain ⟨h, fO⟩ := (LG.exponential.dRW T x E).2 Z
    (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB) |>.2 W
  let v := (G.slices (T - tau)).aoE (aL4 E tau kB.le q0 Z)
    (mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n)
      (aL4 E tau kB.le q0) Z W)
  have hv : (c3l E kB.le q0 hZ) ▸ v =
      E.differential Z (Real.sqrt tau) hZ W := by
    apply Subtype.ext
    exact (cIK _ v).trans
      (pZZ E kB.le q0 hZ W)
  have d7 := yns (c3l E kB.le q0 hZ)
    (edw E kB q0 Z hZ) v
  rw [ynt E kB q0 hZ h, hv] at d7
  exact fO.trans d7
theorem pZ1
    (LG : bmH G)
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {A : Set (G.slices (T - tau)).Point} (hA : IsOpen A)
    (cek : ∀ q ∈ A, ∃ p : zH G T 0 tau x q.val,
      ajV p)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain)
    (hcenter : aL4 E tau kB.le q0 Z ∈ A)
    (hmin : ajV (E.path Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)))
    (hbij : Function.Bijective (E.differential Z (Real.sqrt tau) hZ))
    (uj : Qk (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q : (G.slices (T - tau)).Point => aMx G T 0 tau x q.val)
      (aL4 E tau kB.le q0 Z))
    (v : Qd (𝓡 n) (aL4 E tau kB.le q0 Z)) :
    mfderiv (𝓡 n) (𝓘(ℝ, ℝ))
        (fun q : (G.slices (T - tau)).Point => aMx G T 0 tau x q.val)
        (aL4 E tau kB.le q0 Z) v =
      G.e9.q8.inner (aL4 E tau kB.le q0 Z).val
        (edw E kB q0 Z hZ)
        ((G.slices (T - tau)).aoE (aL4 E tau kB.le q0 Z) v) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qe (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : Jb ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have sO := (jYK E kB.le q0 hZ).mpr hbij
  obtain ⟨W, hW⟩ := sO.surjective v
  have kS := congrArg (fun L : G.Horizontal x →L[ℝ] ℝ => L W)
    (ymY LG E kB q0 hA cek hZ hcenter hmin uj)
  have fO := ynu LG E kB q0 hZ W
  dsimp only at fO
  change mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ))
      (fun V => E.action V (Real.sqrt tau)) Z W =
    mfderiv (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q : (G.slices (T - tau)).Point => aMx G T 0 tau x q.val)
      (aL4 E tau kB.le q0 Z)
      (mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n)
        (aL4 E tau kB.le q0) Z W) at kS
  rw [hW] at kS
  rw [hW] at fO
  exact kS.symm.trans fO
private theorem ynv (q : G.Point) (v w : G.Horizontal q)
    (h : ∀ z : G.Horizontal q,
      G.e9.q8.inner q v z =
        G.e9.q8.inner q w z) : v = w := by
  have hzero : G.e9.q8.inner q (v - w) (v - w) = 0 := by
    simp only [map_sub, sub_apply, h, sub_self]
  by_contra hne
  exact (G.e9.q8.pos q (v - w) (sub_ne_zero.mpr hne)).ne' hzero
private theorem ynw {t : ℝ} {q1 q2 : (G.slices t).Point}
    (hpoint : q1 = q2) (v1 : G.Horizontal q1.val) (v2 : G.Horizontal q2.val)
    (L : (G.slices t).Point → Qa ℝ (Fin n) →L[ℝ] ℝ)
    (h1 : ∀ v, L q1 v = G.e9.q8.inner q1.val v1
      ((G.slices t).aoE q1 v))
    (h2 : ∀ v, L q2 v = G.e9.q8.inner q2.val v2
      ((G.slices t).aoE q2 v)) : HEq v1 v2 := by
  cases hpoint
  apply heq_of_eq
  apply ynv
  intro z
  obtain ⟨v, rfl⟩ := (G.slices t).aoE q1 |>.surjective z
  exact (h1 v).symm.trans (h2 v)
theorem ynb
    (LG : bmH G)
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {A : Set (G.slices (T - tau)).Point} (hA : IsOpen A)
    (cek : ∀ q ∈ A, ∃ p : zH G T 0 tau x q.val,
      ajV p)
    {Z W : G.Horizontal x}
    (hZ : (Z, Real.sqrt tau) ∈ E.domain) (hW : (W, Real.sqrt tau) ∈ E.domain)
    (hcenter : aL4 E tau kB.le q0 Z ∈ A)
    (hpoint : aL4 E tau kB.le q0 Z = aL4 E tau kB.le q0 W)
    (iBb : ajV (E.path Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)))
    (dPQ : ajV (E.path W (Real.sqrt tau) hW (Real.sqrt_pos.mpr kB)))
    (l9X : Function.Bijective (E.differential Z (Real.sqrt tau) hZ))
    (ijq : Function.Bijective (E.differential W (Real.sqrt tau) hW))
    (uj : Qk (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q : (G.slices (T - tau)).Point => aMx G T 0 tau x q.val)
      (aL4 E tau kB.le q0 Z)) :
    HEq (edw E kB q0 Z hZ)
      (edw E kB q0 W hW) := by
  apply ynw hpoint
    (edw E kB q0 Z hZ) (edw E kB q0 W hW)
    (fun q => mfderiv (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q' : (G.slices (T - tau)).Point => aMx G T 0 tau x q'.val) q)
  · exact pZ1 LG E kB q0 hA cek hZ hcenter iBb l9X uj
  · exact pZ1 LG E kB q0 hA cek hW
      (hpoint ▸ hcenter) dPQ ijq (hpoint ▸ uj)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "C" => ea8
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pCe (a : ℝ)
    (z : amy) (v : C) :
    mfderiv IC IC (fun w : amy => (w.1, w.2 - a)) z v = v := by
  erw [mfderiv_prodMk mdifferentiableAt_fst
    (mdifferentiableAt_snd.sub mdifferentiableAt_const), mfderiv_fst,
    mfderiv_sub mdifferentiableAt_snd mdifferentiableAt_const,
    mfderiv_snd, mfderiv_const]
  change (v.1, v.2 - 0) = v
  simp
theorem lUy (g₀ : k5)
    (z : amy) (hz : g₀.s9.radius < z.2) (v : C) :
    g₀.metric.inner (blg g₀ z)
      (mfderiv IC (𝓡 3) (blg g₀) z v)
      (mfderiv IC (𝓡 3) (blg g₀) z v) =
      (ada 0) z v v := by
  let T : amy → amy :=
    fun w => (w.1, w.2 - g₀.s9.radius)
  have hT : Qt IC IC ∞ T :=
    contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
  have hE := (fWJ g₀ (T z)
    (by dsimp [T]; linarith [g₀.s9.bm3])).mdifferentiableAt (by simp)
  have heq : blg g₀ =ᶠ[nhds z] g₀.s9.coordinate ∘ T := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with w hw
    exact jSj g₀ w hw.le
  have hd := heq.mfderiv_eq (I := IC) (I' := 𝓡 3)
  rw [mfderiv_comp z hE ((hT z).mdifferentiableAt (by simp))] at hd
  have hdv := congrArg (fun L => L v) hd
  change mfderiv IC (𝓡 3) (blg g₀) z v =
    mfderiv IC (𝓡 3) g₀.s9.coordinate (T z)
      (mfderiv IC IC T z v) at hdv
  have hTv : mfderiv IC IC T z v = v := pCe _ z v
  rw [hTv] at hdv
  rw [hdv, jSj g₀ z hz.le]
  exact g₀.s9.amg (T z) (sub_nonneg.mpr hz.le) v v
theorem xhM (g₀ : k5)
    (z : amy) (hz : 0 < z.2) (v : C) :
    g₀.metric.inner (blg g₀ z)
      (mfderiv IC (𝓡 3) (blg g₀) z v)
      (mfderiv IC (𝓡 3) (blg g₀) z v) ≤
      (ada 0) z v v := by
  by_cases hR : z.2 ≤ g₀.s9.radius + 1
  · let gGX : amy := (z.1, g₀.s9.radius + 1)
    have fma : 0 < gGX.2 := by
      dsimp [gGX]
      linarith [g₀.s9.radius_pos]
    have ab8 := lUy g₀ gGX (by dsimp [gGX]; linarith) v
    rw [pCB g₀ gGX fma v] at ab8
    have hrad := (fmG g₀).monotone hR
    have hrpos := (bPU g₀ _).mpr hz
    have xhN := (bPU g₀ _).mpr fma
    have hp := pCG g₀ hrpos.le xhN.le hrad
    have eM5 := pow_le_pow_left₀ (eUG g₀ hrpos).le hp 2
    have ha : 0 ≤ inner ℝ
        (mvfderiv (𝓡 2) (chJ g₀) z.1 v.1)
        (mvfderiv (𝓡 2) (chJ g₀) z.1 v.1) := real_inner_self_nonneg
    rw [pCB g₀ z hz v]
    calc
      _ ≤ bf5 g₀ (auy g₀ gGX.2) ^ 2 *
          inner ℝ (mvfderiv (𝓡 2) (chJ g₀) z.1 v.1)
            (mvfderiv (𝓡 2) (chJ g₀) z.1 v.1) + v.2 ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right eM5 ha) le_rfl
      _ = _ := ab8
  · exact (lUy g₀ z (by linarith) v).le
theorem lUp (S : ℝ)
    (z : amy) (v : C) :
    mfderiv IC IC (fun w : amy => (w.1, S - w.2)) z v = (v.1, -v.2) := by
  erw [mfderiv_prodMk mdifferentiableAt_fst
    (mdifferentiableAt_const.sub mdifferentiableAt_snd), mfderiv_fst,
    mfderiv_sub mdifferentiableAt_const mdifferentiableAt_snd,
    mfderiv_snd, mfderiv_const]
  change (v.1, 0 - v.2) = (v.1, -v.2)
  simp
theorem xhD (g₀ : k5) (S : ℝ)
    (z : amy) (hz : z.2 < S) (v : C) :
    g₀.metric.inner (bf4 g₀ S z)
      (mfderiv IC (𝓡 3) (bf4 g₀ S) z v)
      (mfderiv IC (𝓡 3) (bf4 g₀ S) z v) ≤
      (ada 0) z v v := by
  let T : amy → amy := fun w => (w.1, S - w.2)
  have hT : Qt IC IC ∞ T :=
    contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  have heq : bf4 g₀ S =ᶠ[nhds z] blg g₀ ∘ T := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz] with w hw
    exact dUx g₀ S w hw
  have hd := heq.mfderiv_eq (I := IC) (I' := 𝓡 3)
  rw [mfderiv_comp z ((lUo g₀ (T z)).mdifferentiableAt (by simp))
    ((hT z).mdifferentiableAt (by simp))] at hd
  have hdv := congrArg (fun L => L v) hd
  change mfderiv IC (𝓡 3) (bf4 g₀ S) z v =
    mfderiv IC (𝓡 3) (blg g₀) (T z) (mfderiv IC IC T z v) at hdv
  rw [show mfderiv IC IC T z v = (v.1, -v.2) from lUp S z v] at hdv
  rw [hdv, dUx g₀ S z hz]
  have h := xhM g₀ (T z) (sub_pos.mpr hz) (v.1, -v.2)
  convert! h using 1
  change 2 * (1 - (0 : ℝ)) * _ + v.2 * v.2 =
    2 * (1 - (0 : ℝ)) * _ + (-v.2) * (-v.2)
  ring
end PoincareMT.adY
end
section
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.adY
theorem xjH (g₀ : k5) (x : cZ) :
    0 ≤ acJ g₀ ‖x‖ := by
  simpa only [aXq] using
    (aRr g₀).monotone (norm_nonneg x)
theorem pBN (g₀ : k5) {r : ℝ} (hr : 0 < r)
    (x : cZ) :
    x ∈ g₀.metric.ball 0 r ↔ acJ g₀ ‖x‖ < r := by
  change g₀.metric.edist 0 x < ENNReal.ofReal r ↔ _
  rw [cht, ENNReal.ofReal_lt_ofReal_iff hr]
theorem gGN (g₀ : k5)
    {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    g₀.metric.ball 0 r ⊆ Metric.ball 0 (auy g₀ L) := by
  rw [bf2 g₀ hr]
  exact Metric.ball_subset_ball ((fmG g₀).monotone hrL)
theorem lU6 (g₀ : k5) (L : ℝ)
    [Nonempty (azR.{u} g₀ L)] {U : Set cZ}
    (hU : U ⊆ Metric.ball 0 (auy g₀ L)) :
    bcF.{u} g₀ L '' U = asw g₀ L ⁻¹' U := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change asw g₀ L (bcF g₀ L x) ∈ U
    rwa [dUt g₀ L (hU hx)]
  · intro hy
    exact ⟨asw g₀ L y, hy, gGP g₀ L y⟩
theorem xjI (g₀ : k5)
    (L : ℝ) [Nonempty (azR.{u} g₀ L)] {r : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    bcF.{u} g₀ L '' g₀.metric.ball 0 r =
      {y | acJ g₀ ‖asw g₀ L y‖ < r} := by
  rw [lU6 g₀ L (gGN g₀ hr hrL)]
  ext y
  exact pBN g₀ hr _
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem jRV (g₀ : k5) (N : d9 g) :
    g₀.s9.radius + 5 < apN g₀ N.epsilon := by
  have he : N.epsilon < 1 := lt_trans N.aiJ (by norm_num)
  have hi := (one_lt_inv₀ N.epsilon_pos).mpr he
  dsimp [apN, aoH]
  linarith
theorem pBp (g₀ : k5) (N : d9 g) :
    Qj (𝓡 3) (𝓡 3) ∞
      (bcF.{u} g₀ (apN g₀ N.epsilon))
      (g₀.metric.ball 0 (g₀.s9.radius + 5)) :=
  (dEP g₀ _).mono
    (gGN g₀ (by linarith [g₀.s9.radius_pos])
      (jRV g₀ N).le)
theorem pBu (g₀ : k5) (N : d9 g) :
    bcF.{u} g₀ (apN g₀ N.epsilon) ''
      {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal (aoH g₀)} =
      closure (bcF g₀ (apN g₀ N.epsilon) ''
        g₀.metric.ball 0 (aoH g₀)) :=
  xjJ g₀ (pBp g₀ N).continuousOn
theorem pDJ (g₀ : k5) (N : d9 g) :
    closure (bcF.{u} g₀ (apN g₀ N.epsilon) ''
      g₀.metric.ball 0 (aoH g₀)) =
      {y | acJ g₀
        ‖asw g₀ (apN g₀ N.epsilon) y‖ ≤ aoH g₀} := by
  rw [← pBu g₀ N]
  have hU : {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal (aoH g₀)} ⊆
      Metric.ball 0 (auy g₀ (apN g₀ N.epsilon)) := by
    apply Set.Subset.trans _ (gGN g₀
      (by linarith [g₀.s9.radius_pos]) (jRV g₀ N).le)
    intro x hx
    exact lt_of_le_of_lt hx (ENNReal.ofReal_lt_ofReal_iff
      (show 0 < g₀.s9.radius + 5 by linarith [g₀.s9.radius_pos])
        |>.mpr (by dsimp [aoH]; linarith))
  rw [lU6 g₀ _ hU]
  ext y
  change g₀.metric.edist 0 _ ≤ ENNReal.ofReal (aoH g₀) ↔ _
  rw [cht, ENNReal.ofReal_le_ofReal_iff (eb5 g₀).le]
  rfl
theorem xjK (g₀ : k5) (N : d9 g) :
    frontier (bcF.{u} g₀ (apN g₀ N.epsilon) ''
      g₀.metric.ball 0 (aoH g₀)) =
      {y | acJ g₀
        ‖asw g₀ (apN g₀ N.epsilon) y‖ = aoH g₀} := by
  have hsub := gGN g₀ (eb5 g₀)
    (show aoH g₀ ≤ apN g₀ N.epsilon from
      le_add_of_nonneg_right (inv_pos.mpr N.epsilon_pos).le)
  rw [lU6 g₀ _ hsub,
    ← (dUz g₀ _).isOpenMap.preimage_frontier_eq_frontier_preimage
      (dUz g₀ _).continuous,
    lLJ g₀ (eb5 g₀)]
  ext y
  change g₀.metric.edist 0 _ = ENNReal.ofReal (aoH g₀) ↔ _
  rw [cht, ENNReal.ofReal_eq_ofReal_iff
    (xjH g₀ _) (eb5 g₀).le]
  rfl
theorem gGU (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹)
    (y : azR.{u} g₀ (apN g₀ N.epsilon)) :
    (N.dD (aHX g₀ N y)).2 =
      aoH g₀ - acJ g₀
        ‖asw g₀ (apN g₀ N.epsilon) y‖ := by
  unfold aHX
  rw [bPV N _ (iuG g₀ N j8 y)]
  rfl
theorem xjL (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) :
    aC9 g₀ N '' N.region (-N.epsilon⁻¹) 0 =
      {y | aoH g₀ < acJ g₀
        ‖asw g₀ (apN g₀ N.epsilon) y‖} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, jSq g₀ N hx.1]
    exact lt_of_lt_of_le (by linarith [hx.2.2]) (le_max_left _ _)
  · intro hy
    refine ⟨aHX g₀ N y, ?_, fmB g₀ N j8 y⟩
    have hx := dUv g₀ N j8 y
    refine ⟨hx, (N.aa3 _ hx).2.1, ?_⟩
    rw [gGU g₀ N j8]
    exact sub_neg.mpr hy
theorem xjM (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) :
    aC9 g₀ N '' N.lK =
      {y | acJ g₀
        ‖asw g₀ (apN g₀ N.epsilon) y‖ = aoH g₀} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (b2a N).mp hx with ⟨hx, hs⟩
    rw [Set.mem_ofPred_eq, jSq g₀ N hx, hs, sub_zero,
      max_eq_left (eb5 g₀).le]
  · intro hy
    refine ⟨aHX g₀ N y, ?_, fmB g₀ N j8 y⟩
    apply (b2a N).mpr
    refine ⟨dUv g₀ N j8 y, ?_⟩
    rw [gGU g₀ N j8, hy, sub_self]
theorem xeV (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) :
    aC9 g₀ N '' N.lK =
      frontier (bcF g₀ (apN g₀ N.epsilon) ''
        g₀.metric.ball 0 (aoH g₀)) := by
  rw [xjM g₀ N j8, xjK g₀ N]
theorem pBq (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) :
    (closure (bcF g₀ (apN g₀ N.epsilon) ''
      g₀.metric.ball 0 (aoH g₀)))ᶜ =
      aC9 g₀ N '' N.region (-N.epsilon⁻¹) 0 := by
  rw [pDJ g₀ N, xjL g₀ N j8]
  ext y
  change (¬ acJ g₀
    ‖asw g₀ (apN g₀ N.epsilon) y‖ ≤ aoH g₀) ↔ _
  simp only [Set.mem_ofPred_eq]
  exact not_le
theorem xeU (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) :
    (aC9 g₀ N '' N.region (-N.epsilon⁻¹) 0) ∪
      closure (bcF g₀ (apN g₀ N.epsilon) ''
        g₀.metric.ball 0 (aoH g₀)) = Set.univ := by
  rw [← pBq g₀ N j8]
  exact Set.compl_union_self _
theorem xeW (g₀ : k5) (N : d9 g) :
    aC9 g₀ N '' N.region 0 N.epsilon⁻¹ ⊆
      closure (bcF g₀ (apN g₀ N.epsilon) ''
        g₀.metric.ball 0 (aoH g₀)) := by
  rw [pDJ g₀ N]
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq, jSq g₀ N hx.1]
  exact max_le (by linarith [hx.2.1]) (eb5 g₀).le
theorem xeX (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) :
    ∃ b : ℝ, 0 < b ∧ b < N.epsilon⁻¹ ∧
      ∀ x ∈ N.carrier, b ≤ (N.dD x).2 →
        aC9 g₀ N x = chF g₀ (cCd g₀ N) :=
  ⟨aoH g₀, eb5 g₀, j8,
    fun _ hx hs => pCF g₀ N hx hs⟩
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem pvr (i : Fin 2) :
    Jc ℝ ∞ (cBX i) := by
  have hd : Jc ℝ ∞ bTR := by
    change ContDiff ℝ ∞ (fun x : E3 => 4 + EuclideanSpace.proj 0 x ^ 2 +
      EuclideanSpace.proj 1 x ^ 2)
    fun_prop
  exact (contDiff_const.mul
    (EuclideanSpace.proj i.castSucc : E3 →L[ℝ] ℝ).contDiff).div hd
    (fun x => (fl2 x).ne')
theorem lPh (x u v w : E3) :
    fderiv ℝ (fun y => dc3 y u v) x w =
      WithLp.toLp 2
        ![fderiv ℝ (cBX 0) x w *
            (u 0 * v 0 - u 1 * v 1) +
            fderiv ℝ (cBX 1) x w *
              (u 1 * v 0 + u 0 * v 1),
          fderiv ℝ (cBX 1) x w *
            (u 1 * v 1 - u 0 * v 0) +
            fderiv ℝ (cBX 0) x w *
              (u 0 * v 1 + u 1 * v 0), 0] := by
  let V0 : E3 := WithLp.toLp 2 ![u 0 * v 0 - u 1 * v 1,
    u 0 * v 1 + u 1 * v 0, 0]
  let V1 : E3 := WithLp.toLp 2 ![u 1 * v 0 + u 0 * v 1,
    u 1 * v 1 - u 0 * v 0, 0]
  have heq : (fun y => dc3 y u v) =
      (fun y => cBX 0 y • V0 +
        cBX 1 y • V1) := by
    funext y
    ext i
    fin_cases i <;> simp [dc3, V0, V1]
    ring
  have h0 := ((pvr 0).differentiable
    (by simp) x).hasFDerivAt.smul_const V0
  have h1 := ((pvr 1).differentiable
    (by simp) x).hasFDerivAt.smul_const V1
  have h := h0.add h1
  change HasFDerivAt (fun y => cBX 0 y • V0 +
    cBX 1 y • V1) _ x at h
  rw [heq, h.fderiv]
  ext i
  fin_cases i <;> simp [V0, V1]
  ring
theorem lPi {b : ℝ} (hb : 0 < b)
    (D : aO (dEl b hb)) (x u v w : E3) :
    D.curvature x u v w =
      fderiv ℝ (fun y => dc3 y v w) x u -
        fderiv ℝ (fun y => dc3 y u w) x v := by
  rw [D.bZJ]
  simp only [wVb hb D]
  rw [wU9 x u v w]
  abel
theorem wVY {b : ℝ} (hb : 0 < b)
    (D : aO (dEl b hb)) (x u v : E3) :
    (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) (D.curvature x (EuclideanSpace.single 0 1) u v) =
      cno x * u 1 * v 1 := by
  rw [lPi hb D]
  simp only [lPh,
    pvp]
  have hne := (fl2 x).ne'
  simp [cno]
  field_simp
  simp only [bTR]
  ring
theorem wVZ {b : ℝ} (hb : 0 < b)
    (D : aO (dEl b hb)) (x u v : E3) :
    (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) (D.curvature x (EuclideanSpace.single 1 1) u v) =
      cno x * u 0 * v 0 := by
  rw [lPi hb D]
  simp only [lPh,
    pvp]
  have hne := (fl2 x).ne'
  simp [cno]
  field_simp
  simp only [bTR]
  ring
theorem wV0 {b : ℝ} (hb : 0 < b)
    (D : aO (dEl b hb)) (x u v : E3) :
    (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) (D.curvature x (EuclideanSpace.single 2 1) u v) = 0 := by
  rw [lPi hb D]
  simp [lPh]
theorem prM {b : ℝ} (hb : 0 < b)
    (D : aO (dEl b hb)) (x u v : E3) :
    D.e4 x u v = cno x * (u 0 * v 0 + u 1 * v 1) := by
  let K : E3 → E3 := fun a => D.curvature x a u v
  have hr : D.e4 x u v = ∑ i : Fin 3,
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr
        (K ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) i := by
    convert! PoincareMT.Proofs.M03.cPb D x u v
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis using 1
  rw [hr]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change (∑ i : Fin 3, (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)
    (D.curvature x (EuclideanSpace.single i 1) u v)) = _
  rw [Fin.sum_univ_three]
  rw [wVY hb D,
    wVZ hb D,
    wV0 hb D]
  ring
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped ContDiff
open Poincare.Analysis.Calculus
namespace PoincareMT.aF4
variable {E : Type*} [Qe E] [Jb ℝ E]
  [FiniteDimensional ℝ E]
theorem wUH
    {F : Type*} [Qe F] [Qn ℝ F]
    (n : ℕ) {a K : ℝ} (ha : 0 < a) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : F → E →L[ℝ] E →L[ℝ] ℝ) (x : F),
      Qi ℝ ∞ A x →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j A x‖ ≤ K) →
      (∀ v, a * ‖v‖ ^ 2 ≤ A x v v) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => (A y).inverse) x‖ ≤ C := by
  have hj := hhX (E := E) ha K n
  choose B hB using fun j : Fin (n + 1) => hj j.val (by omega)
  obtain ⟨B0, hB0⟩ := Finite.exists_le B
  let B1 := max 1 B0
  have hB1 : 0 ≤ B1 := zero_le_one.trans (le_max_left _ _)
  refine ⟨max 1 (n.factorial * B1 * K ^ n), le_max_left _ _, ?_⟩
  intro A x hA qO hell j hjn
  have hx : ‖A x‖ ≤ K ∧ ∀ v, a * ‖v‖ ^ 2 ≤ A x v v :=
    ⟨by simpa only [norm_iteratedFDeriv_zero] using qO 0 (Nat.zero_le n), hell⟩
  have hinv : Qi ℝ ∞
      (ContinuousLinearMap.inverse : (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) →L[ℝ] E)
      (A x) := (bu6 ha hell).contDiffAt_map_inverse
  have hb := Poincare.Analysis.Calculus.cyN hA hinv j
    (A := B1) (B := K) (fun l hl => ?_)
    (fun l hl hlj => (qO l (hlj.trans hjn)).trans (le_self_pow₀ hK (by omega)))
  · change ‖iteratedFDeriv ℝ j (ContinuousLinearMap.inverse ∘ A) x‖ ≤ _
    refine hb.trans ((le_trans ?_ (le_max_right _ _)))
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hjn) hB1)
      (pow_le_pow_right₀ hK hjn) (pow_nonneg (zero_le_one.trans hK) _) (by positivity)
  · let li : Fin (n + 1) := ⟨l, by omega⟩
    exact (hB li () (A x) hx).trans ((hB0 li).trans (le_max_right _ _))
private noncomputable def wUI :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  let d4a :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toLinearIsometry.toContinuousLinearMap
  let C := ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ)
    (E →L[ℝ] E →L[ℝ] ℝ) flipL
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + d4a.comp C - C.comp d4a)
private noncomputable def wUJ :
    ((E →L[ℝ] ℝ) →L[ℝ] E) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E)).comp
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E)
theorem wON (n : ℕ) {a K : ℝ}
    (ha : 0 < a) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E),
      Qi ℝ ∞ A x →
      (∀ j ≤ n + 1, ‖iteratedFDeriv ℝ j A x‖ ≤ K) →
      (∀ v, a * ‖v‖ ^ 2 ≤ A x v v) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (abq.aaZ A) x‖ ≤ C := by
  obtain ⟨B, hB, hBb⟩ := wUH (E := E) (F := E) n ha hK
  let op := wUI (E := E)
  let pair := wUJ (E := E)
  let D := ‖op‖ * K
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg op) (zero_le_one.trans hK)
  refine ⟨max 1 (‖pair‖ * 2 ^ n * B * D), le_max_left _ _, ?_⟩
  intro A x hA qO hell j hj
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ A) x := hA.fderiv_right (by simp)
  have wUK : Qi ℝ ∞ (fun y => op (fderiv ℝ A y)) x :=
    op.contDiff.contDiffAt.comp x hd
  have hinv : Qi ℝ ∞ (fun y => (A y).inverse) x :=
    (bu6 ha hell).contDiffAt_map_inverse.comp x hA
  have wUL (l : ℕ) (hl : l ≤ j) :
      ‖iteratedFDeriv ℝ l (fun y => op (fderiv ℝ A y)) x‖ ≤ D := by
    have h := op.norm_iteratedFDeriv_comp_left hd (by exact_mod_cast le_top : (l : ℕ∞ω) ≤ ∞)
    rw [norm_iteratedFDeriv_fderiv] at h
    exact h.trans (mul_le_mul_of_nonneg_left (qO (l + 1) (by omega)) (norm_nonneg op))
  have hb := fVJ pair hinv wUK j
    (zero_le_one.trans hB)
    (fun l hl => hBb A x hA (fun k hk => qO k (by omega)) hell l (hl.trans hj)) wUL
  have heq : abq.aaZ A =
      (fun y => pair (A y).inverse (op (fderiv ℝ A y))) := rfl
  rw [heq]
  refine hb.trans ((le_trans ?_ (le_max_right _ _)))
  gcongr
  norm_num
end PoincareMT.aF4
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (lzR)
end PoincareMT.Proofs.M03
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (o5h)
end PoincareMT.Proofs.M03
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [T3Space M] [Qm M] [Qz M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
theorem bPX (p : (aza R).point) :
    p.1 ∈ I.domain := p.2.property ▸ p.2.val.1.property
theorem ebq (t : I.domain)
    (x : ((aza R).slice t.val).carrier) :
    R.product.ag2 t x.val.2 = x := by
  apply Subtype.ext
  rw [R.product.b1d]
  exact Prod.ext (Subtype.ext x.property.symm) rfl
theorem lM3 (t : I.domain)
    (x : ((aza R).slice t.val).carrier) :
    (R.product.ag2 t).symm x = x.val.2 := by
  apply (R.product.ag2 t).injective
  exact (R.product.ag2 t).apply_symm_apply x |>.trans
    (ebq R t x).symm
theorem wN8 {p q : (aza R).point}
    (ht : p.1 = q.1)
    (hx : bwa R p = bwa R q) : p = q := by
  apply (iq8 R.product).injective
  exact Prod.ext (Subtype.ext (p.2.property.trans (ht.trans q.2.property.symm))) hx
variable (C : ∀ t : I.domain,
  aI5 (F.metric t.val) (R.product.slices t.val).abN
    (R.product.ag2 t) 1)
include C
theorem lMV (p : (aza R).point) :
    (aza R).scalar p =
      (F.connection p.1).aF (bwa R p) := by
  let t : I.domain := ⟨p.1, bPX R p⟩
  have h := (C t).scalar_eq (F.connection p.1)
    (R.aIM.at1 p.1) p.2.val.2
  rw [ebq R t p.2, div_one] at h
  exact h
theorem wOe (p : (aza R).point) :
    (aza R).aPX p =
      (F.connection p.1).iQ (bwa R p) := by
  let t : I.domain := ⟨p.1, bPX R p⟩
  have h := (C t).bEU (F.connection p.1)
    (R.aIM.at1 p.1) p.2.val.2
  rw [ebq R t p.2, div_one] at h
  exact h
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {I : mO} {F : bY n M I.domain}
  (R : asF F.metric I)
  (asq : a0G R.aIM)
set_option backward.isDefEq.respectTransparency false in
theorem w1j {T a b : ℝ}
    {x y : (aY6 R asq).Point}
    (p : zH (aY6 R asq) T a b x y)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    jV (bld R.product ∘ p.curve) s =
      mfderiv (gI n) (𝓡 n) (bld R.product)
        (p.curve s) (p.zP s).val := by
  have hreg := (p.a2Y.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
    (by norm_num)
  have hd := mfderiv_comp s
    (fV9 R.product |>.mdifferentiableAt (by simp)) hreg
  have hv := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hd
  change jV (bld R.product ∘ p.curve) s =
    mfderiv (gI n) (𝓡 n) (bld R.product) (p.curve s)
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) p.curve s 1) at hv
  rw [p.a5B s hs, map_add, map_neg] at hv
  have hzero : mfderiv (gI n) (𝓡 n) (bld R.product)
      (p.curve s) ((aY6 R asq).e9.ajt (p.curve s)) = 0 :=
    w1k R.product (p.curve s)
  rw [hzero, neg_zero, zero_add] at hv
  exact hv
theorem w1l {T a b : ℝ}
    {x y : (aY6 R asq).Point}
    (p : zH (aY6 R asq) T a b x y)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    aBX F T (bld R.product ∘ p.curve) s =
      a0I (aY6 R asq) p s := by
  have htime : (p.curve s).1.val = T - s := p.ay6 s (Ioo_subset_Icc_self hs)
  have hscalar := jQE R F.connection (p.curve s).1 (p.curve s).2
  rw [R.product.bIM, htime] at hscalar
  have d7 := w1m R.product (p.curve s)
    (p.zP s) (p.zP s)
  rw [htime] at d7
  change Real.sqrt s * ((F.connection (T - s)).aF
    (bld R.product (p.curve s)) +
      (F.metric (T - s)).inner (bld R.product (p.curve s))
        (jV (bld R.product ∘ p.curve) s)
        (jV (bld R.product ∘ p.curve) s)) = _
  rw [w1j R asq p hs, d7,
    fWa, hscalar]
  rfl
noncomputable def w1n {T a b : ℝ} (hT : T ∈ I.domain)
    {x y : (aY6 R asq).Point}
    (p : zH (aY6 R asq) T a b x y) :
    adA F T a b where
  curve := bld R.product ∘ p.curve
  nonnegative := p.akW
  ordered := p.ad4
  bhj := hT
  agF := by
    intro s hs
    exact (p.ay6 s hs) ▸ (p.curve s).1.property
  continuous := (fV9 R.product).continuous.comp_continuousOn
    p.bqM
  regular := ((fV9 R.product).of_le (by simp)).comp_contMDiffOn
    p.a2Y
  a1G := p.a7U.congr_uIoo (by
    rw [uIoo_of_le p.ad4.le]
    intro s hs
    exact (w1l R asq p hs).symm)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped ENNReal
universe u
namespace PoincareMT
theorem yJo : fM6.{u} := by
  classical
  refine ⟨?_⟩
  intro g₀ K
  obtain ⟨c, hc, aix⟩ := ahq.yJp.{u} g₀
  obtain ⟨d, hd, hdK, atI⟩ := aix K
  refine ⟨d, hd, hdK, ?_, ?_⟩
  · intro F C aPF bsQ hdelta
    have ad5 := atI
    rw [← aPF, ← bsQ] at ad5
    have jGS : ∀ (T : ℝ) (hT : T ∈ F.lG),
        ∀ [Nonempty (F.slice T).carrier],
          ∃ D : iAY F T hT,
            D.loss = if (F.event T hT).w6 = 0 then 0 else
              ENNReal.ofReal (c * (F.parameters.h T ^ 3 / F.parameters.delta T)) := by
      intro T hT hNonempty
      have hbound := ad5 F.parameters F.slice F.metric T (F.event T hT) (hdelta T hT)
      exact ahq.yJq F T hT c hc
        (fun t ht => C.amQ t (ahq.dpI F T hT ht))
        (C.gEx T hT) hbound.1 hbound.2
    let D : ∀ (T : ℝ) (hT : T ∈ F.lG),
        ∀ [Nonempty (F.slice T).carrier], iAY F T hT :=
      fun T hT _hNonempty => (jGS T hT).choose
    have hD (T : ℝ) (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] :
        (D T hT).loss = if (F.event T hT).w6 = 0 then 0 else
          ENNReal.ofReal (c * (F.parameters.h T ^ 3 / F.parameters.delta T)) :=
      (jGS T hT).choose_spec
    refine ⟨{
      l81 := ahq.jNp F
      fZ8 := D
      yhP := ahq.yJr F
      jYm := fun a b ha hb hab =>
        ahq.yJs F D ha hb hab
          (fun t ht => C.amQ t (F.aJc.out ha hb ht))
      l82 := c
      yhQ := hc
      l83 := ?_
      l84 := ?_ }⟩
    · intro H hH
      have hhH := F.parameters.h_pos H hH
      refine ⟨c * (F.parameters.h H ^ 3 / d),
        mul_pos hc (div_pos (pow_pos hhH 3) hd), ?_⟩
      intro T hT hTI hNonempty hcap
      rw [hD, if_neg (Nat.ne_of_gt hcap)]
      refine ⟨ENNReal.ofReal_le_ofReal ?_, le_rfl⟩
      have hh := F.parameters.jMW hTI.1 hH hTI.2
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact div_le_div₀ (pow_nonneg (hhH.le.trans hh) 3)
        (pow_le_pow_left₀ hhH.le hh 3) (F.parameters.avI T hTI.1) (hdelta T hT)
    · intro H hH
      obtain ⟨n, hn⟩ := ahq.p6V
        c d H (m7 (F.metric 0) univ) (F.parameters.h H)
        hc hd (ahq.jNp F) (F.parameters.h_pos H hH)
      refine ⟨n, ?_⟩
      intro S hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact Nat.zero_le _
      let b := S.max' hne
      have hbS : b ∈ S := S.max'_mem hne
      have hbT := (hS hbS).1.1
      have hbH : b ≤ H := (hS hbS).1.2.2
      have hb : b ∈ F.vO := F.aiI hbT
      apply hn F b hb hbH
      · intro t ht
        exact C.amQ t (ahq.gLj F hb ht)
      · intro T hT _hTI hNonempty hzero
        obtain ⟨x, hx, _hvol⟩ := C.gEx T hT hzero
        exact ⟨x, hx⟩
      · exact le_rfl
      · intro T hT
        exact ⟨hdelta T hT.1, F.parameters.jMW hT.2.1 hH (hT.2.2.trans hbH)⟩
      · intro T hT _hTI hNonempty
        exact (ad5 F.parameters F.slice F.metric T (F.event T hT) (hdelta T hT)).2
      · intro T hTS
        exact ⟨(hS hTS).1.1, (hS hTS).1.2.1, S.le_max' T hTS⟩
  · intro B V₀ hMin _hB hV₀ eTt
    obtain ⟨n, hn⟩ := ahq.p6V c d B V₀ hMin hc hd hV₀ eTt
    refine ⟨n, ?_⟩
    intro F O aPF bsQ hHB C hvol jg S hS
    have ad5 := atI
    rw [← aPF, ← bsQ] at ad5
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact Nat.zero_le _
    let b := S.max' hne
    have hbS : b ∈ S := S.max'_mem hne
    have hbT := (hS hbS).1
    have hbO : b ∈ Ico 0 O.H := (hS hbS).2
    have hb : b ∈ F.vO := F.aiI hbT
    have hprefix : Icc 0 b ⊆ abg O :=
      fun t ht => ⟨ht.1, ht.2.trans_lt hbO.2⟩
    apply hn F b hb (hbO.2.le.trans hHB)
    · exact fun t ht => C.amQ t (hprefix ht)
    · intro T hT _hTI hNonempty hzero
      obtain ⟨x, hx, _hpositive⟩ := C.gEx T hT hzero
      exact ⟨x, hx⟩
    · exact hvol
    · exact fun T hT => jg T ⟨hT.1, hprefix hT.2⟩
    · intro T hT hTI hNonempty
      exact (ad5 F.parameters F.slice F.metric T (F.event T hT)
        (jg T ⟨hT, hprefix hTI⟩).1).2
    · intro T hTS
      exact ⟨(hS hTS).1, (hS hTS).2.1, S.le_max' T hTS⟩
end PoincareMT
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace PoincareMT.aRH
open PoincareMT.ah8
variable {P : Type*} [Qe P] [Qn ℝ P]
variable {E : Type*} [Qe E] [Qn ℝ E]
def cOJ (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (x : E) : Prop :=
  ∀ X V W : E, fderiv ℝ G x X V W = G x (Γ x X V) W + G x V (Γ x X W)
theorem enK {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {u V W : P → E} {p : P} (lV : cOJ G Γ (u p))
    (hG : Qc ℝ G (u p)) (hu : Qc ℝ u p)
    (hV : Qc ℝ V p) (hW : Qc ℝ W p) (d : P) :
    fderiv ℝ (fun q => G (u q) (V q) (W q)) p d
      = G (u p) (aco Γ u V d p) (W p) + G (u p) (V p) (aco Γ u W d p) := by
  have hGu : Qw (fun q => G (u q)) ((fderiv ℝ G (u p)).comp (fderiv ℝ u p)) p := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp (x := p) (g := G) (f := u) hG.hasFDerivAt hu.hasFDerivAt
  have hA := hGu.clm_apply hV.hasFDerivAt
  have hB := hA.clm_apply hW.hasFDerivAt
  rw [hB.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.flip_apply]
  rw [bp4, bp4]
  rw [lV (fderiv ℝ u p d) (V p) (W p)]
  simp only [map_add, ContinuousLinearMap.add_apply]
  ring
theorem kVb {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u V W : P → E} {p : P}
    (hG : Qc ℝ G (u p)) (hu : Qc ℝ u p)
    (hV : Qc ℝ V p) (hW : Qc ℝ W p) :
    Qc ℝ (fun q => G (u q) (V q) (W q)) p := by
  have hGu : Qw (fun q => G (u q)) ((fderiv ℝ G (u p)).comp (fderiv ℝ u p)) p := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp (x := p) (g := G) (f := u) hG.hasFDerivAt hu.hasFDerivAt
  exact ((hGu.clm_apply hV.hasFDerivAt).clm_apply hW.hasFDerivAt).differentiableAt
theorem ocf {A : P → ℝ} {p : P} (hA : Qi ℝ 2 A p) (d : P) :
    fderiv ℝ (fun q => fderiv ℝ A q d) p = (fderiv ℝ (fderiv ℝ A) p).flip d := by
  have h21 : ((1 : ℕ∞ω) + 1 : ℕ∞ω) ≤ 2 := by norm_num
  have twX : Qw (fderiv ℝ A) (fderiv ℝ (fderiv ℝ A) p) p :=
    ((hA.fderiv_right h21).differentiableAt (by norm_num)).hasFDerivAt
  have h : Qw (fun q => fderiv ℝ A q d) ((fderiv ℝ (fderiv ℝ A) p).flip d) p := by
    simpa using twX.clm_apply (hasFDerivAt_const d p)
  exact h.fderiv
theorem twY
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {u V W : P → E} {p : P}
    (lV : ∀ᶠ x in 𝓝 (u p), cOJ G Γ x)
    (hG : Qi ℝ 2 G (u p)) (hu : Qi ℝ 2 u p)
    (hV : Qi ℝ 2 V p) (hW : Qi ℝ 2 W p)
    (hΓ : Qc ℝ Γ (u p)) (d₁ d₂ : P) :
    G (u p) (aWd Γ (u p) (fderiv ℝ u p d₁) (fderiv ℝ u p d₂) (V p)) (W p)
      + G (u p) (V p)
          (aWd Γ (u p) (fderiv ℝ u p d₁) (fderiv ℝ u p d₂) (W p)) = 0 := by
  have jn5 : ∀ᶠ q in 𝓝 p, Qc ℝ G (u q) := by
    have h : ∀ᶠ x in 𝓝 (u p), Qc ℝ G x := by
      filter_upwards [hG.eventually (by simp)] with x hx
      exact hx.differentiableAt (by norm_num)
    exact hu.continuousAt.eventually h
  have kVc : ∀ᶠ q in 𝓝 p, cOJ G Γ (u q) := hu.continuousAt.eventually lV
  have kVd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 u q := hu.eventually (by simp)
  have twZ : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 V q := hV.eventually (by simp)
  have tw0 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 W q := hW.eventually (by simp)
  set A : P → ℝ := fun q => G (u q) (V q) (W q) with hA
  have hME : Qi ℝ 2 (fun q => G (u q)) p := hG.comp p hu
  have hA2 : Qi ℝ 2 A p := (hME.clm_apply hV).clm_apply hW
  have fO : ∀ d : P, (fun q => fderiv ℝ A q d) =ᶠ[𝓝 p]
      (fun q => G (u q) (aco Γ u V d q) (W q)
        + G (u q) (V q) (aco Γ u W d q)) := by
    intro d
    filter_upwards [jn5, kVd, twZ, tw0, kVc] with q hGq huq hVq hWq hcq
    exact enK hcq hGq (huq.differentiableAt (by norm_num))
      (hVq.differentiableAt (by norm_num)) (hWq.differentiableAt (by norm_num)) d
  have hcov : ∀ (X : P → E) (_ : Qi ℝ 2 X p) (d : P),
      Qc ℝ (aco Γ u X d) p := by
    intro X hX d
    have h1 : Qc ℝ (fun q => fderiv ℝ X q d) p := by
      have : Qi ℝ 1 (fun q => fderiv ℝ X q d) p :=
        (hX.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact this.differentiableAt (by norm_num)
    have h2 : Qc ℝ (fun q => Γ (u q)) p := by
      have h : Qw (fun q => Γ (u q)) ((fderiv ℝ Γ (u p)).comp (fderiv ℝ u p)) p := by
        simpa [Function.comp_def] using
          HasFDerivAt.comp (x := p) (g := Γ) (f := u) hΓ.hasFDerivAt
            (hu.differentiableAt (by norm_num)).hasFDerivAt
      exact h.differentiableAt
    have h3 : Qc ℝ (fun q => fderiv ℝ u q d) p := by
      have : Qi ℝ 1 (fun q => fderiv ℝ u q d) p :=
        (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact this.differentiableAt (by norm_num)
    have h4 : DifferentiableAt ℝ X p := hX.differentiableAt (by norm_num)
    have hfun : aco Γ u X d =
        (fun q => fderiv ℝ X q d) +
          fun q => Γ (u q) (fderiv ℝ u q d) (X q) := by
      funext q
      rfl
    rw [hfun]
    exact h1.add ((h2.clm_apply h3).clm_apply h4)
  have kJ : ∀ d d' : P, fderiv ℝ (fun q => fderiv ℝ A q d) p d'
      = G (u p) (aco Γ u (aco Γ u V d) d' p) (W p)
        + G (u p) (aco Γ u V d p) (aco Γ u W d' p)
        + (G (u p) (aco Γ u V d' p) (aco Γ u W d p)
          + G (u p) (V p) (aco Γ u (aco Γ u W d) d' p)) := by
    intro d d'
    have hDV := hcov V hV d
    have hDW := hcov W hW d
    have hGp : Qc ℝ G (u p) := jn5.self_of_nhds
    have hup : DifferentiableAt ℝ u p := hu.differentiableAt (by norm_num)
    have hVp : DifferentiableAt ℝ V p := hV.differentiableAt (by norm_num)
    have hWp : DifferentiableAt ℝ W p := hW.differentiableAt (by norm_num)
    have hsum : Qw (fun q => G (u q) (aco Γ u V d q) (W q)
          + G (u q) (V q) (aco Γ u W d q))
        (fderiv ℝ (fun q => G (u q) (aco Γ u V d q) (W q)) p
          + fderiv ℝ (fun q => G (u q) (V q) (aco Γ u W d q)) p) p :=
      (kVb hGp hup hDV hWp).hasFDerivAt.add
        (kVb hGp hup hVp hDW).hasFDerivAt
    rw [Filter.EventuallyEq.fderiv_eq (fO d), hsum.fderiv]
    simp only [ContinuousLinearMap.add_apply]
    rw [enK lV.self_of_nhds hGp hup hDV hWp d',
      enK lV.self_of_nhds hGp hup hVp hDW d']
  have hswap : fderiv ℝ (fun q => fderiv ℝ A q d₂) p d₁
      = fderiv ℝ (fun q => fderiv ℝ A q d₁) p d₂ := by
    rw [ocf hA2 d₂, ocf hA2 d₁]
    simp only [ContinuousLinearMap.flip_apply]
    exact (hA2.isSymmSndFDerivAt (by simp)).eq d₁ d₂
  have h₁ := kJ d₂ d₁
  have h₂ := kJ d₁ d₂
  rw [h₁, h₂] at hswap
  have hcV := fEj hu hV hΓ d₁ d₂
  have hcW := fEj hu hW hΓ d₁ d₂
  have hRV : aWd Γ (u p) (fderiv ℝ u p d₁) (fderiv ℝ u p d₂) (V p)
      = aco Γ u (aco Γ u V d₂) d₁ p
        - aco Γ u (aco Γ u V d₁) d₂ p := hcV.symm
  have hRW : aWd Γ (u p) (fderiv ℝ u p d₁) (fderiv ℝ u p d₂) (W p)
      = aco Γ u (aco Γ u W d₂) d₁ p
        - aco Γ u (aco Γ u W d₁) d₂ p := hcW.symm
  rw [hRV, hRW]
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  linarith [hswap]
def a6t (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : P → E) (dt : P) : P → ℝ :=
  fun p => (1 / 2 : ℝ) * G (u p) (fderiv ℝ u p dt) (fderiv ℝ u p dt)
theorem tw1 {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (bK2 : ∀ x X Y, G x X Y = G x Y X) {u : P → E} {p : P}
    (lV : cOJ G Γ (u p))
    (bHS : ∀ x X Y, Γ x X Y = Γ x Y X)
    (hG : Qc ℝ G (u p)) (hu : Qi ℝ 2 u p) (ds dt : P) :
    fderiv ℝ (a6t G u dt) p ds
      = G (u p) (aco Γ u (fun r => fderiv ℝ u r ds) dt p) (fderiv ℝ u p dt) := by
  have hup : DifferentiableAt ℝ u p := hu.differentiableAt (by norm_num)
  have hX : Qc ℝ (fun q => fderiv ℝ u q dt) p := by
    have : Qi ℝ 1 (fun q => fderiv ℝ u q dt) p :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact this.differentiableAt (by norm_num)
  have hdiff : Qc ℝ
      (fun q => G (u q) (fderiv ℝ u q dt) (fderiv ℝ u q dt)) p :=
    kVb hG hup hX hX
  have hbase := enK lV hG hup hX hX ds
  have hsymm : aco Γ u (fun r => fderiv ℝ u r dt) ds p
      = aco Γ u (fun r => fderiv ℝ u r ds) dt p :=
    d3N hu (fun X Y => bHS (u p) X Y) ds dt
  have hED : a6t G u dt
      = fun q => (1 / 2 : ℝ) * G (u q) (fderiv ℝ u q dt) (fderiv ℝ u q dt) := rfl
  rw [hED, fderiv_const_mul hdiff, ContinuousLinearMap.smul_apply, smul_eq_mul, hbase, hsymm]
  rw [bK2 (u p) (fderiv ℝ u p dt) (aco Γ u (fun r => fderiv ℝ u r ds) dt p)]
  ring
theorem twV
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    (bK2 : ∀ x X Y, G x X Y = G x Y X) {u : P → E} {p : P} {ds dt : P}
    (lV : ∀ᶠ x in 𝓝 (u p), cOJ G Γ x)
    (bHS : ∀ x X Y, Γ x X Y = Γ x Y X)
    (hG : Qi ℝ 2 G (u p)) (hu : Qi ℝ 3 u p)
    (hΓ : Qc ℝ Γ (u p))
    (ow : aco Γ u (fun r => fderiv ℝ u r dt) dt p = 0) :
    fderiv ℝ (fun q => fderiv ℝ (a6t G u dt) q ds) p ds
      = fderiv ℝ (fun q => G (u q)
            (aco Γ u (fun r => fderiv ℝ u r ds) ds q) (fderiv ℝ u q dt)) p dt
        + G (u p) (aco Γ u (fun r => fderiv ℝ u r ds) dt p)
            (aco Γ u (fun r => fderiv ℝ u r ds) dt p)
        - G (u p) (aWd Γ (u p) (fderiv ℝ u p ds) (fderiv ℝ u p dt)
            (fderiv ℝ u p dt)) (fderiv ℝ u p ds) := by
  have hu2 : ContDiffAt ℝ 2 u p := hu.of_le (by norm_num)
  have hup : DifferentiableAt ℝ u p := hu.differentiableAt (by norm_num)
  have hGp : DifferentiableAt ℝ G (u p) := hG.differentiableAt (by norm_num)
  set X : P → E := fun r => fderiv ℝ u r dt with aeZZ
  set Y : P → E := fun r => fderiv ℝ u r ds with aeZ0
  have hX2 : Qi ℝ 2 X p :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hY2 : Qi ℝ 2 Y p :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hXp : DifferentiableAt ℝ X p := hX2.differentiableAt (by norm_num)
  have hcov : ∀ (Z : P → E) (_ : Qi ℝ 2 Z p) (d : P),
      Qc ℝ (aco Γ u Z d) p := by
    intro Z hZ d
    have h1 : Qc ℝ (fun q => fderiv ℝ Z q d) p := by
      have : Qi ℝ 1 (fun q => fderiv ℝ Z q d) p :=
        (hZ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact this.differentiableAt (by norm_num)
    have h2 : Qc ℝ (fun q => Γ (u q)) p := by
      have h : Qw (fun q => Γ (u q)) ((fderiv ℝ Γ (u p)).comp (fderiv ℝ u p)) p := by
        simpa [Function.comp_def] using
          HasFDerivAt.comp (x := p) (g := Γ) (f := u) hΓ.hasFDerivAt hup.hasFDerivAt
      exact h.differentiableAt
    have h3 : Qc ℝ (fun q => fderiv ℝ u q d) p := by
      have : Qi ℝ 1 (fun q => fderiv ℝ u q d) p :=
        (hu2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact this.differentiableAt (by norm_num)
    have h4 : DifferentiableAt ℝ Z p := hZ.differentiableAt (by norm_num)
    have hfun : aco Γ u Z d =
        (fun q => fderiv ℝ Z q d) +
          fun q => Γ (u q) (fderiv ℝ u q d) (Z q) := by
      funext q
      rfl
    rw [hfun]
    exact h1.add ((h2.clm_apply h3).clm_apply h4)
  have jn5 : ∀ᶠ q in 𝓝 p, Qc ℝ G (u q) := by
    have h : ∀ᶠ x in 𝓝 (u p), Qc ℝ G x := by
      filter_upwards [hG.eventually (by simp)] with x hx
      exact hx.differentiableAt (by norm_num)
    exact hu.continuousAt.eventually h
  have kVd : ∀ᶠ q in 𝓝 p, Qi ℝ 2 u q := by
    filter_upwards [hu.eventually (by simp)] with q hq
    exact hq.of_le (by norm_num)
  have kVc : ∀ᶠ q in 𝓝 p, cOJ G Γ (u q) := hu.continuousAt.eventually lV
  have fO : (fun q => fderiv ℝ (a6t G u dt) q ds)
      =ᶠ[𝓝 p] fun q => G (u q) (aco Γ u Y dt q) (X q) := by
    filter_upwards [jn5, kVd, kVc] with q hGq huq hcq
    exact tw1 bK2 hcq bHS hGq huq ds dt
  rw [Filter.EventuallyEq.fderiv_eq fO]
  have hDY : Qc ℝ (aco Γ u Y dt) p := hcov Y hY2 dt
  rw [enK lV.self_of_nhds hGp hup hDY hXp ds]
  have hsymm : aco Γ u X ds p = aco Γ u Y dt p :=
    d3N hu2 (fun A B => bHS (u p) A B) ds dt
  rw [hsymm]
  have hcomm := fEj hu2 hY2 hΓ ds dt
  have tw2 : aco Γ u (aco Γ u Y dt) ds p
      = aco Γ u (aco Γ u Y ds) dt p
        + aWd Γ (u p) (fderiv ℝ u p ds) (fderiv ℝ u p dt) (Y p) := by
    rw [← hcomm]; abel
  rw [tw2, map_add, ContinuousLinearMap.add_apply]
  have hDZ : Qc ℝ (aco Γ u Y ds) p := hcov Y hY2 ds
  have eKQ := enK lV.self_of_nhds hGp hup hDZ hXp dt
  rw [ow] at eKQ
  simp only [map_zero, add_zero] at eKQ
  rw [eKQ]
  have hanti := twY (V := Y) (W := X)
    lV hG hu2 hY2 hX2 hΓ ds dt
  have hYp : Y p = fderiv ℝ u p ds := rfl
  have tw3 : X p = fderiv ℝ u p dt := rfl
  rw [hYp, tw3] at hanti
  have tw4 : G (u p) (fderiv ℝ u p ds)
      (aWd Γ (u p) (fderiv ℝ u p ds) (fderiv ℝ u p dt) (fderiv ℝ u p dt))
      = G (u p)
        (aWd Γ (u p) (fderiv ℝ u p ds) (fderiv ℝ u p dt) (fderiv ℝ u p dt))
        (fderiv ℝ u p ds) := bK2 _ _ _
  rw [tw4] at hanti
  linarith [hanti]
end PoincareMT.aRH
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff NNReal
namespace PoincareMT.aOe
variable {E : Type*} [Qe E] [Qn ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem s52 {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → E →L[ℝ] E) (hA : Qo A (Icc a b)) :
    ∃ P : ℝ → E →L[ℝ] E,
      P a = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc a b, Qp P ((A t).comp (P t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, (P t).IsInvertible) := by
  let C : ℝ → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    fun t => ContinuousLinearMap.compL ℝ E E E (A t)
  have hC : Qo C (Icc a b) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := C) hC
  let K' : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  have hK' : ∀ t ∈ Icc a b, ‖C t‖₊ ≤ K' := by
    intro t ht
    exact_mod_cast (hK t ht).trans (le_max_left K 0)
  obtain ⟨P, hPa, hP⟩ := Poincare.ODE.Linear.jkL
    hab C (ContinuousLinearMap.id ℝ E) hC hK'
  refine ⟨P, hPa, hP, ?_⟩
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := A) hA
  let L' : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have hL' : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ L' := by
    intro t ht
    exact_mod_cast (hL t ht).trans (le_max_left L 0)
  intro t ht
  have hinj : Function.Injective (P t) := by
    intro v w hvw
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have adR (v : E) : Poincare.ODE.Linear.bET A a t (fun s => P s v) := by
      intro s hs
      simpa [C] using ((hP s (hsub hs)).mono hsub).clm_apply
        (hasDerivWithinAt_const s (Icc a t) v)
    have heq := Poincare.ODE.Linear.bET.jkM
      (fun s hs => hL' s (hsub hs)) (adR v) (adR w) hvw
      (show a ∈ Icc a t from ⟨le_rfl, ht.1⟩)
    simpa [hPa] using heq
  have hbij : Function.Bijective (P t) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (P t).toLinearMap)).mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective (P t).toLinearMap hbij).toContinuousLinearEquiv, rfl⟩
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem kP8 {a b : ℝ} (hab : a < b)
    {A : ℝ → E →L[ℝ] E} {P : ℝ → E →L[ℝ] E}
    (hA : Ql ℝ ∞ A (Icc a b))
    (hP : ∀ t ∈ Icc a b, Qp P ((A t).comp (P t)) (Icc a b) t) :
    Ql ℝ ∞ P (Icc a b) := by
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr (fun t ht => (hP t ht).continuousWithinAt)
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t ht => (hP t ht).differentiableWithinAt, ?_, ?_⟩
    · simp
    · have hAk : Ql ℝ (k : ℕ∞ω) A (Icc a b) :=
        hA.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
      exact (hAk.clm_comp ih).congr (fun t ht =>
        (hP t ht).derivWithin (uniqueDiffOn_Icc hab t ht))
open abq
def crs (B : E → E →L[ℝ] E →L[ℝ] ℝ) (q : ℝ → E)
    (t : ℝ) : E →L[ℝ] E :=
  -aaZ B (q t) (deriv q t)
omit [FiniteDimensional ℝ E] in
theorem s53
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {I : Set ℝ} {q : ℝ → E}
    (hU : IsOpen U) (hB : Ql ℝ ∞ B U)
    (hinv : ∀ x ∈ U, (B x).IsInvertible)
    (hI : IsOpen I) (hq : Ql ℝ ∞ q I) (hmem : MapsTo q I U) :
    Ql ℝ ∞ (crs B q) I := by
  intro t ht
  have hqt := hq.contDiffAt (hI.mem_nhds ht)
  have hc := aOg
    (hB.contDiffAt (hU.mem_nhds (hmem ht))) (hinv _ (hmem ht))
  have hd : Qi ℝ ∞ (deriv q) t :=
    (hqt.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact (((hc.comp t hqt).clm_apply hd).neg).contDiffWithinAt
theorem s5U
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {I : Set ℝ} {q : ℝ → E}
    {a b : ℝ} (hab : a < b)
    (hU : IsOpen U) (hB : Ql ℝ ∞ B U)
    (hinv : ∀ x ∈ U, (B x).IsInvertible)
    (hsymm : ∀ x ∈ U, ∀ u v, B x u v = B x v u)
    (hI : IsOpen I) (hq : Ql ℝ ∞ q I)
    (hmem : MapsTo q I U) (hsub : Icc a b ⊆ I) :
    ∃ P : ℝ → E →L[ℝ] E,
      P a = ContinuousLinearMap.id ℝ E ∧
      Ql ℝ ∞ P (Icc a b) ∧
      (∀ t ∈ Icc a b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc a b, Qp P
        ((crs B q t).comp (P t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ∀ u v, B (q t) (P t u) (P t v) = B (q a) u v) := by
  have hA := (s53 hU hB hinv hI hq hmem).mono hsub
  obtain ⟨P, hPa, hP, hPi⟩ := s52 hab.le _ hA.continuousOn
  refine ⟨P, hPa, kP8 hab hA hP, hPi, hP, ?_⟩
  intro t ht u v
  let f := fun s => B (q s) (P s u) (P s v)
  have hd : ∀ s ∈ Icc a b, Qp f 0 (Icc a b) s := by
    intro s hs
    have hq' := (hq.contDiffAt (hI.mem_nhds (hsub hs))).differentiableAt (by simp)
    have hx := hmem (hsub hs)
    apply n12
      ((hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) (hinv _ hx)
      (Filter.Eventually.mono (hU.mem_nhds hx) (fun x hx => hsymm x hx)) hq'
    · simpa only [crs, ContinuousLinearMap.comp_apply,
        neg_apply, cem, map_zero, add_zero]
        using (hP s hs).clm_apply (hasDerivWithinAt_const s (Icc a b) u)
    · simpa only [crs, ContinuousLinearMap.comp_apply,
        neg_apply, cem, map_zero, add_zero]
        using (hP s hs).clm_apply (hasDerivWithinAt_const s (Icc a b) v)
  have heq := constant_of_derivWithin_zero
    (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).derivWithin
      (uniqueDiffOn_Icc hab s ⟨hs.1, hs.2.le⟩)) t ht
  simpa only [f, hPa, ContinuousLinearMap.id_apply] using heq
end PoincareMT.aOe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open PoincareMT Filter Set
open scoped ContDiff Topology Manifold Bundle
namespace Poincare.Geometry.Riemannian.Convexity
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
variable {n : ℕ} {g : RiemannianMetric n (E n)}
theorem sH6
    (D : aO g) {f : E n → ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hf : Ql ℝ ∞ f U)
    (l7 : ∀ y ∈ U, g.inner y (D.gradient f y) (D.gradient f y) ≠ 0)
    {x : E n} (hx : x ∈ U) :
    ∃ (V : Set (E n)) (δ : ℝ) (q : ℝ × E n → E n),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ 0 < δ ∧
      Ql ℝ ∞ q (Ioo (-δ) δ ×ˢ V) ∧
      (∀ y ∈ V, q (0, y) = y) ∧
      ∀ y ∈ V, ∀ t ∈ Ioo (-δ) δ,
        q (t, y) ∈ U ∧
          Qu (fun s => q (s, y)) (fDL D f (q (t, y))) t := by
  have aaL : Ql ℝ ∞ (fDL D f) U := by
    intro y hy
    have hs := n9h D
      (contMDiffAt_iff_contDiffAt.mpr (hf.contDiffAt (hU.mem_nhds hy))) (l7 y hy)
    rw [Bundle.contMDiffAt_totalSpace] at hs
    exact (contMDiffAt_iff_contDiffAt.mp (by simpa using hs.2)).contDiffWithinAt
  obtain ⟨V, δ, Φ, hV, hxV, hVU, hδ, hΦ, oC, hmaps, hderiv⟩ :=
    Poincare.ODE.aOT.dNi hU aaL hx
  refine ⟨V, δ, fun p => Φ (p.2, p.1), hV, hxV, hVU, hδ, ?_, oC, ?_⟩
  · exact hΦ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun _ hp => ⟨hp.2, hp.1⟩)
  · intro y hy t ht
    exact ⟨hmaps y hy t ht, hderiv y hy t ht⟩
end Poincare.Geometry.Riemannian.Convexity
end
end
section
set_option maxSynthPendingDepth 8
namespace PoincareMT.abq
variable {E : Type*} [Qe E] [Jb ℝ E]
  [FiniteDimensional ℝ E]
lemma kOL {B : E →L[ℝ] E →L[ℝ] ℝ}
    {a : ℝ} (ha : 0 < a) (hell : ∀ v, a * ‖v‖ ^ 2 ≤ B v v) :
    ‖B.inverse‖ ≤ 1 / a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro ξ
  simpa only [one_div_mul_eq_div] using hhS ha hell ξ
omit [FiniteDimensional ℝ E] in
lemma nZu {B C : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : B.IsInvertible) (hC : C.IsInvertible) (ξ : E →L[ℝ] ℝ) :
    B.inverse ξ - C.inverse ξ = B.inverse ((C - B) (C.inverse ξ)) := by
  rw [sub_apply, hC.self_apply_inverse, map_sub,
    hB.inverse_apply_self]
lemma sZM {B C : E →L[ℝ] E →L[ℝ] ℝ}
    {a : ℝ} (ha : 0 < a)
    (hB : ∀ v, a * ‖v‖ ^ 2 ≤ B v v)
    (hC : ∀ v, a * ‖v‖ ^ 2 ≤ C v v) :
    ‖B.inverse - C.inverse‖ ≤ ‖B - C‖ / a ^ 2 := by
  have hiB := aF4.bu6 ha hB
  have hiC := aF4.bu6 ha hC
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro ξ
  rw [sub_apply, nZu hiB hiC]
  calc
    _ ≤ ‖(C - B) (C.inverse ξ)‖ / a := hhS ha hB _
    _ ≤ (‖C - B‖ * ‖C.inverse ξ‖) / a :=
      div_le_div_of_nonneg_right ((C - B).le_opNorm _) ha.le
    _ ≤ (‖C - B‖ * (‖ξ‖ / a)) / a :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hhS ha hC ξ)
          (norm_nonneg _)) ha.le
    _ = (‖B - C‖ / a ^ 2) * ‖ξ‖ := by rw [norm_sub_rev]; ring
lemma sZK {B : E →L[ℝ] E →L[ℝ] ℝ}
    {a : ℝ} (ha : 0 < a) (hell : ∀ v, a * ‖v‖ ^ 2 ≤ B v v) (v : E) :
    inner ℝ v (B.inverse (innerSL ℝ v)) ≤ ‖v‖ ^ 2 / a := by
  have h := hhS ha hell (innerSL ℝ v)
  rw [innerSL_apply_norm] at h
  calc
    _ ≤ |inner ℝ v (B.inverse (innerSL ℝ v))| := le_abs_self _
    _ ≤ ‖v‖ * ‖B.inverse (innerSL ℝ v)‖ := by
      simpa only [Real.norm_eq_abs, innerSL_apply_norm, innerSL_apply_apply] using
        (innerSL ℝ v).le_opNorm (B.inverse (innerSL ℝ v))
    _ ≤ ‖v‖ * (‖v‖ / a) := mul_le_mul_of_nonneg_left h (norm_nonneg v)
    _ = _ := by ring
lemma sZJ {B : E →L[ℝ] E →L[ℝ] ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsymm : ∀ v w, B v w = B w v)
    (jG : ∀ v, a * ‖v‖ ^ 2 ≤ B v v)
    (j4 : ∀ v, B v v ≤ b * ‖v‖ ^ 2) (v : E) :
    ‖v‖ ^ 2 / b ≤ inner ℝ v (B.inverse (innerSL ℝ v)) := by
  have hinv := aF4.bu6 ha jG
  let y := B.inverse (innerSL ℝ v)
  have ays (w : E) : B y w = inner ℝ v w := by
    dsimp only [y]
    rw [hinv.self_apply_inverse]
    rfl
  have hvy : B v y = ‖v‖ ^ 2 := by
    rw [hsymm, ays, real_inner_self_eq_norm_sq]
  have hyv : B y v = ‖v‖ ^ 2 := by rw [ays, real_inner_self_eq_norm_sq]
  have hpos : 0 ≤ B (b • y - v) (b • y - v) :=
    (mul_nonneg ha.le (sq_nonneg _)).trans (jG _)
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    hvy, hyv, ays] at hpos
  have hu := j4 v
  apply (div_le_iff₀ hb).mpr
  change ‖v‖ ^ 2 ≤ inner ℝ v y * b
  nlinarith
end PoincareMT.abq
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem kOo
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (closure (g.ball p R))) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let B := g.c7 c.symm
    let V := {v : E | Real.sqrt (B (c p) v v) < R}
    ∃ e : E → M,
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e V ∧ e 0 = p ∧
      HasFDerivAt (fun v => c (e v)) (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ v ∈ V, ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
        g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
        HasDerivAt (fun t => c (γ t)) v 0 ∧ γ 1 = e v ∧
        g.edist p (e v) ≤ ENNReal.ofReal (Real.sqrt (B (c p) v v)) := by
  classical
  dsimp only
  let E := EuclideanSpace ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  let B := g.c7 c.symm
  let V := {v : E | Real.sqrt (B (c p) v v) < R}
  have hV : IsOpen V := by
    apply isOpen_lt _ continuous_const
    exact Real.continuous_sqrt.comp
      ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
  have hzero : (0 : E) ∈ V := by simpa [V] using hR
  have hex : ∀ v : E, ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M, v ∈ V →
      g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
      HasDerivAt (fun t => c (γ t)) v 0 ∧
      g.edist p (γ 1) ≤ ENNReal.ofReal (Real.sqrt (B (c p) v v)) := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨ε, hε, γ, hγ⟩ :=
        g.hg6 p hR hcompact v hv
      exact ⟨ε, hε, γ, fun _ => hγ⟩
    · exact ⟨1, by norm_num, fun _ => p, fun h => (hv h).elim⟩
  choose ε hε Γ hΓ using hex
  have ow {v : E} (hv : v ∈ V) :
      ∀ᶠ z in 𝓝 v, g.og (Γ z) (Icc (0 : ℝ) 1) := by
    filter_upwards [hV.mem_nhds hv] with z hz
    intro t ht
    exact (hΓ z hz).1 t ⟨by linarith [hε z, ht.1], by linarith [hε z, ht.2]⟩
  have oC {v : E} (hv : v ∈ V) : ∀ᶠ z in 𝓝 v, Γ z 0 = p := by
    filter_upwards [hV.mem_nhds hv] with z hz
    exact (hΓ z hz).2.1
  have abx {v : E} (hv : v ∈ V) :
      ∀ᶠ z in 𝓝 v, HasDerivAt (fun t => c (Γ z t)) z 0 := by
    filter_upwards [hV.mem_nhds hv] with z hz
    exact (hΓ z hz).2.2.1
  obtain ⟨ceR, hderiv⟩ := g.jjz p Γ
    (ow hzero) (oC hzero) (abx hzero)
  refine ⟨fun v => Γ v 1, ?_, ceR, hderiv, ?_⟩
  · intro v hv
    apply ContMDiffAt.contMDiffWithinAt
    apply gnS (ow hv) (convex_Icc (0 : ℝ) 1)
      (a := 0) (by norm_num) (by norm_num)
    · exact contMDiffAt_const.congr_of_eventuallyEq (oC hv)
    · rw [(hΓ v hv).2.1]
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [abx hv] with z hz
      exact hz.deriv
  · intro v hv
    exact ⟨ε v, hε v, Γ v, (hΓ v hv).1, (hΓ v hv).2.1,
      (hΓ v hv).2.2.1, rfl, (hΓ v hv).2.2.2⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq.cO1
variable {E : Type*} [Qe E] [Qn ℝ E]
variable {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {x : E}
variable (D : cO1 B U x)
def jjw (v w : E) : Set ℝ :=
  {s | v + s • w ∈ D.domain}
theorem jjt (v w : E) :
    IsOpen (D.jjw v w) :=
  D.cyL.preimage (by fun_prop)
theorem hf6 {v : E} (hv : v ∈ D.domain) (w : E) :
    (0 : ℝ) ∈ D.jjw v w := by
  simpa [jjw] using hv
def goc {v : E} (hv : v ∈ D.domain) (w : E) :
    crq B (D.jjw v w) (Ioo (-2 : ℝ) 2) where
  phase p := D.trajectory (v + p.1 • w) p.2
  smooth := D.kOn.comp
    ((contDiffOn_const.add (contDiffOn_fst.smul contDiffOn_const)).prodMk contDiffOn_snd)
    (fun _ hp => hp)
  aKG := D.hf6 hv w
  geodesic := fun _ hs _ ht => D.eJg hs ht
theorem sX7 {v : E} (hv : v ∈ D.domain) (w : E) :
    aTj (D.goc hv w) 0 = 0 := by
  have heq : (fun s => (D.trajectory (v + s • w) 0).1) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ => x) := by
    filter_upwards [(D.jjt v w).mem_nhds
      (D.hf6 hv w)] with s hs
    exact congrArg Prod.fst (D.gob hs)
  change fderiv ℝ (fun s => (D.trajectory (v + s • w) 0).1) 0 1 = 0
  rw [heq.fderiv_eq]
  simp
theorem sX8 {v : E} (hv : v ∈ D.domain) (w : E) :
    aTj (D.goc hv w) 1 =
      fderiv ℝ D.exponential v w := by
  have aak : Qu (fun s : ℝ => v + s • w) w 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hd := (D.hf7.contDiffAt
    (D.cyL.mem_nhds hv)).differentiableAt (by simp)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 aak (by simp)
  change fderiv ℝ (fun s => (D.trajectory (v + s • w) 1).1) 0 1 = _
  simp_rw [D.fE5]
  rw [fderiv_eq_smul_deriv, one_smul]
  exact hcomp.deriv
end PoincareMT.abq.cO1
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.atf
open aO.Dirichlet
variable {n : ℕ}
theorem s0t {R : ℝ} (hR : 0 < R) :
    ∃ q : Fin n → Qa ℝ (Fin n) → ℝ, ∃ E : ℝ, 0 ≤ E ∧
      ∀ i : Fin n, Jc ℝ ∞ (q i) ∧ Qq (q i) ∧
        tsupport (q i) ⊆ Metric.ball 0 R ∧
        (∀ x ∈ Metric.ball 0 (R / 2), q i x = x i) ∧
        Integrable (fun x => ‖fderiv ℝ (q i) x‖ ^ 2) volume ∧
        (∫ x, ‖fderiv ℝ (q i) x‖ ^ 2) ≤ E := by
  let χ : ContDiffBump (0 : Qa ℝ (Fin n)) :=
    ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  let q : Fin n → Qa ℝ (Fin n) → ℝ := fun i x => χ x * x i
  have hq (i : Fin n) : Jc ℝ ∞ (q i) :=
    χ.contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hqc (i : Fin n) : Qq (q i) := χ.hasCompactSupport.mul_right
  have hqs (i : Fin n) : tsupport (q i) ⊆ Metric.ball 0 R := by
    calc
      tsupport (q i) ⊆ tsupport (χ : Qa ℝ (Fin n) → ℝ) :=
        tsupport_mul_subset_left
      _ = Metric.closedBall 0 (3 * R / 4) := χ.tsupport_eq
      _ ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball (by linarith)
  have hqi (i : Fin n) : Integrable (fun x => ‖fderiv ℝ (q i) x‖ ^ 2) volume :=
    (((hq i).fderiv_right (m := ∞) (by simp)).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (by
        simpa only [pow_two] using
          (((hqc i).fderiv ℝ).norm.mul_right :
            Qq (fun x => ‖fderiv ℝ (q i) x‖ * ‖fderiv ℝ (q i) x‖)))
  have hEn (i : Fin n) : 0 ≤ ∫ x, ‖fderiv ℝ (q i) x‖ ^ 2 :=
    integral_nonneg (fun x => sq_nonneg _)
  refine ⟨q, ∑ i, ∫ x, ‖fderiv ℝ (q i) x‖ ^ 2,
    Finset.sum_nonneg (fun i _ => hEn i), fun i => ⟨hq i, hqc i, hqs i, ?_, hqi i, ?_⟩⟩
  · intro x hx
    have hχ : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp only [q, hχ, one_mul]
  · exact Finset.single_le_sum (fun j _ => hEn j) (Finset.mem_univ i)
end PoincareMT.atf
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Matrix
namespace PoincareMT.atf
variable {n : ℕ}
lemma cyO {E : Type*} [Qe E]
    [Jb ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsymm : ∀ u v, B u v = B v u)
    (afR : ∀ v, |B v v| ≤ ε * ‖v‖ ^ 2) : ‖B‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε
  intro u hu
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε
  intro v hv
  have aA8 : 4 * B u v = B (u + v) (u + v) - B (u - v) (u - v) := by
    simp only [map_add, add_apply, map_sub, sub_apply, hsymm v u]
    ring
  have hpar := parallelogram_law_with_norm ℝ u v
  rw [hu, hv] at hpar
  have hbound := (abs_sub (B (u + v) (u + v)) (B (u - v) (u - v))).trans
    (add_le_add (afR (u + v)) (afR (u - v)))
  rw [← aA8, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hbound
  change |B u v| ≤ ε
  nlinarith
theorem nZ5 {ε : ℝ} (hε : 0 < ε) :
    let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (x : EuclideanSpace ℝ (Fin n)),
        ‖g.jd x - B₀‖ < δ →
        ‖g.zR id x •
          ((g.jd x).inverse.comp B₀) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ < ε := by
  let E := EuclideanSpace ℝ (Fin n)
  let V := E →L[ℝ] E →L[ℝ] ℝ
  let B₀ : V := innerSL ℝ
  let ρ : V → ℝ := fun B => Real.sqrt
    (Matrix.det (fun i j : Fin n => B (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)))
  let A : V → E →L[ℝ] E := fun B => ρ B • B.inverse.comp B₀
  have hρ : Continuous ρ := by
    unfold ρ
    fun_prop
  have hB : B₀.IsInvertible := by
    refine ⟨(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl
  have hA : ContinuousAt A B₀ := by
    exact hρ.continuousAt.smul
      ((hB.contDiffAt_map_inverse (n := 1)).continuousAt.clm_comp continuousAt_const)
  have hρ₀ : ρ B₀ = 1 := by
    have hm : (fun i j : Fin n => B₀ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      change inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) = _
      exact (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite i j
    dsimp only [ρ]
    rw [hm, Matrix.det_one, Real.sqrt_one]
  have hA₀ : A B₀ = ContinuousLinearMap.id ℝ E := by
    ext v
    simp only [A, hρ₀, one_smul, ContinuousLinearMap.comp_apply,
      hB.inverse_apply_self, ContinuousLinearMap.id_apply]
  obtain ⟨δ, hδ, a2B⟩ := Metric.continuousAt_iff.mp hA ε hε
  refine ⟨δ, hδ, fun g x hx => ?_⟩
  have hρg : ρ (g.jd x) = g.zR id x := by
    unfold ρ RiemannianMetric.zR
    apply congrArg Real.sqrt
    apply congrArg Matrix.det
    ext i j
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, Matrix.of_apply]
    rfl
  have h := a2B (show dist (g.jd x) B₀ < δ by
    simpa only [dist_eq_norm, B₀] using hx)
  rw [hA₀, dist_eq_norm] at h
  simpa only [A, hρg, B₀] using h
theorem s1f {ε : ℝ} (hε : 0 < ε) :
    let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (x : EuclideanSpace ℝ (Fin n)),
        (∀ v, |g.jd x v v - ‖v‖ ^ 2| ≤ δ * ‖v‖ ^ 2) →
        ‖g.zR id x •
          ((g.jd x).inverse.comp B₀) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ < ε := by
  let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  obtain ⟨δ, hδ, a2B⟩ := nZ5 (n := n) hε
  refine ⟨δ / 2, by positivity, fun g x afR => a2B g x ?_⟩
  have hnorm : ‖g.jd x - B₀‖ ≤ δ / 2 := by
    apply cyO _ (by positivity)
    · intro u v
      change g.inner x u v - inner ℝ u v = g.inner x v u - inner ℝ v u
      rw [g.symm, real_inner_comm]
    · intro v
      change |g.jd x v v - inner ℝ v v| ≤ δ / 2 * ‖v‖ ^ 2
      simpa only [real_inner_self_eq_norm_sq] using afR v
  exact hnorm.trans_lt (by linarith)
end PoincareMT.atf
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter UniformSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.atf
open aO.Dirichlet
theorem nT6
    {n : ℕ} {R a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
        g.jd x v v ≤ b * ‖v‖ ^ 2)
    {Ω : Set (Qa ℝ (Fin n))} (hΩ : Ω ⊆ Metric.ball 0 R)
    {S : Set (Qa ℝ (Fin n))} (hS : Qs S)
    (v : Qa ℝ (Fin n)) (u : aeI D Ω) :
    ‖bl6 (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
      contMDiffOn_id contMDiffOn_id hS (by simp) v u‖ ^ 2 ≤
      (b / Real.sqrt (a ^ n)) * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  let T := bl6 (D := D) (Ω := Ω)
    (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
    contMDiffOn_id contMDiffOn_id hS (by simp) v
  change ‖T u‖ ^ 2 ≤ _
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_le (T.continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))
  | ih f =>
    change ‖bl6 _ _ _ _ _ _ (f : aeI D Ω)‖ ^ 2 ≤ _
    rw [gmo, Completion.norm_coe]
    change ‖(aep.jg3
      (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
      contMDiffOn_id hS (by simp) v f).toLp _‖ ^ 2 ≤ _
    rw [Poincare.Analysis.Sobolev.jg4]
    change (∫ x in S, (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℝ) x v) ^ 2) ≤ _
    have hf : Jc ℝ ∞ (f : Qa ℝ (Fin n) → ℝ) :=
      contMDiff_iff_contDiff.mp f.smooth
    have hdi : Integrable (fun x => ‖fderiv ℝ (f : Qa ℝ (Fin n) → ℝ) x‖ ^ 2)
        volume :=
      ((hf.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport
        (f.hasCompactSupport.fderiv ℝ).norm).integrable_sq
    have zQ := nZS D ha hb hell hf
      f.hasCompactSupport (f.support_subset.trans hΩ)
    have hnorm : (∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6) ≤
        ‖f‖ ^ 2 := by
      rw [f.norm_sq]
      exact le_add_of_nonneg_left (integral_nonneg fun x => mul_self_nonneg (f x))
    calc
      _ ≤ ∫ x in S, ‖fderiv ℝ (f : Qa ℝ (Fin n) → ℝ) x‖ ^ 2 * ‖v‖ ^ 2 := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          (hdi.integrableOn.mul_const _) (Eventually.of_forall fun x => ?_)
        have h := (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg v))).mpr
            ((fderiv ℝ (f : Qa ℝ (Fin n) → ℝ) x).le_opNorm v)
        simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using h
      _ = (∫ x in S, ‖fderiv ℝ (f : Qa ℝ (Fin n) → ℝ) x‖ ^ 2) * ‖v‖ ^ 2 :=
        integral_mul_const _ _
      _ ≤ (∫ x, ‖fderiv ℝ (f : Qa ℝ (Fin n) → ℝ) x‖ ^ 2) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (setIntegral_le_integral hdi (Eventually.of_forall fun x => sq_nonneg _)) (sq_nonneg _)
      _ ≤ ((b / Real.sqrt (a ^ n)) *
          ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right zQ (sq_nonneg _)
      _ ≤ ((b / Real.sqrt (a ^ n)) * ‖f‖ ^ 2) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm (div_nonneg hb (Real.sqrt_nonneg _))) (sq_nonneg _)
      _ = _ := by ring
theorem s1L
    {n : ℕ} {R a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
        g.jd x v v ≤ b * ‖v‖ ^ 2)
    {Ω : Set (Qa ℝ (Fin n))} (hΩ : Ω ⊆ Metric.ball 0 R)
    {S O : Set (Qa ℝ (Fin n))} (hS : Qs S) (hOS : O ⊆ S)
    (v : Qa ℝ (Fin n)) (u : aeI D Ω) :
    ‖bR4 (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
      contMDiffOn_id contMDiffOn_id hS (by simp) hOS v u‖ ^ 2 ≤
      (b / Real.sqrt (a ^ n)) * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  let T := bl6 (D := D) (Ω := Ω)
    (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
    contMDiffOn_id contMDiffOn_id hS (by simp) v
  let J : Lp ℝ 2 (volume.restrict S) →L[ℝ] Lp ℝ 2 (volume.restrict O) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_mono hOS (le_refl volume))
  have hJ : ‖J‖ ≤ 1 := by
    simpa only [ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (p := 2) (E := ℝ) (c := 1) (by simp)
        (by simpa only [one_smul] using Measure.restrict_mono hOS (le_refl volume))
  change ‖J (T u)‖ ^ 2 ≤ _
  calc
    _ ≤ ‖T u‖ ^ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      exact (J.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hJ (norm_nonneg (T u)))
    _ ≤ _ := nT6 ha hb D hell hΩ hS v u
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace PoincareMT.atf
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem n0b (D : aO g)
    {S : Set (Qa ℝ (Fin n))} (hS : Qs S)
    {η V : Qa ℝ (Fin n) → ℝ} (hη : Jc ℝ ∞ η) (hV : Continuous V)
    (hηS : tsupport η ⊆ S) (cel : ∀ x ∈ S, |η x| ≤ 1)
    {a L κ : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hell : ∀ x ∈ S, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v)
    (hderiv : ∀ x ∈ S, ‖fderiv ℝ η x‖ ≤ L) :
    κ * (∫ x, η x ^ 2 * V x ^ 2 ∂g.e6) +
      (∫ x, V x ^ 2 * g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6) ≤
      (κ + L ^ 2 / a) * ∫ x in S, V x ^ 2 ∂g.e6 := by
  have hηs : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ η := contMDiff_iff_contDiff.mpr hη
  have al5 : (∫ x, η x ^ 2 * V x ^ 2 ∂g.e6) ≤
      ∫ x in S, V x ^ 2 ∂g.e6 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := S) (fun x hx => by
        have hxs : x ∉ tsupport η := fun h => hx (hηS h)
        simp [image_eq_zero_of_notMem_tsupport hxs])]
    apply setIntegral_mono_on
      (((hη.continuous.pow 2).mul (hV.pow 2)).continuousOn.integrableOn_compact hS)
      ((hV.pow 2).continuousOn.integrableOn_compact hS) hS.measurableSet
    intro x hx
    change η x ^ 2 * V x ^ 2 ≤ V x ^ 2
    have hs : η x ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg (η x)) (by norm_num)).mpr (cel x hx)
      simpa only [sq_abs, one_pow] using h
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (sq_nonneg (V x))
  have yJ : (∫ x, V x ^ 2 *
      g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6) ≤
      (L ^ 2 / a) * ∫ x in S, V x ^ 2 ∂g.e6 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := S) (fun x hx => by
        have hxs : x ∉ tsupport η := fun h => hx (hηS h)
        simp [D.bVB hxs]), ← integral_const_mul]
    apply setIntegral_mono_on
      (((hV.pow 2).mul (D.bsj hηs hηs)).continuousOn.integrableOn_compact hS)
      ((continuous_const.mul (hV.pow 2)).continuousOn.integrableOn_compact hS) hS.measurableSet
    intro x hx
    change V x ^ 2 * g.inner x (D.gradient η x) (D.gradient η x) ≤ (L ^ 2 / a) * V x ^ 2
    have oR := (kOT D η x ha (hell x hx)).trans
      (div_le_div_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hL).mpr (hderiv x hx)) ha.le)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left oR (sq_nonneg (V x))
  calc
    _ ≤ κ * (∫ x in S, V x ^ 2 ∂g.e6) +
        (L ^ 2 / a) * ∫ x in S, V x ^ 2 ∂g.e6 :=
      add_le_add (mul_le_mul_of_nonneg_left al5 hκ) yJ
    _ = _ := by ring
end PoincareMT.atf
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.atf
variable {n : ℕ}
theorem n0x
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    {u U : Qa ℝ (Fin n) → ℝ}
    (hUs : Ql ℝ ∞ U O)
    (hU : U =ᵐ[volume.restrict O] u)
    (v : Qa ℝ (Fin n)) (p : Lp ℝ 2 (volume.restrict O))
    (aaj : ∀ φ : Qa ℝ (Fin n) → ℝ,
      Jc ℝ ∞ φ → Qq φ → tsupport φ ⊆ O →
      (∫ x in O, u x * fderiv ℝ φ x v) = -(∫ x in O, p x * φ x)) :
    (p : Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict O]
      fun x => fderiv ℝ U x v := by
  have hd : Qo (fun x => fderiv ℝ U x v) O :=
    (hUs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hp : LocallyIntegrable (p : Qa ℝ (Fin n) → ℝ)
      (volume.restrict O) := (Lp.memLp p).locallyIntegrable (by norm_num)
  have hzero : ∀ᵐ x ∂volume.restrict O, x ∈ O →
      p x - fderiv ℝ U x v = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hp.locallyIntegrableOn O).sub (hd.locallyIntegrableOn hO.measurableSet))
    intro φ hφ hc hs
    have bgL : MemLp φ 2 (volume.restrict O) :=
      (hφ.continuous.memLp_of_hasCompactSupport hc).restrict O
    have hpφ : Integrable (fun x => φ x * p x) (volume.restrict O) :=
      bgL.integrable_mul (Lp.memLp p)
    have hdφ : Integrable (fun x => φ x * fderiv ℝ U x v) volume := by
      apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
      exact (hφ.continuous.continuousOn.mul hd).continuous_of_tsupport_subset hO
        (tsupport_mul_subset_left.trans hs)
    have hleft : (∫ x in O, U x * fderiv ℝ φ x v) =
        -(∫ x in O, p x * φ x) :=
      (integral_congr_ae (hU.mul EventuallyEq.rfl)).trans (aaj φ hφ hc hs)
    have aqU := Poincare.Analysis.Elliptic.fDN
      hO hUs v hφ hc hs
    have hpair : (∫ x in O, p x * φ x) =
        ∫ x in O, fderiv ℝ U x v * φ x := by linarith
    change (∫ x in O, φ x * (p x - fderiv ℝ U x v)) = 0
    simp_rw [mul_sub]
    rw [integral_sub hpφ hdφ.restrict]
    exact sub_eq_zero.mpr (by simpa only [mul_comm] using hpair)
  filter_upwards [hzero, ae_restrict_mem hO.measurableSet] with x hx xQ
  exact sub_eq_zero.mp (hx xQ)
open aO.Dirichlet
theorem s2h
    {g : RiemannianMetric n (Qa ℝ (Fin n))} {D : aO g}
    {Ω K O : Set (Qa ℝ (Fin n))}
    (hK : Qs K) (hOK : O ⊆ K) (hO : IsOpen O)
    (u : aeI D Ω) {U : Qa ℝ (Fin n) → ℝ}
    (hUs : Ql ℝ ∞ U O)
    (hU : U =ᵐ[volume.restrict O] (toL2 D Ω u : Qa ℝ (Fin n) → ℝ))
    (i : Fin n) :
    (bR4
      (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
      contMDiffOn_id contMDiffOn_id hK (by simp) hOK
      (EuclideanSpace.single i 1) u : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict O] fun x => fderiv ℝ U x (EuclideanSpace.single i 1) := by
  apply n0x hO hUs hU
  intro φ hφ hc hs
  simpa only [OpenPartialHomeomorph.refl_apply, id_eq] using
    gmp
      (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
      contMDiffOn_id contMDiffOn_id hK (by simp) hOK hO u i hφ hc hs
theorem n0o
    {g : RiemannianMetric n (Qa ℝ (Fin n))} {D : aO g}
    {Ω K O : Set (Qa ℝ (Fin n))}
    (hK : Qs K) (hOK : O ⊆ K) (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (u : aeI D Ω) {U : Qa ℝ (Fin n) → ℝ}
    (hUs : Ql ℝ ∞ U O)
    (hU : U =ᵐ[g.e6.restrict Ω]
      (toL2 D Ω u : Qa ℝ (Fin n) → ℝ))
    (i : Fin n) :
    (bR4
      (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
      contMDiffOn_id contMDiffOn_id hK (by simp) hOK
      (EuclideanSpace.single i 1) u : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict O] fun x => fderiv ℝ U x (EuclideanSpace.single i 1) := by
  have hUO := ae_restrict_of_ae_restrict_of_subset hOΩ hU
  have jke := (ae_eq_restrict_iff_indicator_ae_eq hO.measurableSet).mp hUO
  have hcompact := g.e9T
    (OpenPartialHomeomorph.refl (Qa ℝ (Fin n)))
    contMDiffOn_id contMDiffOn_id hK (by simp) jke
  have hlocal := hcompact.filter_mono (ae_mono (Measure.restrict_mono hOK le_rfl))
  have s2i : U =ᵐ[volume.restrict O]
      (toL2 D Ω u : Qa ℝ (Fin n) → ℝ) := by
    filter_upwards [hlocal, ae_restrict_mem hO.measurableSet] with x hx xQ
    simpa only [OpenPartialHomeomorph.refl_apply, id_eq, indicator_of_mem xQ] using hx
  exact s2h hK hOK hO u hUs s2i i
end PoincareMT.atf
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem vX.s3x {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {φ : M → ℝ} (hφ : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) :
    vX (fun x v => φ x * T x v) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hT.1 x
    exact ⟨φ x • A, fun v => by simp only [hA, smul_apply, smul_eq_mul]⟩
  · intro U hU X hX
    exact hφ.contMDiffOn.mul (hT.2 U hU X hX)
namespace aO
theorem kPP (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {φ : M → ℝ} {x : M} (hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) φ x)
    (v : Fin (k + 1) → Qd (𝓡 n) x) :
    D.j7 (fun y z => φ y * T y z) x v =
      mvfderiv (𝓡 n) φ x (v 0) * T x (fun i => v i.succ) +
        φ x * D.j7 T x v := by
  have hTx := (hT.contMDiffAt_extend x (fun i => v i.succ)).mdifferentiableAt
    (by simp)
  have hd := mvfderiv_fun_mul hφ hTx
  simp only [j7, hd, add_apply, smul_apply, smul_eq_mul,
    FiberBundle.extend_apply_self, ← Finset.mul_sum]
  ring
theorem n1M (D : aO g)
    (F : r6 n M 3)
    {T : r6 n M 2} (hT : vX T)
    {φ : M → ℝ} {x : M} (hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) φ x) :
    g.aZr F
        (D.j7 (fun y v => φ y * T y v)) x =
      φ x * g.aZr F (D.j7 T) x +
        ∑ a, mvfderiv (𝓡 n) φ x (g.orthonormalBasis x a) *
          g.b9q F T x ![g.orthonormalBasis x a] := by
  let e := g.orthonormalBasis x
  have hterm (a i j) :
      F x ![e a, e i, e j] *
          D.j7 (fun y v => φ y * T y v) x ![e a, e i, e j] =
        φ x * (F x ![e a, e i, e j] *
          D.j7 T x ![e a, e i, e j]) +
        mvfderiv (𝓡 n) φ x (e a) *
          (F x ![e a, e i, e j] * T x ![e i, e j]) := by
    have hd := D.kPP hT hφ ![e a, e i, e j]
    change D.j7 (fun y v => φ y * T y v) x ![e a, e i, e j] =
      mvfderiv (𝓡 n) φ x (e a) * T x ![e i, e j] +
        φ x * D.j7 T x ![e a, e i, e j] at hd
    rw [hd]
    ring
  change (∑ a, ∑ i, ∑ j, F x ![e a, e i, e j] *
    D.j7 (fun y v => φ y * T y v) x ![e a, e i, e j]) = _
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    RiemannianMetric.aZr, RiemannianMetric.b9q,
    Matrix.cons_val_zero, e]
theorem s4X (D : aO g)
    {T : r6 n M 2} (hT : vX T)
    {φ : M → ℝ} {x : M} (hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) φ x) :
    g.aZr (D.j7 T)
        (D.j7 (fun y v => φ y * T y v)) x =
      φ x * g.aZr (D.j7 T)
        (D.j7 T) x +
      (1 / 2 : ℝ) * g.inner x (D.gradient φ x)
        (D.gradient (g.aHk T T) x) := by
  rw [D.n1M _ hT hφ]
  congr 1
  have hterm (a) :
      mvfderiv (𝓡 n) φ x (g.orthonormalBasis x a) *
          g.b9q (D.j7 T) T x
            ![g.orthonormalBasis x a] =
        (1 / 2 : ℝ) * (mvfderiv (𝓡 n) φ x (g.orthonormalBasis x a) *
          mvfderiv (𝓡 n) (g.aHk T T) x (g.orthonormalBasis x a)) := by
    have hd := D.n1G hT hT x (g.orthonormalBasis x a)
    rw [hd]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, D.e9I]
theorem s4Y (D : aO g)
    (F : r6 n M 3)
    {T : r6 n M 2} (hT : vX T)
    {η : M → ℝ} (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) (x : M) :
    let w := fun y => Real.sqrt (g.aHk T T y + ε)
    g.aZr F
        (D.j7 (fun y v =>
          (η y ^ 2 * w y ^ (2 * p - 2)) * T y v)) x =
      η x ^ 2 * w x ^ (2 * p - 2) *
        g.aZr F (D.j7 T) x +
      2 * η x * w x ^ (2 * p - 2) *
        (∑ a, mvfderiv (𝓡 n) η x (g.orthonormalBasis x a) *
          g.b9q F T x ![g.orthonormalBasis x a]) +
      (2 * p - 2) * η x ^ 2 * w x ^ (2 * p - 3) *
        (∑ a, mvfderiv (𝓡 n) w x (g.orthonormalBasis x a) *
          g.b9q F T x ![g.orthonormalBasis x a]) := by
  let w := fun y => Real.sqrt (g.aHk T T y + ε)
  let φ := fun y => η y ^ 2 * w y ^ (2 * p - 2)
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := D.hk5 hT hε
  have ar3 (y : M) : 0 < w y := goJ T hε y
  have aoK := d3P hw ar3 (2 * p - 2)
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ := (hη.pow 2).mul aoK
  have boi : D.gradient (fun y => η y ^ 2) x =
      η x • D.gradient η x + η x • D.gradient η x := by
    simpa only [pow_two] using D.biq
      ((hη x).mdifferentiableAt (by simp)) ((hη x).mdifferentiableAt (by simp))
  have g9s (v : TangentSpace (𝓡 n) x) : mvfderiv (𝓡 n) φ x v =
      2 * η x * w x ^ (2 * p - 2) * mvfderiv (𝓡 n) η x v +
      (2 * p - 2) * η x ^ 2 * w x ^ (2 * p - 3) * mvfderiv (𝓡 n) w x v := by
    rw [← D.aha]
    dsimp only [φ]
    rw [D.biq (((hη.pow 2) x).mdifferentiableAt (by simp))
      ((aoK x).mdifferentiableAt (by simp)), D.faD hw ar3, boi]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, D.aha,
      show 2 * p - 2 - 1 = 2 * p - 3 by ring]
    ring
  change g.aZr F
    (D.j7 (fun y v => φ y * T y v)) x = _
  rw [D.n1M F hT
    ((hφ x).mdifferentiableAt (by simp))]
  simp_rw [g9s, add_mul, Finset.sum_add_distrib]
  simp only [mul_assoc, ← Finset.mul_sum, φ, w]
  ring
theorem s4Z (D : aO g)
    {T : r6 n M 2} (hT : vX T)
    {η : M → ℝ} (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) (x : M) :
    let w := fun y => Real.sqrt (g.aHk T T y + ε)
    g.aZr (D.j7 T)
        (D.j7 (fun y v =>
          (η y ^ 2 * w y ^ (2 * p - 2)) * T y v)) x =
      η x ^ 2 * w x ^ (2 * p - 2) *
        g.aZr (D.j7 T)
          (D.j7 T) x +
      (2 * p - 2) * η x ^ 2 * w x ^ (2 * p - 2) *
        g.inner x (D.gradient w x) (D.gradient w x) +
      2 * η x * w x ^ (2 * p - 1) * g.inner x (D.gradient η x) (D.gradient w x) := by
  let Q := g.aHk T T
  let w := fun y => Real.sqrt (Q y + ε)
  let φ := fun y => η y ^ 2 * w y ^ (2 * p - 2)
  have hQ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ Q := D.eJy hT hT
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := D.hk5 hT hε
  have ar3 (y : M) : 0 < w y := goJ T hε y
  have dkF (y : M) : w y ^ 2 = Q y + ε :=
    Real.sq_sqrt (Real.sqrt_pos.mp (ar3 y)).le
  have hshift (y : M) : mvfderiv (𝓡 n) (fun z => Q z + ε) y =
      mvfderiv (𝓡 n) Q y := by
    simpa only [mvfderiv_const, add_zero] using
      mvfderiv_fun_add ((hQ y).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := ε))
  have eJt : D.gradient (fun y => Q y + ε) x = D.gradient Q x := by
    simp only [gradient, hshift]
  have oR := D.biq ((hw x).mdifferentiableAt (by simp))
    ((hw x).mdifferentiableAt (by simp))
  change D.gradient (fun y => w y * w y) x =
    w x • D.gradient w x + w x • D.gradient w x at oR
  simp only [← pow_two, dkF, eJt] at oR
  have boi : D.gradient (fun y => η y ^ 2) x =
      η x • D.gradient η x + η x • D.gradient η x := by
    simpa only [pow_two] using D.biq
      ((hη x).mdifferentiableAt (by simp)) ((hη x).mdifferentiableAt (by simp))
  have aoK := d3P hw ar3 (2 * p - 2)
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ := (hη.pow 2).mul aoK
  have kPm : w x ^ (2 * p - 2 - 1) * w x = w x ^ (2 * p - 2) := by
    rw [← Real.rpow_add_one (ar3 x).ne', sub_add_cancel]
  have hpow2 : w x ^ (2 * p - 2) * w x = w x ^ (2 * p - 1) := by
    rw [← Real.rpow_add_one (ar3 x).ne']
    congr 1
    ring
  change g.aZr (D.j7 T)
    (D.j7 (fun y v => φ y * T y v)) x = _
  rw [D.s4X hT
    ((hφ x).mdifferentiableAt (by simp))]
  change φ x * _ + (1 / 2 : ℝ) * g.inner x (D.gradient φ x) (D.gradient Q x) = _
  calc
    _ = η x ^ 2 * w x ^ (2 * p - 2) *
        g.aZr (D.j7 T)
          (D.j7 T) x +
        (2 * p - 2) * η x ^ 2 * (w x ^ (2 * p - 2 - 1) * w x) *
          g.inner x (D.gradient w x) (D.gradient w x) +
        2 * η x * (w x ^ (2 * p - 2) * w x) *
          g.inner x (D.gradient η x) (D.gradient w x) := by
      dsimp only [φ]
      rw [D.biq (((hη.pow 2) x).mdifferentiableAt (by simp))
        ((aoK x).mdifferentiableAt (by simp)), D.faD hw ar3,
        boi, oR]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [kPm, hpow2]
end aO
end PoincareMT
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem s1W (D : aO g)
    {V : (x : M) → Qd (𝓡 n) x} {φ : M → ℝ} {x : M}
    (hV : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% V) x)
    (hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) φ x) :
    (∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
      (D.connection (fun y => φ y • V y) x (g.orthonormalBasis x i))) =
      φ x * (∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
        (D.connection V x (g.orthonormalBasis x i))) +
      (1 / 2 : ℝ) * g.inner x (D.gradient φ x)
        (D.gradient (fun y => g.inner y (V y) (V y)) x) := by
  have hterm (i) :
      g.inner x (D.connection V x (g.orthonormalBasis x i))
        (D.connection (fun y => φ y • V y) x (g.orthonormalBasis x i)) =
      φ x * g.inner x (D.connection V x (g.orthonormalBasis x i))
        (D.connection V x (g.orthonormalBasis x i)) +
      (1 / 2 : ℝ) * (mvfderiv (𝓡 n) φ x (g.orthonormalBasis x i) *
        mvfderiv (𝓡 n) (fun y => g.inner y (V y) (V y)) x (g.orthonormalBasis x i)) := by
    change g.inner x (D.connection V x (g.orthonormalBasis x i))
      (D.connection (φ • V) x (g.orthonormalBasis x i)) = _
    rw [D.connection.isCovariantDerivativeOn.leibniz hV hφ,
      D.jgJ hV]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    D.e9I]
theorem s1C (D : aO g)
    (X : (x : M) → TangentSpace (𝓡 n) x)
    {V : (x : M) → TangentSpace (𝓡 n) x}
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% V))
    {η : M → ℝ} (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) (x : M) :
    let w := fun y => Real.sqrt (g.inner y (V y) (V y) + ε)
    (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
      (D.connection (fun y => (η y ^ 2 * w y ^ (2 * p - 2)) • V y) x
        (g.orthonormalBasis x i))) =
      η x ^ 2 * w x ^ (2 * p - 2) *
        (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
          (D.connection V x (g.orthonormalBasis x i))) +
      2 * η x * w x ^ (2 * p - 2) *
        (∑ i, mvfderiv (𝓡 n) η x (g.orthonormalBasis x i) *
          g.inner x (D.connection X x (g.orthonormalBasis x i)) (V x)) +
      (2 * p - 2) * η x ^ 2 * w x ^ (2 * p - 3) *
        (∑ i, mvfderiv (𝓡 n) w x (g.orthonormalBasis x i) *
          g.inner x (D.connection X x (g.orthonormalBasis x i)) (V x)) := by
  let w := fun y => Real.sqrt (g.inner y (V y) (V y) + ε)
  let φ := fun y => η y ^ 2 * w y ^ (2 * p - 2)
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := gmh hV hε
  have ar3 (y : M) : 0 < w y := goy (g := g) V hε y
  have aoK := d3P hw ar3 (2 * p - 2)
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ := (hη.pow 2).mul aoK
  have boi : D.gradient (fun y => η y ^ 2) x =
      η x • D.gradient η x + η x • D.gradient η x := by
    simpa only [pow_two] using D.biq
      ((hη x).mdifferentiableAt (by simp)) ((hη x).mdifferentiableAt (by simp))
  have g9s (v : TangentSpace (𝓡 n) x) : mvfderiv (𝓡 n) φ x v =
      2 * η x * w x ^ (2 * p - 2) * mvfderiv (𝓡 n) η x v +
      (2 * p - 2) * η x ^ 2 * w x ^ (2 * p - 3) * mvfderiv (𝓡 n) w x v := by
    rw [← D.aha]
    dsimp only [φ]
    rw [D.biq (((hη.pow 2) x).mdifferentiableAt (by simp))
      ((aoK x).mdifferentiableAt (by simp)), D.faD hw ar3, boi]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, D.aha,
      show 2 * p - 2 - 1 = 2 * p - 3 by ring]
    ring
  have hterm (i) :
      g.inner x (D.connection X x (g.orthonormalBasis x i))
        (D.connection (fun y => φ y • V y) x (g.orthonormalBasis x i)) =
      η x ^ 2 * w x ^ (2 * p - 2) *
        g.inner x (D.connection X x (g.orthonormalBasis x i))
          (D.connection V x (g.orthonormalBasis x i)) +
      (2 * η x * w x ^ (2 * p - 2)) *
        (mvfderiv (𝓡 n) η x (g.orthonormalBasis x i) *
          g.inner x (D.connection X x (g.orthonormalBasis x i)) (V x)) +
      ((2 * p - 2) * η x ^ 2 * w x ^ (2 * p - 3)) *
        (mvfderiv (𝓡 n) w x (g.orthonormalBasis x i) *
          g.inner x (D.connection X x (g.orthonormalBasis x i)) (V x)) := by
    change g.inner x (D.connection X x (g.orthonormalBasis x i))
      (D.connection (φ • V) x (g.orthonormalBasis x i)) = _
    rw [D.connection.isCovariantDerivativeOn.leibniz
      ((hV x).mdifferentiableAt (by simp)) ((hφ x).mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul, g9s]
    dsimp only [φ]
    ring
  change (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
    (D.connection (fun y => φ y • V y) x (g.orthonormalBasis x i))) = _
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, w]
theorem s1D (D : aO g)
    {V : (x : M) → TangentSpace (𝓡 n) x}
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% V))
    {η : M → ℝ} (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) (x : M) :
    let w := fun y => Real.sqrt (g.inner y (V y) (V y) + ε)
    (∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
      (D.connection (fun y => (η y ^ 2 * w y ^ (2 * p - 2)) • V y) x
        (g.orthonormalBasis x i))) =
      η x ^ 2 * w x ^ (2 * p - 2) *
        (∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
          (D.connection V x (g.orthonormalBasis x i))) +
      (2 * p - 2) * η x ^ 2 * w x ^ (2 * p - 2) *
        g.inner x (D.gradient w x) (D.gradient w x) +
      2 * η x * w x ^ (2 * p - 1) * g.inner x (D.gradient η x) (D.gradient w x) := by
  let Q := fun y => g.inner y (V y) (V y)
  let w := fun y => Real.sqrt (Q y + ε)
  let φ := fun y => η y ^ 2 * w y ^ (2 * p - 2)
  have hQ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ Q := hj4 hV
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := gmh hV hε
  have ar3 (y : M) : 0 < w y := goy (g := g) V hε y
  have dkF (y : M) : w y ^ 2 = Q y + ε :=
    Real.sq_sqrt (Real.sqrt_pos.mp (ar3 y)).le
  have hshift (y : M) : mvfderiv (𝓡 n) (fun z => Q z + ε) y =
      mvfderiv (𝓡 n) Q y := by
    simpa only [mvfderiv_const, add_zero] using
      mvfderiv_fun_add ((hQ y).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := ε))
  have eJt : D.gradient (fun y => Q y + ε) x = D.gradient Q x := by
    simp only [gradient, hshift]
  have oR := D.biq ((hw x).mdifferentiableAt (by simp))
    ((hw x).mdifferentiableAt (by simp))
  change D.gradient (fun y => w y * w y) x =
    w x • D.gradient w x + w x • D.gradient w x at oR
  simp only [← pow_two, dkF, eJt] at oR
  have boi : D.gradient (fun y => η y ^ 2) x =
      η x • D.gradient η x + η x • D.gradient η x := by
    simpa only [pow_two] using D.biq
      ((hη x).mdifferentiableAt (by simp)) ((hη x).mdifferentiableAt (by simp))
  have aoK := d3P hw ar3 (2 * p - 2)
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ := (hη.pow 2).mul aoK
  have kPm : w x ^ (2 * p - 2 - 1) * w x = w x ^ (2 * p - 2) := by
    rw [← Real.rpow_add_one (ar3 x).ne', sub_add_cancel]
  have hpow2 : w x ^ (2 * p - 2) * w x = w x ^ (2 * p - 1) := by
    rw [← Real.rpow_add_one (ar3 x).ne']
    congr 1
    ring
  change (∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
    (D.connection (fun y => φ y • V y) x (g.orthonormalBasis x i))) = _
  rw [D.s1W ((hV x).mdifferentiableAt (by simp))
    ((hφ x).mdifferentiableAt (by simp))]
  change φ x * _ + (1 / 2 : ℝ) * g.inner x (D.gradient φ x) (D.gradient Q x) = _
  calc
    _ = η x ^ 2 * w x ^ (2 * p - 2) *
        (∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
          (D.connection V x (g.orthonormalBasis x i))) +
        (2 * p - 2) * η x ^ 2 * (w x ^ (2 * p - 2 - 1) * w x) *
          g.inner x (D.gradient w x) (D.gradient w x) +
        2 * η x * (w x ^ (2 * p - 2) * w x) *
          g.inner x (D.gradient η x) (D.gradient w x) := by
      dsimp only [φ]
      rw [D.biq (((hη.pow 2) x).mdifferentiableAt (by simp))
        ((aoK x).mdifferentiableAt (by simp)), D.faD hw ar3,
        boi, oR]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [kPm, hpow2]
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT
variable {E : Type*} [Qe E] [Qn ℝ E]
private theorem sZG
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qc ℝ B x) (u v w : E) :
    fderiv ℝ (fun y => B y u v) x w = fderiv ℝ B x w u v := by
  have h := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
    (hasFDerivAt_const v x)
  simpa using congrArg (fun L => L w) h.fderiv
private theorem kOG
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hB : Qc ℝ B x) (hC : Qc ℝ C (f x))
    (hf : Qi ℝ ∞ f x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v))
    (a u v : E) :
    fderiv ℝ B x a u v =
      fderiv ℝ C (f x) (fderiv ℝ f x a) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        C (f x) (fderiv ℝ (fderiv ℝ f) x a u) (fderiv ℝ f x v) +
        C (f x) (fderiv ℝ f x u) (fderiv ℝ (fderiv ℝ f) x a v) := by
  have hD := (hf.fderiv_right
    (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hf' : Qw f (fderiv ℝ f x) x :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hc := hC.hasFDerivAt.comp x hf'
  have hd := (hc.clm_apply
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const u x))).clm_apply
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have heq : (fun y => B y u v) =ᶠ[𝓝 x]
      (fun y => C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) :=
    d7.mono fun y hy => hy u v
  rw [← sZG hB u v a, heq.fderiv_eq]
  simpa [add_comm, add_left_comm, add_assoc] using congrArg (fun L => L a) hd.fderiv
private theorem nZj
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hinv : (B x).IsInvertible) (u v w : E) :
    B x (ajp B x u v) w =
      (2⁻¹ : ℝ) * (fderiv ℝ B x u v w + fderiv ℝ B x v w u -
        fderiv ℝ B x w u v) := by
  have h := congrArg (fun L : E →L[ℝ] ℝ => L w)
    (hinv.self_apply_inverse (asL (fderiv ℝ B x) u v))
  simpa [ajp, asL] using h
theorem nZk
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hB : Qc ℝ B x) (hC : Qc ℝ C (f x))
    (aVs : (B x).IsInvertible) (aHi : (C (f x)).IsInvertible)
    (bB9 : ∀ u v, C (f x) u v = C (f x) v u)
    (hf : Qi ℝ ∞ f x) (hsurj : Function.Surjective (fderiv ℝ f x))
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) (u v : E) :
    fderiv ℝ f x (ajp B x u v) =
      fderiv ℝ (fderiv ℝ f) x u v +
        ajp C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  apply aHi.injective
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  rw [← d7.self_of_nhds, nZj aVs]
  simp only [map_add, add_apply]
  rw [nZj aHi]
  rw [kOG hB hC hf d7,
    kOG hB hC hf d7,
    kOG hB hC hf d7]
  have kJ := (hf.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    norm_cast)).eq u w
  rw [kJ]
  rw [bB9 (fderiv ℝ f x w), bB9 (fderiv ℝ f x u),
    bB9 (fderiv ℝ f x v)]
  have hs (a b : E) :
      fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ (fderiv ℝ f) x b a :=
    (hf.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      norm_cast)).eq a b
  rw [hs w v, hs v u, hs w u]
  ring
end PoincareMT
namespace PoincareMT.aF4
open PoincareMT
variable {E : Type*} [Qe E] [Qn ℝ E]
theorem sZH
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hB : Qc ℝ B x) (hC : Qc ℝ C (f x))
    (aVs : (B x).IsInvertible) (aHi : (C (f x)).IsInvertible)
    (_hBsymm : ∀ᶠ y in 𝓝 x, ∀ u v, B y u v = B y v u)
    (bB9 : ∀ᶠ y in 𝓝 (f x), ∀ u v, C y u v = C y v u)
    (hf : Qi ℝ ∞ f x) (hsurj : Function.Surjective (fderiv ℝ f x))
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v =
      fderiv ℝ f x (abq.aaZ B x u v) -
        abq.aaZ C (f x)
          (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  exact eq_sub_iff_add_eq.mpr
    (nZk hB hC aVs aHi
      bB9.self_of_nhds hf hsurj d7 u v).symm
theorem faU [FiniteDimensional ℝ E]
    {B C : E →L[ℝ] E →L[ℝ] ℝ} {D : E →L[ℝ] E}
    (hB : B.IsInvertible)
    (d7 : ∀ u v, B u v = C (D u) (D v)) : Function.Surjective D := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
  intro u v huv
  apply hB.injective
  ext w
  change D u = D v at huv
  rw [d7 u w, d7 v w, huv]
abbrev cYI (E : Type*) [Qe E] [Qn ℝ E] :=
  E →L[ℝ] E →L[ℝ] E
noncomputable def eop
    (z : cYI E ×
      (cYI E × (E →L[ℝ] E))) : cYI E :=
  (ContinuousLinearMap.compL ℝ E E E z.2.2).comp z.1 -
    (z.2.1).bilinearComp z.2.2 z.2.2
@[simp] theorem nZl
    (A B : cYI E) (D : E →L[ℝ] E) (u v : E) :
    eop (A, (B, D)) u v = D (A u v) - B (D u) (D v) := by
  rfl
theorem nZm
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hB : Qc ℝ B x) (hC : Qc ℝ C (f x))
    (aVs : (B x).IsInvertible) (aHi : (C (f x)).IsInvertible)
    (bB9 : ∀ u v, C (f x) u v = C (f x) v u)
    (hf : Qi ℝ ∞ f x) (hsurj : Function.Surjective (fderiv ℝ f x))
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) (u v : E) :
    eop
        (abq.aaZ B x,
          (abq.aaZ C (f x), fderiv ℝ f x)) u v =
      fderiv ℝ (fderiv ℝ f) x u v := by
  rw [nZl]
  rw [show (abq.aaZ B x) u v =
      ajp B x u v by rfl,
    show (abq.aaZ C (f x))
      (fderiv ℝ f x u) (fderiv ℝ f x v) =
      ajp C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) by rfl]
  have h := nZk
    hB hC aVs aHi bB9 hf hsurj d7 u v
  rw [h]
  abel
theorem kOH
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hB : Qc ℝ B x) (hC : Qc ℝ C (f x))
    (aVs : (B x).IsInvertible) (aHi : (C (f x)).IsInvertible)
    (bB9 : ∀ u v, C (f x) u v = C (f x) v u)
    (hf : Qi ℝ ∞ f x) (hsurj : Function.Surjective (fderiv ℝ f x))
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) :
    fderiv ℝ (fderiv ℝ f) x = eop
      (abq.aaZ B x,
        (abq.aaZ C (f x), fderiv ℝ f x)) := by
  ext u v
  exact (nZm hB hC aVs aHi bB9 hf hsurj d7 u v).symm
theorem kOg
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V)
    (hB : Ql ℝ ∞ B U) (hC : Ql ℝ ∞ C V)
    (aVs : ∀ x ∈ U, (B x).IsInvertible)
    (aHi : ∀ y ∈ V, (C y).IsInvertible)
    (bB9 : ∀ y ∈ V, ∀ u v, C y u v = C y v u)
    (hf : Ql ℝ ∞ f U) (hmap : MapsTo f U V)
    (hsurj : ∀ x ∈ U, Function.Surjective (fderiv ℝ f x))
    (d7 : ∀ x ∈ U, ∀ u v,
      B x u v = C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v))
    {x : E} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ f) x = eop
      (abq.aaZ B x,
        (abq.aaZ C (f x), fderiv ℝ f x)) := by
  exact kOH
    ((hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hC.contDiffAt (hV.mem_nhds (hmap hx))).differentiableAt (by simp))
    (aVs x hx) (aHi (f x) (hmap hx)) (bB9 (f x) (hmap hx))
    (hf.contDiffAt (hU.mem_nhds hx)) (hsurj x hx)
    (Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy => d7 y hy))
theorem kOI
    [CompleteSpace E] [FiniteDimensional ℝ E] :
    Jc ℝ ∞ (eop :
      cYI E × (cYI E × (E →L[ℝ] E)) → cYI E) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  change ContDiff ℝ ∞ (fun z : cYI E ×
      (cYI E × (E →L[ℝ] E)) =>
    z.2.2 (z.1 u v) - z.2.1 (z.2.2 u) (z.2.2 v))
  fun_prop
end PoincareMT.aF4
namespace PoincareMT.abq
variable {E : Type*} [Qe E] [Qn ℝ E]
theorem sS7 [CompleteSpace E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hB : Ql ℝ ∞ B U)
    (hinv : ∀ x ∈ U, (B x).IsInvertible) :
    Ql ℝ ∞ (aaZ B) U := by
  intro x hx
  exact (aOg
    ((hB x hx).contDiffAt (hU.mem_nhds hx)) (hinv x hx)).contDiffWithinAt
end PoincareMT.abq
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qm M] [Qz M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem sII
    (u : aeI D Ω) (lambda : ℝ)
    (bxu : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ = (1 + lambda) * ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ)
    {f : ℕ → aep D Ω}
    (hf : Tendsto (fun k => (f k : aeI D Ω)) atTop (𝓝 u))
    (h : aep D Ω) :
    Tendsto (fun k => ∫ x, g.inner x (D.gradient (f k) x) (D.gradient h x)
      ∂g.e6) atTop
      (𝓝 (lambda * ∫ x, h x * toL2 D Ω u x ∂g.e6)) := by
  have aCX : Tendsto (fun k => aEN D Ω (f k)) atTop (𝓝 (toL2 D Ω u)) := by
    simpa only [Function.comp_def, toL2_coe] using
      (toL2 D Ω).continuous.continuousAt.tendsto.comp hf
  have ht := (hf.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (h : aeI D Ω)))).sub
    (aCX.inner (𝕜 := ℝ) (tendsto_const_nhds (x := aEN D Ω h)))
  have hseq (k) : ⟪(f k : aeI D Ω), (h : aeI D Ω)⟫_ℝ -
      ⟪aEN D Ω (f k), aEN D Ω h⟫_ℝ =
      ∫ x, g.inner x (D.gradient (f k) x) (D.gradient h x) ∂g.e6 := by
    rw [UniformSpace.Completion.inner_coe, aep.inner_eq, bHM,
      d3v, add_sub_cancel_left]
  have hlim : ⟪u, (h : aeI D Ω)⟫_ℝ - ⟪toL2 D Ω u, aEN D Ω h⟫_ℝ =
      lambda * ∫ x, h x * toL2 D Ω u x ∂g.e6 := by
    rw [bxu, toL2_coe, e9V]
    ring
  simpa only [hseq, hlim] using ht
theorem jg7
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qs K) (hKs : K ⊆ e.source)
    (f h : aep D Ω) (hh : tsupport (h : M → ℝ) ⊆ e '' K) :
    (∫ y, g.inner y (D.gradient f y) (D.gradient h y) ∂g.e6) =
      ∫ x in K, g.inner (e x) (D.gradient f (e x)) (D.gradient h (e x)) *
        g.zR e x := by
  rw [← g8C (g := g) e he hei hK hKs
    (D.bsj f.smooth h.smooth).measurable]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [D.bVB (fun ht => hy (hh ht)), map_zero]
theorem kKS
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qs K) (hKs : K ⊆ e.source)
    (v : Lp ℝ 2 g.e6) (h : aep D Ω)
    (hh : tsupport (h : M → ℝ) ⊆ e '' K) :
    (∫ y, h y * v y ∂g.e6) =
      ∫ x in K, h (e x) * v (e x) * g.zR e x := by
  calc
    _ = ∫ y in e '' K, h y * v y ∂g.e6 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hh ht)), zero_mul]
    _ = _ := g8C (g := g) e he hei hK hKs
      (h.smooth.continuous.measurable.mul (Lp.stronglyMeasurable v).measurable)
private theorem g8D {K : Set (Qa ℝ (Fin n))}
    (hK : Qs K) {F : Qa ℝ (Fin n) → ℝ} (hF : Qo F K) :
    MemLp F 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  exact MemLp.of_bound (hF.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx)
theorem sIJ
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qs K) (hKs : K ⊆ e.source)
    (u : aeI D Ω) (lambda : ℝ)
    (bxu : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ = (1 + lambda) * ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ)
    {φ : Qa ℝ (Fin n) → ℝ} (hφ : Jc ℝ ∞ φ)
    (hc : Qq φ) (hs : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω)
    (hφK : tsupport φ ⊆ K) :
    (∫ x in K, ∑ i, ∑ j, as3 g e x i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      lambda * ∫ x in K, φ x * toL2 D Ω u (e x) * g.zR e x := by
  let T (j : Fin n) := bl6 (D := D) (Ω := Ω) e he hei hK hKs
    (EuclideanSpace.single j 1)
  let ψ (i j : Fin n) (x : Qa ℝ (Fin n)) :=
    as3 g e x i j * fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hψ (i j : Fin n) : MemLp (ψ i j) 2 (volume.restrict K) :=
    g8D hK (((b4z e he hei i j).continuousOn.mono
      hKs).mul (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn))
  have hint (w : aeI D Ω) (i j : Fin n) :
      Integrable (fun x => T j w x * ψ i j x) (volume.restrict K) :=
    (Lp.memLp (T j w)).integrable_mul (hψ i j)
  have heq (w : aeI D Ω) :
      (∫ x in K, ∑ i, ∑ j, as3 g e x i j * T j w x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∑ i, ∑ j, ∫ x in K, T j w x * ψ i j x := by
    calc
      _ = ∫ x in K, ∑ i, ∑ j, T j w x * ψ i j x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          dsimp [ψ]
          ring
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint w i j))]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hint w i j)
  obtain ⟨f, hf, -⟩ := gmq u
  have hlim (i j : Fin n) := Poincare.Analysis.Elliptic.gmr
    ((T j).continuous.continuousAt.tendsto.comp hf) (hψ i j)
  have hsum := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hlim i j
  let h : aep D Ω := aep.dj7 e hei φ hφ hc hs
  have hh : tsupport (h : M → ℝ) ⊆ e '' K :=
    (dj8 e hc (hs.trans inter_subset_left)).trans
      (image_mono hφK)
  have hseq (k : ℕ) :
      (∫ x in K, ∑ i, ∑ j, as3 g e x i j * T j (f k) x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ y, g.inner y (D.gradient (f k) y) (D.gradient h y) ∂g.e6 := by
    rw [jg7 e he hei hK hKs (f k) h hh]
    have hae : ∀ᵐ x ∂volume.restrict K, ∀ j : Fin n,
        T j (f k) x = fderiv ℝ (fun y => f k (e y)) x (EuclideanSpace.single j 1) := by
      apply ae_all_iff.mpr
      intro j
      change (bl6 (D := D) (Ω := Ω) e he hei hK hKs _ (f k : aeI D Ω) :
        Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict K] _
      rw [gmo]
      exact aep.d3u e he hK hKs _ (f k)
    apply integral_congr_ae
    filter_upwards [hae, ae_restrict_mem hK.measurableSet] with x hx hxK
    simp_rw [hx]
    have hd := (aep.jg8 (D := D)
      e hei φ hφ hc hs (hKs hxK)).fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (fun y => h (e y)) x = fderiv ℝ φ x at hd
    rw [← hd, ← jg5 e he hei
      (f k) h (hKs hxK), mul_comm]
  have hsum' : Tendsto (fun k =>
      ∫ y, g.inner y (D.gradient (f k) y) (D.gradient h y) ∂g.e6) atTop
      (𝓝 (∫ x in K, ∑ i, ∑ j, as3 g e x i j * T j u x *
        fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
    rw [heq]
    exact hsum.congr' (Eventually.of_forall fun k => (heq (f k)).symm.trans (hseq k))
  have hright : (∫ y, h y * toL2 D Ω u y ∂g.e6) =
      ∫ x in K, φ x * toL2 D Ω u (e x) * g.zR e x := by
    rw [kKS e he hei hK hKs (toL2 D Ω u) h hh]
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    dsimp only
    rw [show h (e x) = φ x from aep.jg9 e hei φ hφ hc hs (hKs hx)]
  have zQ := sII u lambda bxu hf h
  rw [hright] at zQ
  exact tendsto_nhds_unique hsum' zQ
theorem sIK
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K O : Set (Qa ℝ (Fin n))} (hK : Qs K)
    (hKs : K ⊆ e.source) (hOK : O ⊆ K) (hOΩ : e '' O ⊆ Ω)
    (u : aeI D Ω) (lambda : ℝ)
    (bxu : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ = (1 + lambda) * ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ)
    {φ : Qa ℝ (Fin n) → ℝ} (hφ : Jc ℝ ∞ φ)
    (hc : Qq φ) (hs : tsupport φ ⊆ O) :
    (∫ x in O, ∑ i, ∑ j, as3 g e x i j *
      bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x in O, (lambda * g.zR e x) * toL2 D Ω u (e x) * φ x := by
  have hs' : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω :=
    fun x hx => ⟨hKs (hOK (hs hx)), hOΩ (mem_image_of_mem e (hs hx))⟩
  have hcompact := sIJ e he hei hK hKs u lambda bxu
    hφ hc hs' (hs.trans hOK)
  have hleft : (∫ x in K, ∑ i, ∑ j, as3 g e x i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      ∫ x in O, ∑ i, ∑ j, as3 g e x i j *
        bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u x *
        fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    calc
      _ = ∫ x in O, ∑ i, ∑ j, as3 g e x i j *
          bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
          fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hOK
        intro x hx
        have hd (i : Fin n) : fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
            (fun ht => hx.2 (hs (tsupport_fderiv_apply_subset ℝ _ ht)))
        simp only [hd, mul_zero, Finset.sum_const_zero]
      _ = _ := by
        have hae : ∀ᵐ x ∂volume.restrict O, ∀ j : Fin n,
            bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u x =
              bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x := by
          apply ae_all_iff.mpr
          intro j
          exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
            (by simpa only [one_smul] using Measure.restrict_mono hOK (le_refl volume)) _
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        simp only [hx]
  have hright : (∫ x in K, φ x * toL2 D Ω u (e x) * g.zR e x) =
      ∫ x in O, φ x * toL2 D Ω u (e x) * g.zR e x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hOK
    intro x hx
    simp only [image_eq_zero_of_notMem_tsupport (fun ht => hx.2 (hs ht)), zero_mul]
  rw [hleft, hright] at hcompact
  rw [hcompact, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
private theorem tnJ (g : RiemannianMetric n M)
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    Matrix.PosDef (as3 g e x) := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, fun v hv => ?_⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa only [star_trivial] using eIf (g := g) e he hei hx j i
  · let w : Qa ℝ (Fin n) := WithLp.toLp 2 v
    have hw : w ≠ 0 := by
      intro h
      apply hv
      exact congrArg WithLp.ofLp h
    have hpos := eIg (g := g) e he hei hx w hw
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
      w, WithLp.ofLp_toLp, mul_left_comm, mul_assoc] using hpos
private theorem dlh (g : RiemannianMetric n M)
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    Ql ℝ ∞ (g.zR e) e.source := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  intro x hx
  exact (g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx))
    (hD.mfderiv_injective hx)).1.contDiffWithinAt
theorem tny [NeZero n] [T2Space M]
    (g : RiemannianMetric n M) {Ω : Set M}
    (S : Poincare.Manifold.auB n Ω) (x : closure Ω) :
    ∃ (e : Qg (Qa ℝ (Fin n)) M)
      (V : Set (Qa ℝ (Fin n))),
      (x : M) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
      Qs (closure V) ∧ closure V ⊆ e.source ∧
      Qj (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) ∧
      ∀ lambda : ℝ,
        ∃ B : Poincare.Analysis.Sobolev.aOi.apg n univ,
          EqOn B.a (as3 g e) V ∧
          EqOn B.c (fun z => -lambda * g.zR e z) V := by
  obtain ⟨e, hx, he, hei, hflat⟩ := S.snz x
  obtain ⟨V, hV, hxV, hVc, hVs, B, hBA, hBρ⟩ :=
    Poincare.Analysis.Elliptic.gm9 e.open_source
      (isCompact_singleton (x := e.symm x))
      (singleton_subset_iff.mpr (e.map_target hx))
      (as3 g e) (g.zR e)
      (b4z e he hei)
      (fun z hz => tnJ g e he hei hz) (dlh g e he hei)
  refine ⟨e, V, hx, hxV (mem_singleton _), hV, hVc, hVs, he, hei,
    fun z hz => (hflat z hz).2.1, fun lambda => ?_⟩
  let tnK : Poincare.Analysis.Sobolev.aOi.apg n univ :=
    { B with
      c := fun z => -lambda * B.c z
      d3A := contDiff_const.mul B.d3A }
  refine ⟨tnK, hBA, ?_⟩
  intro z hz
  exact congrArg (-lambda * ·) (hBρ hz)
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter UniformSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet.Boundary
private def dyN {X : Type*} [Qm X]
    {μ : Measure X} {K : Set X} (hK : Qx K) :
    Lp ℝ 2 (μ.restrict K) →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((memLp_indicator_iff_restrict hK).mpr (Lp.memLp f)).toLp
        (K.indicator f)
      map_add' := by
        intro f g
        apply Lp.ext
        grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
        exact ((ae_restrict_iff' hK).mp (Lp.coeFn_add f g)).mono fun x hx => by
          by_cases h : x ∈ K
          · simp only [indicator_of_mem h, hx h, Pi.add_apply]
          · simp only [Pi.add_apply, indicator_of_notMem h, add_zero]
      map_smul' := by
        intro c f
        apply Lp.ext
        grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
        exact ((ae_restrict_iff' hK).mp (Lp.coeFn_smul c f)).mono fun x hx => by
          by_cases h : x ∈ K
          · simp only [indicator_of_mem h, hx h, Pi.smul_apply, RingHom.id_apply]
          · simp only [indicator_of_notMem h, smul_zero, Pi.smul_apply] }
    1 (fun f => by
      change ‖((memLp_indicator_iff_restrict hK).mpr (Lp.memLp f)).toLp _‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hK, Lp.norm_def, one_mul])
private theorem n89 {X : Type*} [Qm X]
    {μ : Measure X} {K : Set X} (hK : Qx K)
    (f : Lp ℝ 2 (μ.restrict K)) :
    (dyN hK f : X → ℝ) =ᵐ[μ] K.indicator f := by
  exact ((memLp_indicator_iff_restrict hK).mpr (Lp.memLp f)).coeFn_toLp
private def gp6 {X : Type*} [Qm X] {μ : Measure X}
    (a : X → ℝ) (ha : AEStronglyMeasurable a μ) (C : ℝ)
    (hC : ∀ x, ‖a x‖ ≤ C) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  have hm (f : Lp ℝ 2 μ) : MemLp (fun x => a x * f x) 2 μ :=
    (Lp.memLp f).of_le_mul (ha.mul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  exact LinearMap.mkContinuous
    { toFun := fun f => (hm f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    C (fun f => Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(hm f).coeFn_toLp] with x hx
      change ‖((hm f).toLp _) x‖ ≤ C * ‖f x‖
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
private theorem kTm {X : Type*} [Qm X] {μ : Measure X}
    (a : X → ℝ) (ha : AEStronglyMeasurable a μ) (C : ℝ)
    (hC : ∀ x, ‖a x‖ ≤ C) (f : Lp ℝ 2 μ) :
    (gp6 a ha C hC f : X → ℝ) =ᵐ[μ] fun x => a x * f x := by
  have hm : MemLp (fun x => a x * f x) 2 μ :=
    (Lp.memLp f).of_le_mul (ha.mul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  exact hm.coeFn_toLp
variable {n : ℕ} {M : Type*} [Qb M]
  [Qm M] [Qz M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
variable (e : Qg (Qa ℝ (Fin n)) M)
  (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
  (χ : M → ℝ) (hχ : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
  (hc : Qq χ) (hs : tsupport χ ⊆ e.target)
include hc hs in
omit [Qm M] [Qz M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M] in
private theorem fGO : Qs (e.symm '' tsupport χ) :=
  hc.isCompact.image_of_continuousOn (e.symm.continuousOn.mono hs)
include hs in
omit [Qm M] [Qz M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M] in
private theorem gp8 : e.symm '' tsupport χ ⊆ e.source := by
  rintro z ⟨y, hy, rfl⟩
  exact e.map_target (hs hy)
private def bOF : Lp ℝ 2 g.e6 →L[ℝ]
    Lp ℝ 2 (volume : Measure (Qa ℝ (Fin n))) := by
  let a := azX e χ
  have ha := (eo5 e he hχ hc hs).continuous
  have hac := dN8 e hc hs
  let C := (hac.exists_bound_of_continuous ha).choose
  have hC := (hac.exists_bound_of_continuous ha).choose_spec
  exact (gp6 a ha.aestronglyMeasurable C hC).comp
    ((dyN (fGO e χ hc hs).measurableSet).comp
      (g.g8E e he hei (fGO e χ hc hs)
        (gp8 e χ hs)))
private theorem n9a (u : Lp ℝ 2 g.e6) :
    (bOF e he hei χ hχ hc hs u : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume] azX e (fun y => χ y * u y) := by
  let a := azX e χ
  have ha := (eo5 e he hχ hc hs).continuous
  have hac := dN8 e hc hs
  let C := (hac.exists_bound_of_continuous ha).choose
  have hC := (hac.exists_bound_of_continuous ha).choose_spec
  let K := e.symm '' tsupport χ
  have hK := fGO e χ hc hs
  let P := g.g8E e he hei hK (gp8 e χ hs)
  change (gp6 a ha.aestronglyMeasurable C hC
    (dyN hK.measurableSet (P u)) : Qa ℝ (Fin n) → ℝ) =ᵐ[volume] _
  filter_upwards [kTm a ha.aestronglyMeasurable C hC
      (dyN hK.measurableSet (P u)), n89 hK.measurableSet (P u),
    (ae_restrict_iff' hK.measurableSet).mp
      (g.nSS e he hei hK (gp8 e χ hs) u)]
    with z hz hzero hP
  rw [hz, hzero]
  by_cases hsource : z ∈ e.source
  · rw [b9z e _ hsource]
    change azX e χ z * K.indicator (P u) z = _
    rw [b9z e χ hsource]
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK, hP hzK]
    · have hχz : χ (e z) = 0 := image_eq_zero_of_notMem_tsupport
        (fun hz => hzK ⟨e z, hz, e.left_inv hsource⟩)
      rw [hχz, zero_mul, zero_mul]
  · simp only [a, azX, indicator_of_notMem hsource, zero_mul]
private theorem tnD (f : aep D Ω) :
    (bOF e he hei χ hχ hc hs (aEN D Ω f) :
      Qa ℝ (Fin n) → ℝ) =ᵐ[volume] azX e (f.a2G χ hχ) := by
  have hK := fGO e χ hc hs
  filter_upwards [n9a e he hei χ hχ hc hs (aEN D Ω f),
    (ae_restrict_iff' hK.measurableSet).mp
      (g.e9T e he hei hK (gp8 e χ hs)
        f.memLp.coeFn_toLp)] with z hz hrep
  rw [hz]
  by_cases hsource : z ∈ e.source
  · rw [b9z e _ hsource, b9z e _ hsource,
      aep.kTn]
    by_cases hχz : e z ∈ tsupport χ
    · exact congrArg (χ (e z) * ·) (hrep ⟨e z, hχz, e.left_inv hsource⟩)
    · rw [image_eq_zero_of_notMem_tsupport hχz, zero_mul, zero_mul]
  · simp only [azX, indicator_of_notMem hsource]
private def jm9 (v : Qa ℝ (Fin n)) :
    aep D Ω →L[ℝ] Lp ℝ 2 (volume : Measure (Qa ℝ (Fin n))) :=
  (dyN (fGO e χ hc hs).measurableSet).comp
    ((aep.nSM e he hei (fGO e χ hc hs)
      (gp8 e χ hs) v).comp (hD9 D Ω χ hχ hc))
private theorem tnE (v : Qa ℝ (Fin n))
    (f : aep D Ω) :
    (jm9 e he hei χ hχ hc hs v f : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume] fun z => fderiv ℝ (azX e (f.a2G χ hχ)) z v := by
  have hK := fGO e χ hc hs
  have hKs := gp8 e χ hs
  let F := f.a2G χ hχ
  have hFs : tsupport (F : M → ℝ) ⊆ e.target :=
    (f.fGL χ hχ).trans hs
  have hUs : tsupport (azX e F) ⊆ e.symm '' tsupport χ :=
    (fb0 e F.hasCompactSupport hFs).trans
      (image_mono (f.fGL χ hχ))
  filter_upwards [n89 hK.measurableSet
      (aep.e9S e he hK hKs v F),
    (ae_restrict_iff' hK.measurableSet).mp
      (aep.d3u e he hK hKs v F)] with z hz hd
  change (dyN hK.measurableSet
    (aep.e9S e he hK hKs v F)) z = _
  rw [hz]
  by_cases hzK : z ∈ e.symm '' tsupport χ
  · rw [indicator_of_mem hzK, hd hzK]
    exact congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L v)
      (hE4 e F (hKs hzK)).fderiv_eq.symm
  · rw [indicator_of_notMem hzK]
    have hd0 : fderiv ℝ (azX e F) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => hzK (hUs (tsupport_fderiv_subset ℝ hz)))
    change 0 = fderiv ℝ (azX e F) z v
    rw [hd0, zero_apply]
private def bOG (v : Qa ℝ (Fin n)) :
    aeI D Ω →L[ℝ] Lp ℝ 2 (volume : Measure (Qa ℝ (Fin n))) :=
  (jm9 e he hei χ hχ hc hs v).extend Completion.toComplL
private theorem tnF (v : Qa ℝ (Fin n))
    (f : aep D Ω) :
    bOG e he hei χ hχ hc hs v (f : aeI D Ω) =
      jm9 e he hei χ hχ hc hs v f :=
  (jm9 e he hei χ hχ hc hs v).extend_eq
    Completion.denseRange_coe (Completion.isUniformInducing_coe _) f
include he hei hχ hc hs in
theorem fGM [NeZero n]
    (hflat : ∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) (u : aeI D Ω) :
    Poincare.Analysis.Sobolev.Weak.aLR 2
      (azX e (fun y => χ y * toL2 D Ω u y))
      {z : Qa ℝ (Fin n) | 0 < z 0} volume := by
  let H : Set (Qa ℝ (Fin n)) := {z | 0 < z 0}
  have hH : IsOpen H := isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
  let R := LpToLpRestrictCLM (Qa ℝ (Fin n)) ℝ ℝ volume 2 H
  let V := (R.comp (bOF e he hei χ hχ hc hs)).comp (toL2 D Ω)
  let G (i : Fin n) := R.comp (bOG (D := D) (Ω := Ω)
    e he hei χ hχ hc hs (EuclideanSpace.single i 1))
  let F := azX e (fun y => χ y * toL2 D Ω u y)
  have hV : (V u : Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict H] F :=
    (LpToLpRestrictCLM_coeFn ℝ H _).trans
      (ae_restrict_of_ae (n9a e he hei χ hχ hc hs (toL2 D Ω u)))
  obtain ⟨f, hf, -⟩ := gmq u
  let φ (j : ℕ) := azX e ((f j).a2G χ hχ)
  have hφc (j : ℕ) : Qq (φ j) :=
    dN8 e ((f j).a2G χ hχ).hasCompactSupport
      (((f j).fGL χ hχ).trans hs)
  have hφs (j : ℕ) : Jc ℝ ∞ (φ j) :=
    eo5 e he ((f j).a2G χ hχ).smooth
      ((f j).a2G χ hχ).hasCompactSupport
      (((f j).fGL χ hχ).trans hs)
  have hφH (j : ℕ) : tsupport (φ j) ⊆ H := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := fb0 e
      ((f j).a2G χ hχ).hasCompactSupport
      (((f j).fGL χ hχ).trans hs) hz
    have hyt := hs ((f j).fGL χ hχ hy)
    apply (hflat _ (e.map_target hyt)).mp
    rw [e.right_inv hyt]
    exact ((f j).a2G χ hχ).support_subset hy
  have hVj (j : ℕ) : (V (f j : aeI D Ω) : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict H] φ j := by
    change (R (bOF e he hei χ hχ hc hs (toL2 D Ω (f j : aeI D Ω))) :
      Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict H] _
    rw [toL2_coe]
    exact (LpToLpRestrictCLM_coeFn ℝ H _).trans
      (ae_restrict_of_ae (tnD e he hei χ hχ hc hs (f j)))
  have hGj (i : Fin n) (j : ℕ) :
      (G i (f j : aeI D Ω) : Qa ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict H] fun z => fderiv ℝ (φ j) z (EuclideanSpace.single i 1) := by
    change (R (bOG e he hei χ hχ hc hs (EuclideanSpace.single i 1)
      (f j : aeI D Ω)) : Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict H] _
    rw [tnF]
    exact (LpToLpRestrictCLM_coeFn ℝ H _).trans
      (ae_restrict_of_ae (tnE e he hei χ hχ hc hs
        (EuclideanSpace.single i 1) (f j)))
  have hVl : Tendsto (fun j => V (f j : aeI D Ω)) atTop (𝓝 (V u)) :=
    V.continuous.continuousAt.tendsto.comp hf
  have hGl (i : Fin n) : Tendsto (fun j => G i (f j : aeI D Ω)) atTop (𝓝 (G i u)) :=
    (G i).continuous.continuousAt.tendsto.comp hf
  have aaj (i : Fin n) : Poincare.Analysis.Sobolev.Weak.aaK
      i (G i u) F H := by
    intro ψ hψ hψc hψH
    have hw := Poincare.Analysis.Elliptic.kKO i hVl (hGl i)
      (fun j θ hθ hθc hθH => ?_) ψ hψ hψc hψH
    · exact (integral_congr_ae (hV.mul EventuallyEq.rfl)).symm.trans hw
    · calc
        _ = ∫ z in H, φ j z * fderiv ℝ θ z (EuclideanSpace.single i 1) :=
          integral_congr_ae ((hVj j).mul EventuallyEq.rfl)
        _ = -(∫ z in H, fderiv ℝ (φ j) z (EuclideanSpace.single i 1) * θ z) :=
          Poincare.Analysis.Elliptic.fDN hH (hφs j).contDiffOn
            (EuclideanSpace.single i 1) hθ hθc hθH
        _ = _ := congrArg Neg.neg (integral_congr_ae ((hGj i j).mul EventuallyEq.rfl)).symm
  let w : Poincare.Analysis.Sobolev.Weak.aLN 2 F H :=
    { memLp := (Lp.memLp (V u)).ae_eq hV
      ak8 := fun z => WithLp.toLp 2 (fun i => G i u z)
      aJC := fun i => Lp.memLp (G i u)
      aWg := aaj }
  refine ⟨w.aDZ, w, φ, hφs, hφc, hφH, ?_, ?_⟩
  · have hl := hVl.edist (tendsto_const_nhds (x := V u))
    simp only [edist_self] at hl
    apply hl.congr'
    exact Eventually.of_forall fun j => by
      change edist (V (f j : aeI D Ω)) (V u) =
        eLpNorm (fun z => φ j z - F z) 2 (volume.restrict H)
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae ((hVj j).sub hV)
  · intro i
    have hl := (hGl i).edist (tendsto_const_nhds (x := G i u))
    simp only [edist_self] at hl
    apply hl.congr'
    exact Eventually.of_forall fun j => by
      change edist (G i (f j : aeI D Ω)) (G i u) =
        eLpNorm (fun z => fderiv ℝ (φ j) z (EuclideanSpace.single i 1) - G i u z)
          2 (volume.restrict H)
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae ((hGj i j).sub EventuallyEq.rfl)
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qm M] [Qz M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
variable (D : aO g) (Ω : Set M) (hn : 0 < n)
  (hΩ : IsOpen Ω) (hc : Qs (closure Ω))
include hn hΩ hc
theorem n8T : IsCompactOperator (toDomainL2 D Ω) :=
  (tm2 D Ω hn hΩ hc).clm_comp
    (LpToLpRestrictCLM M ℝ ℝ g.e6 2 Ω)
theorem n8S : IsCompactOperator (buZ D Ω) :=
  (n8T D Ω hn hΩ hc).comp_clm (ceE D Ω)
abbrev a5g := Poincare.Analysis.Dirichlet.fGK.dlg (buZ D Ω)
def aWc : HilbertBasis (a5g D Ω) ℝ (Lp ℝ 2 (g.e6.restrict Ω)) :=
  Poincare.Analysis.Dirichlet.fGK.jm6 (buZ D Ω)
    (n8S D Ω hn hΩ hc)
    kS9 (tl5 hΩ hc)
theorem jm7 (i : a5g D Ω) :
    buZ D Ω (aWc D Ω hn hΩ hc i) =
      i.1.1 • aWc D Ω hn hΩ hc i :=
  Poincare.Analysis.Dirichlet.fGK.tm3 _ _ _ _ i
theorem jhX (f : Lp ℝ 2 (g.e6.restrict Ω))
    (i : a5g D Ω) :
    (aWc D Ω hn hΩ hc).repr (buZ D Ω f) i =
      i.1.1 * (aWc D Ω hn hΩ hc).repr f i := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ← kS9.isSymmetric.apply_clm,
    jm7, real_inner_smul_left]
def eigenvalue (i : a5g D Ω) : ℝ := (1 - i.1.1) / i.1.1
omit hn hΩ hc in
theorem kL3 (i : a5g D Ω) :
    i.1.1 * (1 + eigenvalue D Ω i) = 1 := by
  dsimp [eigenvalue]
  field_simp [i.1.2.1]
  ring
theorem n7U (i : a5g D Ω) : 0 ≤ eigenvalue D Ω i := by
  have hne := (aWc D Ω hn hΩ hc).orthonormal.ne_zero i
  have he := jm7 D Ω hn hΩ hc i
  exact div_nonneg (sub_nonneg.mpr (tm0 hne he))
    (tmZ hΩ hc hne he).le
def eKl (i : a5g D Ω) : aeI D Ω :=
  (i.1.1)⁻¹ • ceE D Ω (aWc D Ω hn hΩ hc i)
theorem toDomainL2_energyEigenfunction (i : a5g D Ω) :
    toDomainL2 D Ω (eKl D Ω hn hΩ hc i) = aWc D Ω hn hΩ hc i :=
  n8W i.1.2.1 (jm7 D Ω hn hΩ hc i)
theorem n8X (i : a5g D Ω) (v : aeI D Ω) :
    ⟪eKl D Ω hn hΩ hc i, v⟫_ℝ =
      (1 + eigenvalue D Ω i) *
        ⟪toL2 D Ω (eKl D Ω hn hΩ hc i), toL2 D Ω v⟫_ℝ :=
  tm1 hΩ.measurableSet i.1.2.1
    (jm7 D Ω hn hΩ hc i) v
end PoincareMT.aO.Dirichlet
end
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qm M] [Qz M] [T3Space M]
  [Qf (Qa ℝ (Fin (n + 1))) M]
  [Qh (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M}
theorem su4 (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} (hab : a < b) (hc : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x ∈ f ⁻¹' Icc a b,
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) :
    let U := g.ahS hf
    (∫ x in f ⁻¹' Icc a b, D.eHi f x ∂g.e6) =
      (∫ z, D.a3M f (aai f U b z)
        ∂g.awL hf U (g.atu hf) b) -
      ∫ z, D.a3M f (aai f U a z)
        ∂g.awL hf U (g.atu hf) a := by
  let U := g.ahS hf
  have hUq : (U : Set M) ⊆ {x | 0 < D.aiZ f x} := by
    intro x hx
    change 0 < Real.sqrt (D.aiZ f x) at hx
    exact Real.sqrt_pos.mp hx
  apply g.ty7 hf U (g.atu hf)
    hab hc (fun x hx => (g.cx4 hf x).mpr (hreg x hx))
    ((D.kG8 hf).mono hUq)
    ((D.nNR hf).mono hUq)
  intro η hη _ hηs
  have hs : tsupport (η ∘ f) ⊆ f ⁻¹' Icc a b :=
    (tsupport_comp_subset_preimage η hf.continuous).trans
      (preimage_mono (hηs.trans Ioo_subset_Icc_self))
  have hηc : HasCompactSupport (η ∘ f) :=
    HasCompactSupport.intro
      (hc.of_isClosed_subset (isClosed_tsupport (η ∘ f)) hs)
      (fun x hx => image_eq_zero_of_notMem_tsupport hx)
  have hq : ∀ x ∈ tsupport (η ∘ f),
      0 < g.inner x (D.gradient f x) (D.gradient f x) := by
    intro x hx
    exact hUq ((g.cx4 hf x).mpr (hreg x (hs hx)))
  exact D.sqM hf hη hηc hq
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qh (𝓡 n) ∞ M] in
private theorem tzl {φ q : M → ℝ}
    (hφ : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hq : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    (hreg : ∀ x ∈ tsupport φ, 0 < q x) :
    Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => φ x / Real.sqrt (q x)) := by
  intro x
  by_cases hx : x ∈ tsupport φ
  · simpa only [div_eq_mul_inv, Function.comp_apply, Pi.mul_def] using (hφ x).mul
      (((Real.contDiffAt_sqrt (hreg x hx).ne').contMDiffAt.comp x (hq x)).inv₀
        (Real.sqrt_pos.2 (hreg x hx)).ne')
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]
private theorem tzm (D : aO g)
    {φ q : M → ℝ} (hφ : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hq : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    (hreg : ∀ x ∈ tsupport φ, 0 < q x)
    (x : M) (v : Qd (𝓡 n) x) :
    g.inner x (D.gradient (fun y => φ y / Real.sqrt (q y)) x) v =
      g.inner x (D.gradient φ x) v / Real.sqrt (q x) -
        φ x * g.inner x (D.gradient q x) v / (2 * q x * Real.sqrt (q x)) := by
  by_cases hx : x ∈ tsupport φ
  · have hr := hreg x hx
    have hs := (Real.sqrt_pos.2 hr).ne'
    have hsmooth : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => (Real.sqrt (q y))⁻¹) x :=
      ((Real.contDiffAt_sqrt hr.ne').contMDiffAt.comp x (hq x)).inv₀ hs
    have hd := (Real.hasDerivAt_sqrt hr.ne').inv hs
    have hg := D.cx0 ((hq x).mdifferentiableAt (by simp)) hd.differentiableAt
    rw [hd.deriv] at hg
    change D.gradient (fun y => (Real.sqrt (q y))⁻¹) x = _ at hg
    simp only [div_eq_mul_inv]
    rw [D.biq ((hφ x).mdifferentiableAt (by simp))
      (hsmooth.mdifferentiableAt (by simp))]
    rw [hg]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have hsq := Real.sq_sqrt hr.le
    field_simp
    rw [hsq]
    ring
  · have hsub : tsupport (fun y => φ y / Real.sqrt (q y)) ⊆ tsupport φ := by
      apply closure_mono
      simp only [Function.support_div]
      exact inter_subset_left
    rw [D.bVB (fun h => hx (hsub h)),
      D.bVB hx, image_eq_zero_of_notMem_tsupport hx]
    simp
variable [Qm M] [Qz M] [T3Space M]
theorem tzj (D : aO g)
    {φ f : M → ℝ} (hφ : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hc : Qq φ)
    (hreg : ∀ x ∈ tsupport φ, 0 < D.aiZ f x) :
    (∫ x, φ x * D.a3M f x +
      g.inner x (D.gradient φ x) (D.gradient f x) / Real.sqrt (D.aiZ f x)
      ∂g.e6) = 0 := by
  let w := fun x => φ x / Real.sqrt (D.aiZ f x)
  have hw := tzl hφ (D.gkY hf) hreg
  have hwc : Qq w := by
    simpa only [w, div_eq_mul_inv, Pi.mul_def] using hc.mul_right
  have hi := D.kGp hw hf hwc
  have heq (x : M) :
      φ x * D.a3M f x +
        g.inner x (D.gradient φ x) (D.gradient f x) / Real.sqrt (D.aiZ f x) =
      w x * D.laplacian f x + g.inner x (D.gradient w x) (D.gradient f x) := by
    rw [tzm D hφ (D.gkY hf) hreg]
    by_cases hx : x ∈ tsupport φ
    · rw [D.jof hf x (hreg x hx)]
      dsimp only [w]
      field_simp
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx, w]
  simp_rw [heq]
  rw [integral_add (D.c67 hw hf hwc)
    (D.c66 hw hf hwc), hi]
  ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem suX (D : aO g)
    {f : M → ℝ} {x : M} (hreg : 0 < D.aiZ f x)
    (v : Qd (𝓡 n) x) :
    g.inner x (D.gradient f x) (D.dL8 f x v) = 0 := by
  unfold dL8 aGW
  simp only [map_sub, map_smul, smul_apply, smul_eq_mul]
  change g.inner x (D.gradient f x) v -
    ((Real.sqrt (D.aiZ f x))⁻¹ * g.inner x (D.gradient f x) v) *
      ((Real.sqrt (D.aiZ f x))⁻¹ * D.aiZ f x) = 0
  have hs := Real.sq_sqrt hreg.le
  have hr := (Real.sqrt_pos.2 hreg).ne'
  field_simp
  rw [hs]
  ring
noncomputable def dlB (D : aO g) (f h : M → ℝ) (x : M) : ℝ :=
  (g.inner x (D.gradient h x) (D.gradient f x) +
    h x * (D.laplacian f x -
      g.inner x (D.gradient (D.aiZ f) x) (D.gradient f x) / (2 * D.aiZ f x))) /
    D.aiZ f x
theorem kVB (D : aO g)
    {f h : M → ℝ} {x : M} (hx : x ∉ tsupport h) : D.dlB f h x = 0 := by
  simp [dlB, D.bVB hx,
    image_eq_zero_of_notMem_tsupport hx]
theorem joo (D : aO g) (f h : M → ℝ) :
    tsupport (D.dlB f h) ⊆ tsupport h := by
  apply closure_minimal _ (isClosed_tsupport h)
  intro x hx
  by_contra hxh
  exact hx (D.kVB hxh)
theorem kVC (D : aO g)
    {f h : M → ℝ} (hc : Qq h) :
    Qq (D.dlB f h) :=
  hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (D.joo f h)
theorem kVD (D : aO g)
    {f h : M → ℝ} (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x ∈ tsupport h, 0 < D.aiZ f x) :
    Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (D.dlB f h) := by
  intro x
  by_cases hx : x ∈ tsupport h
  · have hq := D.gkY hf
    exact ((D.bBL hh hf x).add ((hh x).mul
      ((D.bBM hf x).sub
        ((D.bBL hq hf x).div₀
          (contMDiffAt_const.mul (hq x)) (mul_ne_zero (by norm_num) (hreg x hx).ne'))))).div₀
      (hq x) (hreg x hx).ne'
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hx] with y hy
    exact D.kVB hy
theorem ocO (D : aO g)
    {f h : M → ℝ} (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (hreg : 0 < D.aiZ f x) :
    D.dlB f h x =
      g.inner x (D.gradient h x) (D.gradient f x) / D.aiZ f x +
        h x * D.a3M f x / Real.sqrt (D.aiZ f x) := by
  rw [D.jof hf x hreg]
  unfold dlB
  have hs := Real.sq_sqrt hreg.le
  have hr := (Real.sqrt_pos.2 hreg).ne'
  field_simp
  rw [hs]
  ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Filter
open scoped ContDiff Topology
namespace PoincareMT
variable {P E : Type*}
  [Qe P] [Qn ℝ P]
  [Qe E] [Qn ℝ E]
theorem nXE
    {q : ℝ × E → E} {G : E → E} {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    {t : ℝ} {x : E} (hq : Qi ℝ ∞ q (t, x))
    (hG : Qc ℝ G (q (t, x))) (hB : Qc ℝ B (q (t, x)))
    (htime : ∀ᶠ y in 𝓝 x, Qu (fun s => q (s, y)) (G (q (t, y))) t)
    (d7 : ∀ v w : E,
      fderiv ℝ B (q (t, x)) (G (q (t, x))) v w +
        B (q (t, x)) (fderiv ℝ G (q (t, x)) v) w +
        B (q (t, x)) v (fderiv ℝ G (q (t, x)) w) = 0) (v w : E) :
    Qu (fun s => B (q (s, x))
      (fderiv ℝ (fun y => q (s, y)) x v) (fderiv ℝ (fun y => q (s, y)) x w)) 0 t := by
  have hqx : Qc ℝ (fun y => q (t, y)) x :=
    (hq.differentiableAt (by simp)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hcomp := (hG.hasFDerivAt.comp x hqx.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hcomp
  have hv := abq.fEV hq htime v
  have hw := abq.fEV hq htime w
  rw [hcomp] at hv hw
  have hBq : Qu (fun s => B (q (s, x)))
      (fderiv ℝ B (q (t, x)) (G (q (t, x)))) t :=
    hB.hasFDerivAt.comp_hasDerivAt t htime.self_of_nhds
  have hm := (hBq.clm_apply hv).clm_apply hw
  apply hm.congr_deriv
  have h := d7 (fderiv ℝ (fun y => q (t, y)) x v)
    (fderiv ℝ (fun y => q (t, y)) x w)
  simp only [ContinuousLinearMap.comp_apply, add_apply] at ⊢
  linarith
end PoincareMT
end
