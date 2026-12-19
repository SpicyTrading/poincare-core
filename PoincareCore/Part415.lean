/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PoincareCore.Part411
import PoincareCore.Part412
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => ConnectedSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => ContDiff
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => ContDiffOn
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => Continuous
local notation:max "Qm" => TangentSpace
local notation:max "Qn" => BorelSpace
local notation:max "Qo" => OpenPartialHomeomorph
local notation:max "Qp" => MeasurableSet
local notation:max "Qq" => Differentiable
local notation:max "Qr" => ContinuousOn
local notation:max "Qs" => AbsolutelyContinuousOnInterval
local notation:max "Qt" => ContMDiff
local notation:max "Qu" => LinearIndependent
local notation:max "Qv" => ContDiffAt
local notation:max "Qw" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.M64
open ah8
theorem oBt {E F : Type*}
    [Qk E] [Qw ℝ E] [Qk F] [Qw ℝ F]
    {f : E → F} (T : E) (hf : ∀ p, f (T + p) = f p) (p : E) :
    fderiv ℝ f (T + p) = fderiv ℝ f p := by
  rw [← fderiv_comp_add_left]
  exact congrArg (fun F => fderiv ℝ F p) (funext hf)
def eNg {n : ℕ}
    (Gamma : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (u : aW → Qa ℝ (Fin n)) (r : ℝ) (p : aW) :
    Qa ℝ (Fin n) :=
  r • aco Gamma u (fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) p +
    r⁻¹ • aco Gamma u (fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) p
theorem uwF {n : ℕ}
    (Gamma : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    {u : aW → Qa ℝ (Fin n)} (r : ℝ)
    (hu : ∀ x s, u (g8 (x + c9) s) = u (g8 x s)) :
    ∀ x s, eNg Gamma u r (g8 (x + c9) s) =
      eNg Gamma u r (g8 x s) := by
  let T := g8 c9 0
  have huT (p : aW) : u (T + p) = u p := by
    simpa only [one_smul] using jv5 hu 1 p
  have hdu (p : aW) := oBt T huT p
  have hv (i : Fin 2) (p : aW) :
      fderiv ℝ u (T + p) (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        fderiv ℝ u p (EuclideanSpace.basisFun (Fin 2) ℝ i) := by rw [hdu]
  have hdv (i : Fin 2) (p : aW) := oBt
    (f := fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)) T (hv i) p
  have kB (p : aW) : eNg Gamma u r (T + p) =
      eNg Gamma u r p := by
    simp only [eNg, bp4, huT, hdu, hdv]
  intro x s
  have hshift : g8 (x + c9) s = T + g8 x s := by
    ext i
    fin_cases i <;> simp [T, g8, add_comm]
  rw [hshift]
  exact kB _
theorem uwG {n : ℕ}
    {Gamma : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {u : aW → Qa ℝ (Fin n)} (r : ℝ) {U : Set aW}
    (hU : IsOpen U) (hu : Qi ℝ ∞ u U)
    (ahj : ∀ p ∈ U, Qv ℝ ∞ Gamma (u p)) :
    Qi ℝ ∞ (eNg Gamma u r) U := by
  intro p hp
  have hup := hu.contDiffAt (hU.mem_nhds hp)
  have hi (i : Fin 2) : Qv ℝ ∞
      (fun z => aco Gamma u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i) z) p :=
    dxL (ahj p hp) hup
      ((hup.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
  exact (((contDiffAt_const (c := r)).smul (hi 0)).add
    ((contDiffAt_const (c := r⁻¹)).smul (hi 1))).contDiffWithinAt
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.M09 abq ah8
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem ouo
    (D : aO g) (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hA : Qj (𝓡 2) (𝓡 n) ∞ A.map ay3)
    {x s : ℝ} (hp : g8 x s ∈ ay3) :
    r • adf D (fun y => A.map (g8 y s))
      (fun y => jV (fun z => A.map (g8 z s)) y) x +
    r⁻¹ • adf D (fun y => A.map (g8 x y))
      (fun y => jV (fun z => A.map (g8 x z)) y) s = 0 := by
  let p := g8 x s
  let b := A.map p
  let c := extChartAt (𝓡 n) b
  let U := ay3 ∩ A.map ⁻¹' c.source
  let u := c ∘ A.map
  let B := g.c7 c.symm
  let e0 : aW := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : aW := EuclideanSpace.single (1 : Fin 2) 1
  have hU : IsOpen U := hA.continuousOn.isOpen_inter_preimage
    a8W (isOpen_extChartAt_source b)
  have hpU : p ∈ U := ⟨hp, mem_extChartAt_source b⟩
  have hAU := hA.mono (show U ⊆ ay3 from inter_subset_left)
  have lC : MapsTo A.map U c.source := fun _ hq => hq.2
  have ai3 := k66
    A hr ai4 aD2 b hU inter_subset_left hAU lC p hpU
  change r • aco (aaZ B) u
      (fun q => fderiv ℝ u q (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) p +
    r⁻¹ • aco (aaZ B) u
      (fun q => fderiv ℝ u q (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) p = 0 at ai3
  simp only [EuclideanSpace.basisFun_apply] at ai3
  have cZF : Qg ℝ ∞ (fun y => g8 y s) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · simpa [g8] using! (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))
    · simpa [g8] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => s))
  have feg : Qg ℝ ∞ (g8 x) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · simpa [g8] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => x))
    · simpa [g8] using! (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))
  let J0 := (fun y => g8 y s) ⁻¹' U
  let J1 := (g8 x) ⁻¹' U
  have hJ0 : IsOpen J0 := hU.preimage cZF.continuous
  have hJ1 : IsOpen J1 := hU.preimage feg.continuous
  have ued := oup D b hU hAU lC
    hJ0 cZF.contDiffOn (fun _ hq => hq) e0
    (fun y _ => c9W s y) hpU
  have uee := oup D b hU hAU lC
    hJ1 feg.contDiffOn (fun _ hq => hq) e1
    (fun y _ => cZT x y) hpU
  have hsum := congrArg₂ (fun v w : Qm (𝓡 n) (A.map p) => r • v + r⁻¹ • w)
    ued uee
  apply hsum.trans
  have hz := congrArg (fun v : Qa ℝ (Fin n) =>
    aaf b v (A.map p)) ai3
  simpa only [aaf, VectorField.mpullback, map_add, map_smul, map_zero] using hz
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open abq ah8 aRH
private theorem ouh
    {n : ℕ} {u : aW → Qa ℝ (Fin n)} {p : aW}
    (hu : Qv ℝ ∞ u p)
    (Γ : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n)) (c : ℝ) (d : aW) :
    aco Γ u (fun q => fderiv ℝ u q (c • d)) (c • d) p =
      c ^ 2 • aco Γ u (fun q => fderiv ℝ u q d) d p := by
  have hV : DifferentiableAt ℝ (fun q => fderiv ℝ u q d) p :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have heq : (fun q => fderiv ℝ u q (c • d)) =
      fun q => c • fderiv ℝ u q d := by
    funext q
    exact map_smul _ _ _
  have hd : fderiv ℝ (fun q => c • fderiv ℝ u q d) p =
      c • fderiv ℝ (fun q => fderiv ℝ u q d) p := by
    exact (hV.hasFDerivAt.fun_const_smul c).fderiv
  rw [bp4, heq, hd, bp4]
  simp only [map_smul, smul_apply, smul_smul, pow_two, smul_add]
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem udN
    (D : aO g) (x : M) (v w : Qm (𝓡 n) x)
    {r : ℝ} (hr : 0 < r) :
    D.oH x (Real.sqrt r • v) (Real.sqrt r⁻¹ • w) =
      D.oH x v w := by
  have hprod : Real.sqrt r ^ 2 * Real.sqrt r⁻¹ ^ 2 = 1 := by
    rw [Real.sq_sqrt hr.le, Real.sq_sqrt (inv_nonneg.mpr hr.le), mul_inv_cancel₀ hr.ne']
  calc
    _ = (Real.sqrt r ^ 2 * Real.sqrt r⁻¹ ^ 2 * D.jW x v w v w) /
        (Real.sqrt r ^ 2 * Real.sqrt r⁻¹ ^ 2 *
          (g.inner x v v * g.inner x w w - g.inner x v w ^ 2)) := by
      unfold aO.oH
      simp only [D.bnX, D.bxr,
        D.bN8, D.bst,
        map_smul, smul_apply, smul_eq_mul]
      congr 1 <;> ring
    _ = _ := by rw [hprod]; simp only [one_mul]; rfl
variable [T2Space M] [CompactSpace M] {c0 c1 : ℝ → M}
theorem udO
    (D : aO g) (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hA : Qj (𝓡 2) (𝓡 n) ∞ A.map ay3)
    {p : aW} (hp : p ∈ ay3) {K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 < ε)
    (hsec : D.oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (0 : Fin 2) 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K) :
    -2 * K * aE9 g r A.map p ≤
      r * fderiv ℝ (fun q => fderiv ℝ
          (fun z => Real.log (aE9 g r A.map z + ε)) q
          (EuclideanSpace.single (0 : Fin 2) 1)) p (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fun q => fderiv ℝ
          (fun z => Real.log (aE9 g r A.map z + ε)) q
          (EuclideanSpace.single (1 : Fin 2) 1)) p (EuclideanSpace.single (1 : Fin 2) 1) := by
  let b := A.map p
  let e0 : aW := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : aW := EuclideanSpace.single (1 : Fin 2) 1
  let d := Real.sqrt r • e0
  let e := Real.sqrt r⁻¹ • e1
  let E := aE9 g r A.map
  let L := fun q => Real.log (E q + ε)
  have hpoint := oui A r hA aD2
  have hAp := hA.contMDiffAt (a8W.mem_nhds hp)
  have lC : ∀ᶠ q in 𝓝 p, A.map q ∈ (extChartAt (𝓡 n) b).source :=
    hAp.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source b).mem_nhds (mem_extChartAt_source b))
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp
    (inter_mem (a8W.mem_nhds hp) lC)
  have hUI : U ⊆ ay3 := fun q hq => (hUsub hq).1
  have juw : MapsTo A.map U (extChartAt (𝓡 n) b).source :=
    fun q hq => (hUsub hq).2
  have hAE : Qi ℝ ∞ E U :=
    k64 r hU (hA.mono hUI)
  have hnonneg (q : aW) : 0 ≤ E q :=
    k65 r hr.le A.map q
  have zQ (q : aW) (hq : q ∈ U) :
      E q = r * xZ g A.map q 0 0 := by
    dsimp only [E, aE9]
    rw [← (hpoint q (hUI hq)).1]
    ring
  have hdd (q : aW) (hq : q ∈ U) :
      g.inner (A.map q) (mfderiv (𝓡 2) (𝓡 n) A.map q d)
        (mfderiv (𝓡 2) (𝓡 n) A.map q d) = E q := by
    calc
      _ = Real.sqrt r ^ 2 * xZ g A.map q 0 0 := by
        simp only [d, e0, xZ, EuclideanSpace.basisFun_apply,
          map_smul, smul_apply, smul_eq_mul]
        ring
      _ = E q := by rw [Real.sq_sqrt hr.le]; exact (zQ q hq).symm
  have hee (q : aW) (hq : q ∈ U) :
      g.inner (A.map q) (mfderiv (𝓡 2) (𝓡 n) A.map q e)
        (mfderiv (𝓡 2) (𝓡 n) A.map q e) = E q := by
    calc
      _ = Real.sqrt r⁻¹ ^ 2 * xZ g A.map q 1 1 := by
        simp only [e, e1, xZ, EuclideanSpace.basisFun_apply,
          map_smul, smul_apply, smul_eq_mul]
        ring
      _ = E q := by
        rw [Real.sq_sqrt (inv_nonneg.mpr hr.le), ← (hpoint q (hUI hq)).1]
        exact (zQ q hq).symm
  have hde (q : aW) (hq : q ∈ U) :
      g.inner (A.map q) (mfderiv (𝓡 2) (𝓡 n) A.map q d)
        (mfderiv (𝓡 2) (𝓡 n) A.map q e) = 0 := by
    have mD := (hpoint q (hUI hq)).2
    simp only [xZ, EuclideanSpace.basisFun_apply] at mD
    simp only [d, e, e0, e1, map_smul, smul_apply, smul_eq_mul, mD, mul_zero]
  have ai3 := k66 A hr ai4 aD2
    b hU hUI (hA.mono hUI) juw
  let c := extChartAt (𝓡 n) b
  let u := c ∘ A.map
  let B := g.c7 c.symm
  have hu (q : aW) (hq : q ∈ U) : Qv ℝ ∞ u q := by
    have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (A.map q) :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using juw hq)
    exact contMDiffAt_iff_contDiffAt.mp
      (hc.comp q (hA.contMDiffAt (a8W.mem_nhds (hUI hq))))
  have abK : ∀ q ∈ U,
      aco (aaZ B) u (fun z => fderiv ℝ u z d) d q +
        aco (aaZ B) u (fun z => fderiv ℝ u z e) e q = 0 := by
    intro q hq
    rw [ouh (hu q hq),
      ouh (hu q hq),
      Real.sq_sqrt hr.le, Real.sq_sqrt (inv_nonneg.mpr hr.le)]
    simpa only [EuclideanSpace.basisFun_apply] using ai3 q hq
  have hsec' : D.oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p d)
      (mfderiv (𝓡 2) (𝓡 n) A.map p e) ≤ K := by
    simpa only [d, e, map_smul, udN D (A.map p) _ _ hr] using hsec
  have z8 := udJ d e hU hpU hAE
    (fun q _ => hnonneg q) hK hε (by
      intro hpa
      have hlocal := ouj D b hU hpU d e
        (hA.mono hUI) (fun q hq => juw hq) abK hdd hee hde hpa
      have k67 := hsec'
      unfold aO.oH at k67
      rw [hdd p hpU, hee p hpU, hde p hpU, zero_pow (by norm_num), sub_zero] at k67
      have kq := (div_le_iff₀ (mul_pos hpa hpa)).mp k67
      nlinarith)
  have hL : Qv ℝ 2 L p :=
    (((hAE.contDiffAt (hU.mem_nhds hpU)).add contDiffAt_const).log
      (add_pos_of_nonneg_of_pos (hnonneg p) hε).ne').of_le
        (WithTop.coe_le_coe.mpr le_top)
  change -2 * K * E p ≤
    fderiv ℝ (fun q => fderiv ℝ L q d) p d +
      fderiv ℝ (fun q => fderiv ℝ L q e) p e at z8
  rw [oue hL, oue hL,
    Real.sq_sqrt hr.le, Real.sq_sqrt (inv_nonneg.mpr hr.le)] at z8
  exact z8
end PoincareMT
end
section
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace PoincareMT.bs8
open aqW avb
variable {C : Type*} [Qk C] [Qw ℝ C]
theorem eMj {E : Type*} [Qk E] [Qw ℝ E]
    {g : C → E}
    {v d : ℝ → C} {v0 : C}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qr v (Icc (0 : ℝ) Real.pi))
    (hg : Qi ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) :
    MemLp (aYN g r v0 v x) 2
        (volume.restrict (closedBall x r ∩ {z | x 1 ≤ z 1})) ∧
      ∀ i, MemLp (aTu g r v0 v d x i) 2
        (volume.restrict (closedBall x r ∩ {z | x 1 ≤ z 1})) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (0 : ℝ) Real.pi
  have hS : Qf S := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have hc := (dPr hr hρ hv hg h0 hvb).1
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc
  have hm : MemLp (fun p : ℝ × ℝ => g (asZ r v0 v p.1 p.2)) 2
      (volume.restrict S) := by
    apply MemLp.of_bound (hc.aestronglyMeasurable hS.measurableSet) B
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    exact hB p hp
  exact ⟨jtp hm x, fun i => jtp
    (eL7 hr hρ hK hv hg h0 hvb hd hD i) x⟩
theorem k4K [CompleteSpace C] [ProperSpace C] {g : C → ℝ}
    {v d : ℝ → C} {v0 : C}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qs v 0 Real.pi)
    (hg : Qi ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ t ∈ Icc (0 : ℝ) Real.pi, ∀ u ∈ Icc (0 : ℝ) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    (∫ p in Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi,
      p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
        g (asZ r v0 v p.1 p.2) *
          fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i) +
      ∫ s in (0 : ℝ)..r,
        bg3 g r v0 v x test i s Real.pi -
          bg3 g r v0 v x test i s 0 := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (0 : ℝ) Real.pi
  let R (p : ℝ × ℝ) := deriv (fun s => cad g r v0 v x test i s p.2) p.1
  let Q (p : ℝ × ℝ) := deriv (fun θ => bg3 g r v0 v x test i p.1 θ) p.2
  have hvc : Qr v (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hv.continuousOn
  have hI : IntervalIntegrable d volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr
      (hd.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  have hR : IntegrableOn R S :=
    (gs8 hr hρ hvc hg h0 hvb x test ht i).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hQ : IntegrableOn Q S :=
    jsR hr hρ hK Real.pi_pos hvc hg h0 hvb hd hinc hD x test ht i
  have hprod : ∀ᵐ p ∂volume.restrict S, HasDerivAt v (d p.2) p.2 := by
    have h := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Icc (0 : ℝ) r))).ae (gs7 Real.pi_pos hI hinc)
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have heq : (fun p : ℝ × ℝ =>
      p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
        g (asZ r v0 v p.1 p.2) *
          fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      =ᵐ[volume.restrict S] fun p => R p + Q p := by
    filter_upwards [hprod, ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)]
      with p hp hpS
    have hm : asZ r v0 v p.1 p.2 ∈
        ball (0 : C) (2 * ρ) :=
      (closedBall_subset_ball (by linarith))
        (cfI hr h0 (hvb hpS.2) hpS.1)
    exact (gs9 r v0 v d x test i p.1 p.2 hp
      ((hg.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero)
      (ht.differentiable one_ne_zero _)).symm
  have hRp : Integrable R
      ((volume.restrict (Icc (0 : ℝ) r)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQp : Integrable Q
      ((volume.restrict (Icc (0 : ℝ) r)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hrad : (∫ p in S, R p) = r * ∫ θ in (0 : ℝ)..Real.pi,
      g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i := by
    have hf := integral_prod_symm R hRp
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hf
    calc
      _ = ∫ θ in Icc (0 : ℝ) Real.pi, ∫ s in Icc (0 : ℝ) r, R (s, θ) := hf
      _ = ∫ θ in Icc (0 : ℝ) Real.pi,
          r * (g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro θ hθ
        dsimp only
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
        change (∫ s in (0 : ℝ)..r,
          deriv (fun q => cad g r v0 v x test i q θ) s) = _
        rw [jsS v hr hρ hg h0 θ (hvb hθ) x test ht i]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hang : (∫ p in S, Q p) = ∫ s in (0 : ℝ)..r,
      bg3 g r v0 v x test i s Real.pi -
        bg3 g r v0 v x test i s 0 := by
    have hf := integral_prod Q hQp
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hf
    calc
      _ = ∫ s in Icc (0 : ℝ) r, ∫ θ in Icc (0 : ℝ) Real.pi, Q (s, θ) := hf
      _ = ∫ s in Icc (0 : ℝ) r,
          bg3 g r v0 v x test i s Real.pi -
            bg3 g r v0 v x test i s 0 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        dsimp only
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
        exact (jsU hr hρ Real.pi_pos hv hg h0 hvb hI hinc
          hs x test ht i).integral_deriv_eq_sub
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
  change (∫ p in S, _) = _
  rw [integral_congr_ae heq, integral_add hR hQ, hrad, hang]
theorem k4C [CompleteSpace C] [ProperSpace C] {g : C → ℝ}
    {v d : ℝ → C} {v0 : C}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qs v 0 Real.pi)
    (hg : Qi ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ t ∈ Icc (0 : ℝ) Real.pi, ∀ u ∈ Icc (0 : ℝ) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    IntegrableOn (fun z => aTu g r v0 v d x i z * test z +
      aYN g r v0 v x z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (closedBall x r ∩ {z | x 1 ≤ z 1}) ∧
    (∫ z in closedBall x r ∩ {z | x 1 ≤ z 1},
      aTu g r v0 v d x i z * test z + aYN g r v0 v x z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i) +
      ∫ s in (0 : ℝ)..r,
        bg3 g r v0 v x test i s Real.pi -
          bg3 g r v0 v x test i s 0 := by
  have hvc : Qr v (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hv.continuousOn
  have hL := eMj hr hρ hK hvc hg h0 hvb hd hD x
  have hcompact : Qf (closedBall x r ∩ {z : aW | x 1 ≤ z 1}) :=
    (isCompact_closedBall x r).inter_right (isClosed_le continuous_const (by fun_prop))
  let : IsFiniteMeasure (volume.restrict (closedBall x r ∩ {z : aW | x 1 ≤ z 1})) :=
    isFiniteMeasure_restrict.mpr hcompact.measure_lt_top.ne
  have hdt : Ql (fun z =>
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    (ht.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1L : IntegrableOn (aTu g r v0 v d x i)
      (closedBall x r ∩ {z | x 1 ≤ z 1}) :=
    (hL.2 i).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h0L : IntegrableOn (aYN g r v0 v x)
      (closedBall x r ∩ {z | x 1 ≤ z 1}) :=
    hL.1.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  refine ⟨(h1L.mul_continuousOn ht.continuous.continuousOn hcompact).add
    (h0L.mul_continuousOn hdt.continuousOn hcompact), ?_⟩
  have he : (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi) =ᵐ[volume]
      Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi :=
    (Measure.set_prod_ae_eq (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))
      (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))).symm
  rw [h5R]
  calc
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi,
        p.1 * (aTu g r v0 v d x i (ad2 x p) * test (ad2 x p) +
          aYN g r v0 v x (ad2 x p) *
            fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      setIntegral_congr_set he
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi,
        p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
          g (asZ r v0 v p.1 p.2) *
            fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      intro p hp
      have hpt : p ∈ polarCoord.target := ⟨hp.1.1, by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
      simp only [fJe g r v0 v d x i hpt, jsC g r v0 v x hpt]
    _ = ∫ p in Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi,
        p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
          g (asZ r v0 v p.1 p.2) *
            fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      setIntegral_congr_set he.symm
    _ = _ := k4K hr hρ hK hv hg h0 hvb hd hinc hD x test ht i
theorem k4L {E : Type*}
    [Qk E] [InnerProductSpace ℝ E]
    {g : C → E}
    {v d : ℝ → C} {v0 : C}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qr v (Icc (0 : ℝ) Real.pi))
    (hg : Qi ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) :
    IntegrableOn (fun z => ∑ i : Fin 2, ‖aTu g r v0 v d x i z‖ ^ 2)
      (closedBall x r ∩ {z | x 1 ≤ z 1}) ∧
    (∫ z in closedBall x r ∩ {z | x 1 ≤ z 1},
      ∑ i : Fin 2, ‖aTu g r v0 v d x i z‖ ^ 2) ≤
      (K ^ 2 / 2) * ∫ θ in Icc (0 : ℝ) Real.pi, (‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (0 : ℝ) Real.pi
  let A (θ : ℝ) := ‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2
  let c := (r⁻¹) ^ 2 * K ^ 2
  have hS : Qf S := isCompact_Icc.prod isCompact_Icc
  have hA : IntegrableOn A (Icc (0 : ℝ) Real.pi) :=
    (((hv.sub continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc).add
      ((memLp_two_iff_integrable_sq_norm hd.1).mp hd)
  have aKL : IntegrableOn
      (fun p : ℝ × ℝ => ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2) S := by
    apply integrable_finsetSum
    intro i _
    have hi := eL7 hr hρ hK hv hg h0 hvb hd hD i
    exact (memLp_two_iff_integrable_sq_norm hi.1).mp hi
  have aqO : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2) S :=
    IntegrableOn.continuousOn_mul continuous_fst.continuousOn aKL hS
  have arJ : IntegrableOn (fun p : ℝ × ℝ => p.1 * (c * A p.2)) S := by
    have hrad : IntegrableOn (fun s : ℝ => s) (Icc (0 : ℝ) r) :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    have h := hrad.mul_prod (hA.const_mul c)
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have hbound : (∫ p in S,
      p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2) ≤
        ∫ p in S, p.1 * (c * A p.2) := by
    apply integral_mono_ae aqO arJ
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    exact mul_le_mul_of_nonneg_left
      (jsB g r v0 v d p.1 p.2
        (hD _ (cfI hr h0 (hvb hp.2) hp.1))) hp.1.1
  have h5B : (∫ p in S, p.1 * (c * A p.2)) =
      (K ^ 2 / 2) * ∫ θ in Icc (0 : ℝ) Real.pi, A θ := by
    have hrad : (∫ s in Icc (0 : ℝ) r, s) = r ^ 2 / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le, integral_id]
      ring
    change (∫ p in Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi, p.1 * (c * A p.2)) = _
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun s : ℝ => s) (fun θ => c * A θ),
      hrad, integral_const_mul]
    dsimp only [c]
    field_simp
  refine ⟨?_, ?_⟩
  · apply integrable_finsetSum
    intro i _
    have hi := (eMj hr hρ hK hv hg h0 hvb hd hD x).2 i
    exact (memLp_two_iff_integrable_sq_norm hi.1).mp hi
  have he : (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi) =ᵐ[volume]
      Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi :=
    (Measure.set_prod_ae_eq (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))
      (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))).symm
  rw [h5R]
  calc
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi,
        p.1 * ∑ i : Fin 2, ‖aTu g r v0 v d x i (ad2 x p)‖ ^ 2 :=
      setIntegral_congr_set he
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (0 : ℝ) Real.pi,
        p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2 := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      intro p hp
      have hpt : p ∈ polarCoord.target := ⟨hp.1.1, by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
      simp only [fJe g r v0 v d x _ hpt]
    _ = ∫ p in S,
        p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2 :=
      setIntegral_congr_set he.symm
    _ ≤ _ := hbound.trans_eq h5B
end PoincareMT.bs8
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
theorem ozM
    {T : aW → aW} (hT : Qq ℝ T)
    (kJ : ∀ p, T p 1 = p 1) {phi : aW → ℝ}
    (hp : Qq ℝ phi) (p : aW) :
    fderiv ℝ (phi ∘ T) p e0 = fderiv ℝ T p e0 0 * fderiv ℝ phi (T p) e0 := by
  rw [fderiv_comp p (hp _) (hT _), ContinuousLinearMap.comp_apply]
  have hcol : fderiv ℝ T p e0 = (fderiv ℝ T p e0 0) • e0 := by
    ext i
    fin_cases i
    · simp
    · change fderiv ℝ T p e0 1 = _
      rw [k9Q hT kJ]
      simp
  conv_lhs => rw [hcol, map_smul]
  rfl
theorem ur6
    {T : aW → aW} (hT : Qq ℝ T)
    (kJ : ∀ p, T p 1 = p 1) {phi : aW → ℝ}
    (hp : Qq ℝ phi) (p : aW) :
    fderiv ℝ (phi ∘ T) p e1 =
      fderiv ℝ T p e1 0 * fderiv ℝ phi (T p) e0 + fderiv ℝ phi (T p) e1 := by
  rw [fderiv_comp p (hp _) (hT _), ContinuousLinearMap.comp_apply]
  have hcol : fderiv ℝ T p e1 = (fderiv ℝ T p e1 0) • e0 + e1 := by
    ext i
    fin_cases i
    · simp
    · change fderiv ℝ T p e1 1 = _
      rw [k9Q hT kJ]
      simp
  conv_lhs => rw [hcol, map_add, map_smul]
  rfl
theorem h7Y
    {T : aW → aW} (hT : Qq ℝ T) (p v : aW) :
    fderiv ℝ (fun q => T q 0) p v = fderiv ℝ T p v 0 := by
  let L : aW →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd := (L.hasFDerivAt.comp p (hT p).hasFDerivAt).fderiv
  exact congrArg (fun A : aW →L[ℝ] ℝ => A v) hd
def dP3 (T : aW ≃ₜ aW) (phi : aW → ℝ)
    (p : aW) : ℝ :=
  -(fderiv ℝ (fun q => T.symm q 0) p e1) * phi (T.symm p)
def dP2 (T : aW ≃ₜ aW) (phi : aW → ℝ)
    (p : aW) : ℝ :=
  (fderiv ℝ (fun q => T.symm q 0) p e0) * phi (T.symm p)
theorem k9P
    (T : aW ≃ₜ aW) (hi : Qg ℝ ∞ T.symm)
    {phi : aW → ℝ} {q : WithTop ℕ∞} (hp : Qg ℝ q phi) (hq : q ≤ ∞) :
    Qg ℝ q (dP3 T phi) ∧
      Qg ℝ q (dP2 T phi) := by
  have hu : Qg ℝ ∞ (fun p => T.symm p 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).contDiff.comp hi
  have hdu : Qg ℝ ∞ (fderiv ℝ (fun p => T.symm p 0)) :=
    hu.fderiv_right (by simp)
  have aad : Qg ℝ q (phi ∘ T.symm) := hp.comp (hi.of_le hq)
  exact ⟨(((hdu.of_le hq).clm_apply contDiff_const).neg).mul aad,
    ((hdu.of_le hq).clm_apply contDiff_const).mul aad⟩
theorem ur7
    (T : aW ≃ₜ aW) (hi : Qg ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) {phi : aW → ℝ} (hp : Qg ℝ 1 phi)
    (p : aW) :
    fderiv ℝ (dP3 T phi) p e0 +
      fderiv ℝ (dP2 T phi) p e1 =
      fderiv ℝ (fun q => T.symm q 0) p e0 * fderiv ℝ phi (T.symm p) e1 := by
  let u := fun p : aW => T.symm p 0
  let d := fun (i : Fin 2) (p : aW) => fderiv ℝ u p (EuclideanSpace.single i 1)
  let psi := phi ∘ T.symm
  have hu : Qg ℝ ∞ u :=
    (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).contDiff.comp hi
  have hd (i : Fin 2) : Qg ℝ 1 (d i) :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu.contDiffAt).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hswap : fderiv ℝ (d 1) p e0 = fderiv ℝ (d 0) p e1 := by
    have hsymm := (hu.contDiffAt (x := p)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top) e0 e1
    dsimp only [d]
    rw [fderiv_clm_apply hfd (differentiableAt_const e1),
      fderiv_clm_apply hfd (differentiableAt_const e0)]
    simpa using hsymm
  have hip := hi.differentiable (by simp)
  have aad : Differentiable ℝ psi := (hp.differentiable (by simp)).comp hip
  have hd0 : fderiv ℝ psi p e0 = d 0 p * fderiv ℝ phi (T.symm p) e0 := by
    rw [ozM hip (guF T kJ)
      (hp.differentiable (by simp))]
    rw [show d 0 p = fderiv ℝ T.symm p e0 0 from h7Y hip p e0]
  have hd1 : fderiv ℝ psi p e1 =
      d 1 p * fderiv ℝ phi (T.symm p) e0 + fderiv ℝ phi (T.symm p) e1 := by
    rw [ur6 hip (guF T kJ)
      (hp.differentiable (by simp))]
    rw [show d 1 p = fderiv ℝ T.symm p e1 0 from h7Y hip p e1]
  change fderiv ℝ ((-d 1) * psi) p e0 + fderiv ℝ ((d 0) * psi) p e1 =
    d 0 p * fderiv ℝ phi (T.symm p) e1
  rw [fderiv_mul ((hd 1).differentiable (by simp) p).neg (aad p),
    fderiv_mul ((hd 0).differentiable (by simp) p) (aad p),
    fderiv_neg]
  simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul, hswap, hd0, hd1]
  ring
end PoincareMT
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
theorem k9V (T : aW ≃ₜ aW) (hpre : T ⁻¹' S = S) :
    T '' S = S := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (congrArg (fun U => q ∈ U) hpre).mpr hq
  · intro hp
    refine ⟨T.symm p, ?_, T.apply_symm_apply p⟩
    exact (congrArg (fun U => T.symm p ∈ U) hpre).mp (by simpa using hp)
theorem h7Z
    {E : Type*} [Qk E] [Qw ℝ E] [CompleteSpace E]
    (T : aW ≃ₜ aW) (hT : Qq ℝ T)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S) (f : aW → E) :
    (∫ p in S, (fderiv ℝ T p e0 0) • f (T p)) = ∫ p in S, f p := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume (s := S)
    isOpen_interior.measurableSet (fun p _ => (hT p).hasFDerivAt.hasFDerivWithinAt)
    T.injective.injOn f
  rw [k9V T hpre] at h
  simpa only [ozV hT kJ, abs_of_pos (hpos _)] using h.symm
theorem k9k
    (T : aW ≃ₜ aW) (hi : Qq ℝ T.symm) (hpre : T ⁻¹' S = S) :
    Measure.QuasiMeasurePreserving T mu mu := by
  have hq : Measure.QuasiMeasurePreserving T volume volume := by
    refine ⟨T.continuous.measurable, Measure.AbsolutelyContinuous.mk ?_⟩
    intro U hU hz
    rw [Measure.map_apply T.measurable hU]
    have himage : T ⁻¹' U = T.symm '' U := by
      ext p
      constructor
      · intro hp
        exact ⟨T p, hp, T.symm_apply_apply p⟩
      · rintro ⟨q, hq, rfl⟩
        simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hq
    rw [himage]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hi.differentiableOn hz
  apply hq.restrict
  intro p hp
  exact (congrArg (fun U => p ∈ U) hpre).mpr hp
theorem h7P
    {E : Type*} [Qk E] {f : aW → E}
    (T : aW ≃ₜ aW) (hT : Qg ℝ 1 T) (hi : Qg ℝ 1 T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S) (hf : MemLp f 2 mu) :
    MemLp (f ∘ T) 2 mu := by
  have hd := hT.differentiable (by simp)
  have hid := hi.differentiable (by simp)
  have hmeas := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (k9k T hid hpre)
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  have hint := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have aqO := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume (s := S) isOpen_interior.measurableSet
    (fun p _ => (hd p).hasFDerivAt.hasFDerivWithinAt) T.injective.injOn
    (fun p => ‖f p‖ ^ 2)).mp (by rwa [k9V T hpre])
  have usx : Integrable (fun p => fderiv ℝ T p e0 0 * ‖f (T p)‖ ^ 2) mu := by
    simpa only [ozV hd kJ, abs_of_pos (hpos _), smul_eq_mul,
      IntegrableOn] using aqO
  have hcoeff : Ql (fun p : aW => fderiv ℝ T.symm (T p) e0 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous.comp
      (((hi.continuous_fderiv (by simp)).clm_apply continuous_const).comp T.continuous)
  obtain ⟨C, hC⟩ := aR3.exists_bound_of_continuousOn
    hcoeff.continuousOn
  have hbound : ∀ᵐ p ∂mu, ‖fderiv ℝ T.symm (T p) e0 0‖ ≤ C := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact hC p (interior_subset hp)
  have hprod := usx.bdd_mul hcoeff.aestronglyMeasurable hbound
  apply hprod.congr
  filter_upwards [] with p
  dsimp only [Function.comp_apply]
  rw [← mul_assoc, (k9W T hd hid kJ p).1, one_mul]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.M64
private def feD (p : aW) : aW :=
  g8 (p 0) (projIcc 0 1 (by norm_num) (p 1))
private theorem ozy {p : aW} (hp : p 1 ∈ Icc (0 : ℝ) 1) :
    feD p = p := by
  ext i
  fin_cases i <;> simp [feD, g8,
    projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hp]
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem uqp
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    (hA : Qj (𝓡 2) (𝓡 (n + 1)) 1 A.map {p | p 1 ∈ Ioo (0 : ℝ) 1})
    (L0 : ℝ → ℝ) (hL0 : Ql L0)
    (hzero : ∀ x, P.circle.quotient (L0 x) = (c0 x).2)
    {d : ℝ} (hshift : ∀ x, L0 (x + c9) = L0 x + d) :
    ∃ L : aW → ℝ, Ql L ∧
      Qi ℝ 1 L {p | p 1 ∈ Ioo (0 : ℝ) 1} ∧
      (∀ p, p 1 ∈ Icc (0 : ℝ) 1 → P.circle.quotient (L p) = (A.map p).2) ∧
      (∀ x, L (g8 x 0) = L0 x) ∧
      ∀ x s, L (g8 (x + c9) s) = L (g8 x s) + d := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have hP : c9 ≠ 0 := ne_of_gt (by unfold c9; positivity)
  let T := fun p : aW => (p 0 / c9, p 1)
  have hT : Continuous T := by dsimp only [T]; fun_prop
  have bqd (p : aW) :
      agK.dmz (T p) = feD p := by
    simp only [agK.dmz, T, feD, mul_div_cancel₀ _ hP]
  have hAc : Ql (A.map ∘ feD) := by
    have hc := (agK.owF A).1.comp hT
    simpa only [Function.comp_def, bqd] using hc
  let f := fun p => (A.map (feD p)).2
  have hf : Ql f := continuous_snd.comp hAc
  have urQ (x : ℝ) : feD (g8 x 0) = g8 x 0 :=
    ozy ⟨le_rfl, zero_le_one⟩
  have hbase (x : ℝ) : P.circle.quotient (L0 x) = f (g8 x 0) := by
    dsimp only [f]
    rw [urQ, A.bFl]
    exact hzero x
  let cov := AddCircle.isCoveringMap_coe circumference
  obtain ⟨L, hL, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ (g8 0 0) (L0 0) (hbase 0)
  have hquot (p : aW) : P.circle.quotient (L p) = f p := congrFun hL.2 p
  have h7X (p : aW) (hp : p 1 ∈ Icc (0 : ℝ) 1) :
      P.circle.quotient (L p) = (A.map p).2 := by
    rw [hquot]
    dsimp only [f]
    rw [ozy hp]
  have aa9 : IsOpen {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous
  have hsnd : Qt (𝓡 (n + 1)) (𝓡 1) 1
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    (contMDiff_snd.comp P.charts.aI7).of_le (by simp)
  have l7 : Qi ℝ 1 L {p | p 1 ∈ Ioo (0 : ℝ) 1} := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mp
    apply (P.circle.eLM (L p)).jqR
      (I := 𝓡 2) (m := 1) (by decide) L.continuous.continuousAt
    have iJ : P.circle.quotient ∘ L =ᶠ[𝓝 p] Prod.snd ∘ A.map := by
      filter_upwards [aa9.mem_nhds hp] with q hq
      exact h7X q ⟨hq.1.le, hq.2.le⟩
    exact (((hsnd.comp_contMDiffOn hA) p hp).contMDiffAt
      (aa9.mem_nhds hp)).congr_of_eventuallyEq iJ
  have jG : ∀ x, L (g8 x 0) = L0 x := by
    have hc : Continuous (fun x => g8 x 0) := by unfold g8; fun_prop
    have heq := cov.eq_of_comp_eq (L.continuous.comp hc) hL0
      (show (fun x => (L (g8 x 0) : AddCircle circumference)) =
        (fun x => (L0 x : AddCircle circumference)) from by
          funext x
          exact (hquot _).trans (hbase x).symm) 0 hL.1
    exact congrFun heq
  have hper (x s : ℝ) : f (g8 (x + c9) s) = f (g8 x s) := by
    dsimp only [f, feD, g8, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg Prod.snd (A.periodic x _)
  have hdegree : (d : AddCircle circumference) = 0 := by
    have hh := hper 0 0
    rw [← hbase, ← hbase, hshift] at hh
    change ((L0 0 + d : ℝ) : AddCircle circumference) = (L0 0 : AddCircle circumference) at hh
    rw [AddCircle.coe_add] at hh
    exact add_left_cancel (hh.trans (add_zero _).symm)
  refine ⟨L, L.continuous, l7, h7X, jG, ?_⟩
  have aXZ : Ql (fun p : aW =>
      g8 (p 0 + c9) (p 1)) := by unfold g8; fun_prop
  have kW1 : Ql (fun p : aW => g8 (p 0) (p 1)) := by
    unfold g8
    fun_prop
  have heq := cov.eq_of_comp_eq (L.continuous.comp aXZ)
    ((L.continuous.comp kW1).add continuous_const)
    (show (fun p : aW => (L (g8 (p 0 + c9) (p 1)) :
        AddCircle circumference)) =
      (fun p : aW => ((L (g8 (p 0) (p 1)) + d : ℝ) :
        AddCircle circumference)) from by
          funext p
          rw [AddCircle.coe_add, hdegree, add_zero]
          exact (hquot _).trans ((hper _ _).trans (hquot _).symm))
    (g8 0 0) (by
      change L (g8 (0 + c9) 0) = L (g8 0 0) + d
      rw [jG, jG]
      exact hshift 0)
  intro x s
  simpa [Function.comp_def, g8] using congrFun heq (g8 x s)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {axK : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k degree : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem upH
    (A : ah9 (n := n) e axK c0 c1 H0 H1 k degree)
    (he : ContMDiff (𝓡 n) (𝓡 m) ∞ e)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.annulus.map S)
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + degree)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + degree)
    {x0 rho K beta s : ℝ} (jD : 0 < rho) (hs : 0 < s)
    (hsub : closedBall (g8 x0 0) (2 * rho) ⊆ bWu)
    (hK : 0 ≤ K) (aam : 0 < beta)
    (zQ : ∀ b ∈ closedBall (g8 x0 0) rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r ∩ S, ∑ i : Fin 2, ‖A.annulus.column i p‖ ^ 2) ≤ K * r ^ beta) :
    let dQ := aOu (g8 x0 0) s hs.ne'
    let V := fun i p => aWo s i • A.annulus.dmC i (dQ p)
    ∃ tau : ℝ, 0 < tau ∧ ∃ H Lambda : ℝ, 0 ≤ H ∧ 0 ≤ Lambda ∧ ∃ U : aW → E,
      MapsTo dQ (ball (0 : aW) (2 * tau) ∩ {z | 0 < z 1}) S ∧
      MemLp U 2 (volume.restrict (ball (0 : aW) (2 * tau))) ∧
      (∀ i, MemLp (V i) 2 (volume.restrict (ball (0 : aW) (2 * tau)))) ∧
      (∀ i j, aaK i (fun z => V i z j) (fun z => U z j)
        (ball (0 : aW) (2 * tau))) ∧
      ContinuousOn U (closedBall (0 : aW) (2 * tau)) ∧
      ContDiffOn ℝ 2 U (ball (0 : aW) (2 * tau) ∩ {z | 0 < z 1}) ∧
      EqOn U (e ∘ (A.annulus.map ∘ dQ))
        (ball (0 : aW) (2 * tau) ∩ {z | 0 < z 1}) ∧
      (∀ z ∈ closedBall (0 : aW) (2 * tau), z 1 = 0 →
        U z = e (c0 (A.arz (x0 + s * z 0)))) ∧
      (∀ x ∈ closedBall (0 : aW) tau, ∀ z ∈ closedBall (0 : aW) tau,
        ‖U z - U x‖ ≤ H * dist z x ^ (beta / 2)) ∧
      ∀ x ∈ closedBall (0 : aW) (tau / 2),
        ∀ r : ℝ, 0 < r → r ≤ tau / 2 →
        (∫ z in closedBall x r, ∑ i : Fin 2, ‖V i z‖ ^ 2) ≤ Lambda * r ^ beta := by
  let a := g8 x0 0
  let dQ := aOu a s hs.ne'
  let V := fun i p => aWo s i • A.annulus.dmC i (dQ p)
  let kappa := ‖(aIg s hs.ne').toContinuousLinearMap‖ + 1
  have hk : 0 < kappa := by dsimp only [kappa]; positivity
  have hD : ‖(aIg s hs.ne').toContinuousLinearMap‖ ≤ kappa :=
    le_add_of_nonneg_right zero_le_one
  let tau := rho / (16 * kappa)
  have kB : 0 < tau := div_pos jD (by positivity)
  have guD : (16 * kappa) * tau = rho := mul_div_cancel₀ rho (by positivity)
  have cQ : kappa * (2 * (2 * tau)) < rho / 2 := by nlinarith only [guD, jD]
  have hm : MapsTo dQ (closedBall (0 : aW) (2 * (2 * tau))) (ball a (rho / 2)) :=
    oyb a s hs.ne' hk.le hD cQ
  have kF : ball a (rho / 2) ⊆ bWu :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith only [jD] : rho / 2 ≤ 2 * rho))).trans hsub
  obtain ⟨H, hH, U0, hU0, bKY, aru⟩ :=
    A.annulus.umL jD hsub hK aam zQ
  obtain ⟨hpoint, htrace⟩ := A.upz (he.of_le (by simp))
    (hA.of_le (by simp)) hc0 hc1 hH0 hH1 isOpen_ball kF
    (hU0.mono ball_subset_closedBall) bKY
  obtain ⟨-, hV, hw⟩ := A.annulus.umQ isOpen_ball kF bKY
  have hid : ∀ y : E, ‖fderiv ℝ (id : E → E) y‖ ≤ (1 : ℝ) := fun y => by
    simpa only [fderiv_id] using
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1)
  have upI := unP a s hs.ne'
    (by positivity : 0 < 2 * tau) hk.le hD cQ hU0 hV hw
    (contDiff_id : ContDiff ℝ 1 (id : E → E)) zero_lt_one hid
  have z4 :
      MemLp (U0 ∘ dQ) 2 (volume.restrict (ball (0 : aW) (2 * (2 * tau)))) ∧
      (∀ i, MemLp (V i) 2 (volume.restrict (ball (0 : aW) (2 * (2 * tau))))) ∧
      (∀ i j, aaK i (fun z => V i z j) (fun z => (U0 ∘ dQ) z j)
        (ball (0 : aW) (2 * tau))) ∧
      ContinuousOn (U0 ∘ dQ) (closedBall (0 : aW) (2 * (2 * tau))) := by
    simpa only [Function.comp_def, id_eq, fderiv_id, ContinuousLinearMap.id_apply] using upI
  have hrad : 2 * tau ≤ 2 * (2 * tau) := by linarith only [kB]
  have hm2 (z : aW) (hz : z ∈ closedBall 0 (2 * tau)) : dQ z ∈ ball a (rho / 2) :=
    hm (closedBall_subset_closedBall hrad hz)
  have az2 : MapsTo dQ (ball (0 : aW) (2 * tau) ∩ {z | 0 < z 1}) S :=
    fun z hz => uoF x0 hs
      (kF (hm2 z (ball_subset_closedBall hz.1))) hz.2
  have auN : EqOn (U0 ∘ dQ) (e ∘ (A.annulus.map ∘ dQ))
      (ball (0 : aW) (2 * tau) ∩ {z | 0 < z 1}) :=
    fun z hz => hpoint ⟨hm2 z (ball_subset_closedBall hz.1), az2 hz⟩
  have hsource : ContMDiff (𝓡 2) (𝓡 2) ∞ dQ :=
    (uoG a s hs.ne').contMDiff
  have hsm : ContDiffOn ℝ 2 (U0 ∘ dQ)
      (ball (0 : aW) (2 * tau) ∩ {z | 0 < z 1}) := by
    have upJ := he.comp_contMDiffOn (hA.comp hsource.contMDiffOn az2)
    exact (upJ.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).congr (fun z hz => auN hz)
  have hcol (i : Fin 2) : MemLp (V i) 2
      (volume.restrict (ball (0 : aW) (2 * tau))) :=
    (z4.2.1 i).mono_measure (Measure.restrict_mono_set volume (ball_subset_ball hrad))
  have cOK := unX U0 A.annulus.dmC
    (id : E → E) a s hs.ne' (by positivity : 0 < 2 * tau) hk zero_le_one hD
    (by nlinarith only [guD, jD] : kappa * (2 * tau) ≤ rho) hsub
    A.annulus.eM2.2 hid
    (A.annulus.umK hsub zQ)
    (by simpa only [fderiv_id, ContinuousLinearMap.id_apply] using hcol)
  refine ⟨tau, kB, H * kappa ^ (beta / 2),
    kappa ^ 2 * (4 * K) * kappa ^ beta, by positivity, by positivity,
    U0 ∘ dQ, az2, ?_, hcol, z4.2.2.1, ?_, hsm, auN, ?_, ?_, ?_⟩
  · exact z4.1.mono_measure (Measure.restrict_mono_set volume (ball_subset_ball hrad))
  · exact z4.2.2.2.mono (closedBall_subset_closedBall hrad)
  · intro z hz hz0
    change U0 (dQ z) = _
    have n8 := oyy x0 s hs.ne' hz0
    have hmz := hm2 z hz
    change dQ z = g8 (x0 + s * z 0) 0 at n8
    rw [n8] at hmz ⊢
    exact htrace _ hmz
  · intro x hx z hz
    have hh := unZ a s hs.ne' hk.le hH (half_pos aam).le hD
      (by nlinarith only [guD, jD] : kappa * tau ≤ rho / 2)
      (LipschitzWith.id : LipschitzWith 1 (id : E → E)) aru z hz x hx
    simpa only [id_eq, NNReal.coe_one, one_mul, dist_eq_norm, Function.comp_apply] using hh
  · simpa only [one_mul, fderiv_id, ContinuousLinearMap.id_apply,
      show 2 * tau / 4 = tau / 2 from by ring] using cOK
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => ball (0 : aW) 1
local notation "mu" => volume.restrict S
theorem uqy
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {e : Q.charts.Point → Qa ℝ (Fin m)} (he : Ql e)
    (R : Qa ℝ (Fin m) →L[ℝ] aW)
    (hR : ∀ q, R (e q) = aSK q.1.2)
    {gamma : ℝ → Q.charts.Point}
    (A : cfO (n := (n + 1) + 1) e gamma)
    {L : ℝ → ℝ} (hL : Ql L)
    (hquot : ∀ x, P.circle.quotient (L x) = (gamma x).1.2) :
    ∃ (u : aW → ℝ) (V : Fin 2 → aW → ℝ), Ql u ∧
      (∀ p, P.circle.quotient (u p) = (A.map p).1.2) ∧
      (∀ x, u (lO x) = L x) ∧ MemLp u 2 mu ∧
      (∀ i, MemLp (V i) 2 mu) ∧ (∀ i, aaK i (V i) u S) ∧
      (∀ i, ∀ᵐ p ∂mu, ‖R (A.column i p)‖ ^ 2 =
        (c9 / circumference) ^ 2 * (V i p) ^ 2) ∧
      ∀ (phi : aW → ℝ), Qg ℝ 1 phi → ∀ i : Fin 2,
        (∫ p in S, phi p * V i p) +
          (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) =
          ∫ t in Icc (-Real.pi) Real.pi,
            lO t i * (phi (lO t) * L t) := by
  obtain ⟨u, hu, jvE, fq⟩ := upX P Q A hL hquot
  let k := c9 / circumference
  let q := fun p => R (e (A.map p))
  let Z := fun i p => R (A.column i p)
  have hk : k ≠ 0 := div_ne_zero (ne_of_gt (by unfold c9; positivity))
    P.circle.positive.ne'
  have hq : Ql q := R.continuous.comp (he.comp A.continuous)
  have bVV : MemLp u 2 mu := by
    apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
    exact (hu.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1) |>.mono_set ball_subset_closedBall
  have hZ (i : Fin 2) : MemLp (Z i) 2 mu := R.comp_memLp' (Lp.memLp (A.column i))
  have hw (i j : Fin 2) : aaK i (fun p => Z i p j) (fun p => q p j) S :=
    k84 A.a5r (Lp.memLp (A.column i))
      (A.bIp i) R j
  have zW (p : aW) : q p = lO (k * u p) := by
    dsimp only [q, k]
    rw [hR, ← jvE, dmt]
  obtain ⟨hV, hwV, hnorm⟩ :=
    uqz isOpen_ball hk hu hq bVV hZ hw zW
  refine ⟨u, _, hu, jvE, fq, bVV, hV, hwV, hnorm, ?_⟩
  intro phi jw i
  simpa only [fq] using ozi bVV hV hwV hu phi jw i
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
attribute [local instance] Classical.propDecidable
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.Weak Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "E" => EuclideanSpace ℝ (Fin ((n + 1) + 1))
theorem ure
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e)
    (axK : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e axK c0 c1 H0 H1 (c9 / circumference) degree)
    (q : Q.charts.Point) {u phi : aW → E}
    {W : Fin 2 → aW → E} {p0 : aW} {R : ℝ}
    (hR : 0 < R) (hRS : closedBall p0 R ⊆ S)
    (hu : ContinuousOn u (closedBall p0 R)) (hp : ContDiff ℝ ∞ phi)
    (hs : tsupport phi ⊆ ball p0 ((R / 4) * Real.exp (-1)))
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (ball p0 R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) (ball p0 R))
    (hmap : EqOn ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ u)
      A.annulus.map (closedBall p0 R))
    {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hOt : O ⊆ (extChartAt (𝓡 ((n + 1) + 1)) q).target)
    {beta : E → ℝ} (aam : ContDiffOn ℝ 1 beta O)
    (hquot : ∀ y ∈ O, P.circle.quotient (beta y) =
      ((extChartAt (𝓡 ((n + 1) + 1)) q).symm y).1.2)
    (t : ℝ) (cYo : MapsTo u (closedBall p0 R) K)
    (h7S : MapsTo (fun p => u p + t • phi p) (closedBall p0 R) K) :
    let c := extChartAt (𝓡 ((n + 1) + 1)) q
    let f := fun p => c.symm (u p + t • phi p)
    let V := fun i p => fderiv ℝ (e ∘ c.symm) (u p + t • phi p)
      (W i p + t • fderiv ℝ phi p (EuclideanSpace.single i 1))
    ∃ r : ℝ, 0 < r ∧ (R / 4) * Real.exp (-1) ≤ r ∧ r ≤ R / 4 ∧
      ∃ C : ah9 (n := (n + 1) + 1)
          e axK c0 c1 H0 H1 (c9 / circumference) degree,
        C.arz = A.arz ∧ C.aBB = A.aBB ∧
        C.annulus.map = (closedBall p0 r).piecewise f A.annulus.map ∧
        ∀ i, (C.annulus.column i : aW → EuclideanSpace ℝ (Fin m)) =ᵐ[mu]
          (closedBall p0 r).piecewise (V i) (A.annulus.column i) := by
  classical
  let c := extChartAt (𝓡 ((n + 1) + 1)) q
  let f := fun p => c.symm (u p + t • phi p)
  let V := fun i p => fderiv ℝ (e ∘ c.symm) (u p + t • phi p)
    (W i p + t • fderiv ℝ phi p (EuclideanSpace.single i 1))
  have aiw : 0 < R / 4 := div_pos hR (by norm_num)
  have cQ : (R / 4) * Real.exp (-1) ≤ R / 4 :=
    mul_le_of_le_one_right aiw.le (Real.exp_le_one_iff.mpr (by norm_num))
  have fFn : tsupport phi ⊆ closedBall p0 (R / 4) :=
    hs.trans ((ball_subset_ball cQ).trans ball_subset_closedBall)
  have hc : HasCompactSupport phi :=
    (isCompact_closedBall p0 (R / 4)).of_isClosed_subset (isClosed_tsupport phi) fFn
  have k9C : R / 2 < R := half_lt_self hR
  have k9D : closedBall p0 (R / 4) ⊆ ball p0 (R / 2) :=
    closedBall_subset_ball (by linarith)
  have urg : ball p0 (R / 2) ⊆ S :=
    ((ball_subset_ball k9C.le).trans ball_subset_closedBall).trans hRS
  obtain ⟨hut, hWt, hwt⟩ := k88 hu hp hW hw t
  obtain ⟨hf, hV, hwV, htV⟩ := oyN e he q
    (half_pos hR) k9C hut hWt hwt hK (hKO.trans hOt) h7S
  have hmatch (p : aW) (hl : (R / 4) * Real.exp (-1) ≤ dist p p0)
      (hh : dist p p0 ≤ R / 4) : f p = A.annulus.map p := by
    have hnot : p ∉ tsupport phi := fun h => (not_lt_of_ge hl) (hs h)
    have hpR : p ∈ closedBall p0 R := hh.trans (by linarith)
    simpa only [f, c, Function.comp_apply, image_eq_zero_of_notMem_tsupport hnot,
      smul_zero, add_zero]
      using hmap hpR
  obtain ⟨r, hr, hrl, hrh, B, hBm, hBc⟩ :=
    A.annulus.uo9 isOpen_ball p0 aiw k9D
      (k9D.trans urg) f V hf hV hwV htV hmatch
  let delta := fun p => beta (u p + t • phi p) - beta (u p)
  obtain ⟨hdelta, hzero⟩ := urh (half_pos hR) k9C
    hu hp hc (fFn.trans k9D) hW hw hO hK hKO t cYo h7S aam
  choose Z hZ hwZ using hdelta.2
  have a6q : MemLp delta 2 volume := by
    simpa only [Measure.restrict_univ] using hdelta.1
  have urj (i : Fin 2) : MemLp (Z i) 2 volume := by
    simpa only [Measure.restrict_univ] using hZ i
  have auN : (fun p => axK (e (B.map p))) =ᵐ[mu]
      fun p => lO (c9 / circumference * (A.phase p + delta p)) := by
    filter_upwards [A.cay] with p hp
    have d6A : P.circle.quotient (A.phase p) = (A.annulus.map p).1.2 := by
      apply k7L P.circle
      rw [dmt, ← hp, bb9]
    change (A.phase p : AddCircle circumference) = (A.annulus.map p).1.2 at d6A
    rw [bb9, ← dmt P.circle]
    apply congrArg aSK
    by_cases hpr : p ∈ closedBall p0 r
    · have hpR : p ∈ closedBall p0 R :=
        (closedBall_subset_closedBall (hrh.trans (by linarith))) hpr
      have hnew := hquot _ (hKO (h7S hpR))
      have hold := hquot _ (hKO (cYo hpR))
      change (beta (u p + t • phi p) : AddCircle circumference) =
        (c.symm (u p + t • phi p)).1.2 at hnew
      change (beta (u p) : AddCircle circumference) = (c.symm (u p)).1.2 at hold
      rw [hBm, piecewise_eq_of_mem _ _ _ hpr]
      change (c.symm (u p + t • phi p)).1.2 =
        (A.phase p : AddCircle circumference) +
          ((beta (u p + t • phi p) : AddCircle circumference) -
            (beta (u p) : AddCircle circumference))
      rw [d6A, hnew, hold, ← hmap hpR]
      change (c.symm (u p + t • phi p)).1.2 =
        (c.symm (u p)).1.2 + ((c.symm (u p + t • phi p)).1.2 - (c.symm (u p)).1.2)
      abel
    · have aSL : p ∉ tsupport phi := by
        intro h
        exact hpr (show dist p p0 ≤ r from (hs h).le.trans hrl)
      have hd : delta p = 0 := hzero p aSL
      rw [hBm, piecewise_eq_of_notMem _ _ _ hpr, hd, add_zero]
      exact d6A.symm
  obtain ⟨C, hC0, hC1, hCm, hCc⟩ := A.uqd B
    hc ((fFn.trans (closedBall_subset_closedBall (by linarith))).trans hRS)
    a6q urj hwZ hzero auN
  refine ⟨r, hr, hrl, hrh, C, hC0, hC1, hCm.trans hBm, ?_⟩
  intro i
  rw [hCc]
  exact hBc i
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {axK : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "nu" => volume.restrict (Icc (0 : ℝ) Real.pi)
theorem up9
    (A : ah9 (n := n) e axK c0 c1 H0 H1 k D)
    (he : Continuous e)
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    {x H epsilon R : ℝ} (hx : H < x) (hP : x + H < c9) (hH : H < 1)
    (hepsilon : 0 < epsilon) (hRH : R ≤ H) :
    let u := fun z => A.phase (z + g8 x 0)
    let V := fun i z => A.azH i (z + g8 x 0)
    let b := fun s => H0 (A.arz (s + x))
    ∀ᵐ r ∂volume.restrict (Icc epsilon R),
      let d := fun theta => -r * Real.sin theta * V 0 (r • lO theta) +
        r * Real.cos theta * V 1 (r • lO theta)
      MemLp d 2 nu ∧ ∃ L : ℝ → ℝ,
        AbsolutelyContinuousOnInterval L 0 Real.pi ∧
        (L =ᵐ[nu] fun theta => u (r • lO theta)) ∧
        L 0 = b r ∧ L Real.pi = b (-r) ∧
        (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          L t - L s = ∫ theta in s..t, d theta) ∧
        (∀ (test : aW → ℝ), ContDiff ℝ 1 test → ∀ i : Fin 2,
          (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
            V i z * test z + u z * fderiv ℝ test z (basis i)) =
            r * (∫ theta in (0 : ℝ)..Real.pi,
              L theta * test (r • lO theta) * lO theta i) -
            (basis 1) i * ∫ s in (-r)..r, b s * test (s • basis 0)) ∧
        ∀ gamma : ℝ → M, ContinuousOn gamma (Icc (0 : ℝ) Real.pi) →
          (gamma =ᵐ[nu] fun theta => A.annulus.map
            (r • lO theta + g8 x 0)) →
          ∀ theta ∈ Icc (0 : ℝ) Real.pi,
            axK (e (gamma theta)) = lO (k * L theta) := by
  obtain ⟨hu, hV, hb, f, hf, hval, hcol, htrace⟩ :=
    A.uqa hH0 hH1 hx hP hH
  have w8 (s : ℝ) : s • basis 0 = g8 s 0 := by
    ext i
    fin_cases i <;> simp [g8, EuclideanSpace.basisFun_apply]
  have z4 := oyZ hepsilon hRH
    (fun z => A.phase (z + g8 x 0))
    (fun i z => A.azH i (z + g8 x 0))
    (fun s => H0 (A.arz (s + x))) hu hV hb f hf hval
    (fun i => by simpa only [EuclideanSpace.basisFun_apply] using hcol i)
    (by simpa only [w8] using htrace)
  let T := fun z : aW => z + g8 x 0
  have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume _
  have auN := jvB hepsilon hRH
    (h7O hT isOpen_interior.measurableSet
      (guy hx hP hH) A.cay)
  filter_upwards [z4, auN, ae_restrict_mem measurableSet_Icc] with r hr uqb hrI
  obtain ⟨hm, alh, hd, L, hL, hLA, hL0, uqc, hinc⟩ := hr
  refine ⟨hd, L, hL, hLA, hL0, uqc, hinc, ?_, ?_⟩
  · intro test af3 i
    have hrpos : 0 < r := hepsilon.trans_le hrI.1
    have hrH : r ≤ H := hrI.2.trans hRH
    have hKr : closedBall (0 : aW) r ∩ {z | 0 ≤ z 1} ⊆
        closedBall (0 : aW) H ∩ {z | 0 ≤ z 1} :=
      inter_subset_inter (closedBall_subset_closedBall hrH) Subset.rfl
    let : IsFiniteMeasure (volume.restrict
        (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})) := isFiniteMeasure_restrict.mpr
      ((isCompact_closedBall (0 : aW) r).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)).measure_lt_top.ne
    have huL := (hu.mono_measure (Measure.restrict_mono hKr le_rfl)).integrable
      (by norm_num : (1 : ENNReal) ≤ 2)
    have hVL (j : Fin 2) := ((hV j).mono_measure
      (Measure.restrict_mono hKr le_rfl)).integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hbL := (hb.mono_measure (Measure.restrict_mono
      (Icc_subset_Icc (neg_le_neg hrH) hrH) le_rfl)).integrable
        (by norm_num : (1 : ENNReal) ≤ 2)
    have hLL : Integrable L nu := (hm.integrable (by norm_num)).congr hLA.symm
    apply ozd hrpos _ _ _ L huL hVL hbL hLL _ test af3 i
    intro phi j
    rw [alh phi j]
    congr 2
    apply intervalIntegral.integral_congr_ae_restrict
    have hsub : uIoc (0 : ℝ) Real.pi ⊆ Icc (0 : ℝ) Real.pi := by
      rw [uIoc_of_le Real.pi_pos.le]
      exact Ioc_subset_Icc_self
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hLA] with theta lX
    rw [lX]
  · intro gamma kN dmE
    have hAE : (fun theta => axK (e (gamma theta))) =ᵐ[nu]
        fun theta => lO (k * L theta) := by
      filter_upwards [dmE, hLA, uqb] with theta hg hl ho
      rw [hg, hl]
      exact ho
    have hLc : ContinuousOn L (Icc (0 : ℝ) Real.pi) := by
      simpa only [uIcc_of_le Real.pi_pos.le] using hL.continuousOn
    have hc : ContinuousOn (fun theta => lO (k * L theta))
        (Icc (0 : ℝ) Real.pi) :=
      aDi.continuous.comp_continuousOn
        (continuous_const.continuousOn.mul hLc)
    exact fun theta lX => Measure.eqOn_Icc_of_ae_eq volume Real.pi_pos.ne hAE
      (axK.continuous.comp_continuousOn (he.comp_continuousOn kN)) hc lX
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric Topology
open scoped Topology ContDiff Manifold SchwartzMap
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {axK : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "nu" => volume.restrict (Icc (0 : ℝ) Real.pi)
theorem uqC
    (A : ah9 (n := n) e axK c0 c1 H0 H1 k D)
    (he : ContMDiff (𝓡 n) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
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
    ∀ᵐ r ∂volume.restrict (Icc epsilon R),
      let d := fun theta => (-r * Real.sin theta) • V 0 (r • lO theta) +
        (r * Real.cos theta) • V 1 (r • lO theta)
      MemLp d 2 nu ∧ ∃ gamma : ℝ → M,
        ContinuousOn gamma (Icc (0 : ℝ) Real.pi) ∧
        AbsolutelyContinuousOnInterval (e ∘ gamma) 0 Real.pi ∧
        (gamma =ᵐ[nu] fun theta => A.annulus.map
          (r • lO theta + g8 x 0)) ∧
        gamma 0 = c0 (A.arz (r + x)) ∧
        gamma Real.pi = c0 (A.arz (-r + x)) ∧
        (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          e (gamma t) - e (gamma s) = ∫ theta in s..t, d theta) ∧
        (∀ᵐ theta ∂nu, d theta ∈ range (mfderiv (𝓡 n) (𝓡 m) e (gamma theta))) ∧
        ∀ (test : aW → ℝ), ContDiff ℝ 1 test → ∀ (i : Fin 2) (a : Fin m),
          (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
            V i z a * test z + u z a * fderiv ℝ test z (basis i)) =
            r * (∫ theta in (0 : ℝ)..Real.pi,
              e (gamma theta) a * test (r • lO theta) * lO theta i) -
            (basis 1) i * ∫ s in (-r)..r, b s a * test (s • basis 0) := by
  classical
  let T := fun z : aW => z + g8 x 0
  have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume _
  have hbase := guy hx hP hH
  have ht (i : Fin 2) := jvB hepsilon hRH
    (h7O hT isOpen_interior.measurableSet
      hbase (A.annulus.tangent i))
  have z4 := A.upy he hA hc0 hc1 hH0 hH1
    a8C hx hP hH hepsilon hRH
  obtain ⟨hu, hV, hb, _⟩ := A.oyY
    he hA hc0 hc1 hH0 hH1 a8C hx hP hH
  filter_upwards [z4, ht 0, ht 1, ae_restrict_mem measurableSet_Icc] with r hr ht0 ht1 hrI
  have hrpos : 0 < r := hepsilon.trans_le hrI.1
  have hrH : r ≤ H := hrI.2.trans hRH
  have hKr : closedBall (0 : aW) r ∩ {z | 0 ≤ z 1} ⊆
      closedBall (0 : aW) H ∩ {z | 0 ≤ z 1} :=
    inter_subset_inter (closedBall_subset_closedBall hrH) Subset.rfl
  let : IsFiniteMeasure (volume.restrict
      (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})) := isFiniteMeasure_restrict.mpr
    ((isCompact_closedBall (0 : aW) r).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)).measure_lt_top.ne
  let u := fun theta => e (A.annulus.map (T (r • lO theta)))
  let d := fun theta => (-r * Real.sin theta) • A.annulus.column 0 (T (r • lO theta)) +
    (r * Real.cos theta) • A.annulus.column 1 (T (r • lO theta))
  have hd : MemLp d 2 nu := MemLp.of_eval_piLp (fun a => (hr a).2.2.1)
  obtain ⟨W, hW, hWu, hW0, uro, urp⟩ := urq Real.pi_pos.le u d
    (e (c0 (A.arz (r + x)))) (e (c0 (A.arz (-r + x)))) hd (fun a => by
      obtain ⟨v, _, hva, hv0, k9E, h7T⟩ := (hr a).2.2.2
      exact ⟨v, hva, hv0, k9E, fun s hs => h7T 0 ⟨le_rfl, Real.pi_pos.le⟩ s hs⟩)
  have hWc : ContinuousOn W (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hW.continuousOn
  have hWr : MapsTo W (Icc (0 : ℝ) Real.pi) (range e) :=
    oxZ W Real.pi_pos hWc hei.isClosed_range
      ⟨e (A.annulus.map 0), mem_range_self _⟩
      (hWu.mono fun theta lX => lX ▸ mem_range_self _)
  let gamma := fun theta => if h : W theta ∈ range e then Classical.choose h else A.annulus.map 0
  have kN (theta : ℝ) (lX : theta ∈ Icc (0 : ℝ) Real.pi) :
      e (gamma theta) = W theta := by
    simp only [gamma, dif_pos (hWr lX)]
    exact Classical.choose_spec (hWr lX)
  have dmE : gamma =ᵐ[nu] fun theta => A.annulus.map (T (r • lO theta)) := by
    filter_upwards [hWu, ae_restrict_mem measurableSet_Icc] with theta lX hI
    exact hei.isEmbedding.injective ((kN theta hI).trans lX)
  refine ⟨hd, gamma, hei.isEmbedding.continuousOn_iff.mpr (hWc.congr kN), ?_, dmE,
    hei.isEmbedding.injective ((kN 0 ⟨le_rfl, Real.pi_pos.le⟩).trans hW0),
    hei.isEmbedding.injective ((kN Real.pi ⟨Real.pi_pos.le, le_rfl⟩).trans uro), ?_, ?_, ?_⟩
  · apply urr hW
    rw [uIcc_of_le Real.pi_pos.le]
    exact fun theta lX => (kN theta lX).symm
  · intro s hs t ht'
    rw [kN s hs, kN t ht']
    exact urp s hs t ht'
  · filter_upwards [ht0, ht1, dmE] with theta h0 h1 hga
    obtain ⟨v0, hv0⟩ := h0
    obtain ⟨v1, hv1⟩ := h1
    rw [hga]
    refine ⟨(-r * Real.sin theta) • v0 + (r * Real.cos theta) • v1, ?_⟩
    rw [map_add, map_smul, map_smul, hv0, hv1]
  · intro test af3 i a
    have huL := ((hu.eval_piLp a).mono_measure (Measure.restrict_mono hKr le_rfl)).integrable
      (by norm_num : (1 : ENNReal) ≤ 2)
    have hVL (j : Fin 2) := ((hV j |>.eval_piLp a).mono_measure
      (Measure.restrict_mono hKr le_rfl)).integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hbL := ((hb.eval_piLp a).mono_measure (Measure.restrict_mono
      (Icc_subset_Icc (neg_le_neg hrH) hrH) le_rfl)).integrable
        (by norm_num : (1 : ENNReal) ≤ 2)
    have hvL : Integrable (fun theta => e (gamma theta) a) nu := by
      apply ((hr a).1.integrable (by norm_num)).congr
      filter_upwards [dmE] with theta lX
      rw [lX]
    apply ozd hrpos _ _ _ _ huL hVL hbL hvL _ test af3 i
    intro phi j
    rw [(hr a).2.1 phi j]
    congr 2
    apply intervalIntegral.integral_congr_ae_restrict
    have hsub : uIoc (0 : ℝ) Real.pi ⊆ Icc (0 : ℝ) Real.pi := by
      rw [uIoc_of_le Real.pi_pos.le]
      exact Ioc_subset_Icc_self
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub dmE] with theta lX
    rw [lX]
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory Topology
open scoped ContDiff Manifold
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem uha
    (e : M → E) (he : Qt (𝓡 n) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := n) e)
    (R : E →L[ℝ] aW) (c0 c1 : ℝ → M) (hc0 : Ql c0) (hc1 : Ql c1)
    (H0 H1 : ℝ ≃o ℝ) {frequency D : ℝ} (hf : frequency ≠ 0) (hD : D ≠ 0)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (T : E →L[ℝ] ℝ) {v0 v1 : ℝ} (hne : v0 ≠ v1)
    (h0 : ∀ x, T (e (c0 x)) = v0) (h1 : ∀ x, T (e (c1 x)) = v1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Ql B)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) (hsymm : ∀ q v w, B q v w = B q w v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    (A0 : ah9 (n := n) e R c0 c1 H0 H1 frequency D) :
    ∃ r : ℝ, 0 < r ∧
      ∃ L : ah9 (n := n) e R c0 c1 H0 H1 frequency D,
        ∀ s : ℝ, 0 < s →
          ∀ A : ah9 (n := n) e R c0 c1 H0 H1 frequency D,
            L.annulus.anI B r ≤ A.annulus.anI B s := by
  let cap := A0.annulus.anI B 1 + 1
  have hcap : 0 < cap := by
    have hn := A0.annulus.ouJ B hpos zero_le_one
    dsimp only [cap]
    linarith
  obtain ⟨lo, hi, hlo, hlohi, eq7⟩ :=
    ug6 (R := R) hf hD hH0 hH1
      (he.continuous.comp hc0) (he.continuous.comp hc1) T hne h0 h1
      B hB hei.isEmbedding hb hpos atg hcap
  have aqD : A0.annulus.anI B 1 ≤ cap := by
    dsimp only [cap]
    linarith
  have hone := eq7 A0 1 one_pos aqD
  obtain ⟨r, hr, L, ai4⟩ := uhb e he hei yA
    R c0 c1 hc0 hc1 H0 H1 hf hH0 hH1 B hB hK hb hpos hsymm hC atg
    hlo hlohi.le A0
  have hrpos : 0 < r := hlo.trans_le hr.1
  have hbelow : L.annulus.anI B r ≤ cap :=
    (ai4 1 ⟨hone.1.le, hone.2.le⟩ A0).trans aqD
  have hinterior := eq7 L r hrpos hbelow
  refine ⟨r, hlo.trans hinterior.1, L, ?_⟩
  intro s hs A
  by_cases hA : A.annulus.anI B s ≤ cap
  · have hsI := eq7 A s hs hA
    exact ai4 s ⟨hsI.1.le, hsI.2.le⟩ A
  · exact hbelow.trans (lt_of_not_ge hA).le
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem uf1
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (axj : Qt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : Qt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9)
    (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (q0 q1 : Q.circle.Point) (aie ajd : aZI)
    (A : agw (Q.flow.metric time)
      ((anB Q q0 ∘ ad9) ∘ aie.map)
      ((anB Q q1 ∘ agM) ∘ ajd.map))
    (hA : Qj (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map (interior pJ)) :
    ∃ (H0 H1 : ℝ ≃o ℝ) (D : ℝ), 0 < D ∧
      (∀ x, H0 (x + c9) = H0 x + D) ∧
      (∀ x, H1 (x + c9) = H1 x + D) ∧
      (∀ x, P.circle.quotient (H0 x) = (ad9 x).2) ∧
      ∀ x, P.circle.quotient (H1 x) = (agM x).2 := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let := Q.charts.chartedSpace
  obtain ⟨L0⟩ := jq0 P ad9 hp0 axj a5p
  obtain ⟨L1⟩ := jq0 P agM hp1 aTx bku
  obtain ⟨H0, hH0⟩ := ovg P ad9 L0
  obtain ⟨H1, hH1⟩ := ovg P agM L1
  obtain ⟨-, B, cGs, -, -, -⟩ := gtV Q time _ _ A
  have hfst : Qt (𝓡 ((n + 1) + 1)) (𝓡 (n + 1)) 1
      (Prod.fst : Q.charts.Point → P.charts.Point) :=
    (contMDiff_fst.comp Q.charts.aI7).of_le (by simp)
  have hB : Qj (𝓡 2) (𝓡 (n + 1)) 1 B.map (interior pJ) := by
    rw [cGs]
    exact hfst.comp_contMDiffOn hA
  have hinc (sigma : aZI) (L : ℝ → ℝ) (D : ℝ)
      (hL : ∀ x, L (x + c9) = L x + D) :
      (L ∘ sigma.map) c9 = (L ∘ sigma.map) 0 + D := by
    have hp := sigma.bz4 0
    rw [zero_add] at hp
    change L (sigma.map c9) = L (sigma.map 0) + D
    rw [hp, hL]
  have hdegree : (L0.degree : ℝ) * circumference = (L1.degree : ℝ) * circumference :=
    uf2 P time B hB
      (L0.lift ∘ aie.map) (L1.lift ∘ ajd.map)
      (L0.regular.continuous.comp (k7K aie))
      (L1.regular.continuous.comp (k7K ajd))
      (fun x _ => L0.fcu (aie.map x))
      (fun x _ => L1.fcu (ajd.map x))
      (hinc aie L0.lift _ L0.bz4) (hinc ajd L1.lift _ L1.bz4)
  refine ⟨H0, H1, (L0.degree : ℝ) * circumference,
    mul_pos (by exact_mod_cast L0.joR) P.circle.positive, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa only [hH0] using L0.bz4 x
  · intro x
    simpa only [hH1, hdegree] using L1.bz4 x
  · intro x
    rw [hH0]
    exact L0.fcu x
  · intro x
    rw [hH1]
    exact L1.fcu x
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Band" => Set.prod (Ioo (1 : ℝ) 2) (Ioo (0 : ℝ) 1)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem owG (w : aeI D aaP)
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Ql H)
    (hHs : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    (av3 : ∀ z ∈ ajY,
      V (z + (0, 1)) = V z + bmD D H (3 / 2))
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) :
    InjOn (a1C H V (bmD D H (3 / 2))) ajY := by
  let P := bmD D H (3 / 2)
  let F := a1C H V P
  have hP : 0 < P := guo D w hHc hHs aXS ab7 hinner o9
    (by norm_num : (3 / 2 : ℝ) ∈ Ioo 1 2)
  have hd : ∀ z ∈ ajY, DifferentiableAt ℝ F z :=
    fun z hz => owH D hHs hdV P hz
  have ho : ∀ z ∈ ajY, 𝓝 (F z) ≤ map F (𝓝 z) :=
    fun z hz => k8d D hHc hHs ab7 hinner o9 hdV hP.ne' hz
  have hE : IsOpen (F '' Band) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact ho z hz.1 (Filter.image_mem_map ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz))
  have hJ := (ju1 D w hHs aXS).1
  have hint := owI D hHs hdV hP hJ
  have al5 : (∫⁻ z in Band, ENNReal.ofReal |(fderiv ℝ F z).det|) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => abs_nonneg _)]
    rw [owJ D w hHc hHs aXS ab7 hinner o9 hdV]
    norm_num
  have hcover :=
    ujW D hHc hHs ab7 hinner o9 hdV hP av3 hrange
  have jG : 1 ≤ volume (F '' Band) :=
    owe hE.measurableSet hcover
  have j4 : volume (F '' Band) ≤ 1 :=
    ujX D w hHc hHs aXS ab7 hinner o9 hdV
  have sW : InjOn F Band := ujd
    (isOpen_Ioo.prod isOpen_Ioo) (fun z hz => hd z hz.1) (fun z hz => ho z hz.1)
    jG al5.le
  exact ujY ho
    (owB hd)
    (fun z hz n => owC (H := H) hP.ne' av3 hz n) sW
    (fun a ha k hk => uiY hE hcover j4 ha hk)
theorem ujZ (w : aeI D aaP)
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Ql H)
    (hHs : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    (av3 : ∀ z ∈ ajY,
      V (z + (0, 1)) = V z + bmD D H (3 / 2))
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) :
    IsHomeomorph (dmy H V (bmD D H (3 / 2)) hrange) := by
  have hP := guo D w hHc hHs aXS ab7 hinner o9
    (by norm_num : (3 / 2 : ℝ) ∈ Ioo 1 2)
  have hVc : Qr V ajY :=
    fun z hz => (hdV z hz).continuousAt.continuousWithinAt
  refine ⟨((k8e hHc hVc _).domRestrict).subtype_mk _,
    owK D hHc hHs ab7 hinner o9 hdV hP.ne' hrange, ?_,
    owL D hHc hHs ab7 hinner o9 hVc hdV hP av3 hrange⟩
  intro x y hxy
  exact Subtype.ext (owG D w hHc hHs aXS ab7 hinner o9
    hdV av3 hrange x.property y.property (congrArg Subtype.val hxy))
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uC5
    {alpha beta : ℝ → d6} (ha : Qg ℝ ∞ alpha)
    (hb : Qg ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0)
    (hind : Qu ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    {W U V : Set d6} (hW : Qf W) (hpW : alpha 0 ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ W)
    (hfV : frontier V = frontier U)
    (hnorm : ‖alpha 0‖ = 1) (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4) :
    ∃ H : Qo d6 d6,
      (0 : d6) ∈ H.source ∧ H 0 = alpha 0 ∧
      Qj (𝓡 2) (𝓡 2) ∞ H H.source ∧
      Qj (𝓡 2) (𝓡 2) ∞ H.symm H.target ∧
      (∀ᶠ z in 𝓝 (0 : d6), H z ∈ closure U ↔ 0 ≤ z 0 ∧ 0 ≤ z 1) := by
  obtain ⟨H, h0, bWF, _, hH, hHi, _, mJ, _, kH⟩ :=
    oDx ha hb hA hB hai hbi hbase hind
      hW hpW hU hV hdisj hfU hfV isOpen_univ (mem_univ _)
  have hD : H.MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡 2) :=
    ⟨hH.contMDiffOn.mdifferentiableOn (by simp),
      hHi.contMDiffOn.mdifferentiableOn (by simp)⟩
  let J : (ℝ × ℝ) ≃L[ℝ] d6 := hD.mfderiv h0
  have hd : HasFDerivAt H J.toContinuousLinearMap 0 := by
    change HasFDerivAt H (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) H 0) 0
    rw [mfderiv_eq_fderiv]
    exact ((hH 0 h0).contDiffAt (H.open_source.mem_nhds h0)).differentiableAt
      (by simp) |>.hasFDerivAt
  have htarget : alpha 0 ∈ H.target := bWF ▸ H.map_source h0
  have hzero : H.symm (alpha 0) = 0 := by rw [← bWF, H.left_inv h0]
  have hdi : HasFDerivAt H.symm J.symm.toContinuousLinearMap (alpha 0) := by
    apply H.hasFDerivAt_symm htarget
    simpa only [hzero] using hd
  have hv : J (0, 1) = deriv beta 0 := by
    have hp : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) (0, 1) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)
    have hh := hd.comp_hasDerivAt (f := fun s : ℝ => ((0 : ℝ), s)) 0 hp
    change HasDerivAt (fun s : ℝ => H (0, s)) (J (0, 1)) 0 at hh
    rw [show (fun s : ℝ => H (0, s)) = beta from funext mJ] at hh
    exact hh.deriv.symm
  obtain ⟨positive, wD⟩ : ∃ positive : Bool, ∀ z ∈ H.source,
      H z ∈ closure U ↔ if positive then 0 ≤ z.1 ∧ 0 ≤ z.2
        else z.1 ≤ 0 ∨ z.2 ≤ 0 := by
    rcases kH with hs | hs
    · exact ⟨true, hs⟩
    · exact ⟨false, hs⟩
  have yQ : ∀ᶠ z in 𝓝 (alpha 0), z ∈ closure U ↔
      if positive then 0 ≤ (H.symm z).1 ∧ 0 ≤ (H.symm z).2
      else (H.symm z).1 ≤ 0 ∨ (H.symm z).2 ≤ 0 := by
    filter_upwards [H.open_target.mem_nhds htarget] with z hz
    simpa only [H.right_inv hz] using wD (H.symm z) (H.map_target hz)
  have mo := oDy hnorm J.symm hdi hzero
    (by simpa only [ContinuousLinearEquiv.symm_symm, hv] using as2)
    hsub positive yQ
  let e := m8
  let F := e.toHomeomorph.toOpenPartialHomeomorph.trans H
  have hF0 : (0 : d6) ∈ F.source :=
    ⟨mem_univ _, by change e 0 ∈ H.source; simpa only [map_zero] using h0⟩
  have hF : Qi ℝ ∞ F F.source :=
    hH.comp e.contDiff.contDiffOn (fun _ hz => hz.2)
  have hFi : Qi ℝ ∞ F.symm F.target :=
    e.symm.contDiff.comp_contDiffOn (hHi.mono (fun _ hz => hz.1))
  refine ⟨F, hF0, ?_, contMDiffOn_iff_contDiffOn.mpr hF,
    contMDiffOn_iff_contDiffOn.mpr hFi, ?_⟩
  · change H (e 0) = alpha 0
    rw [map_zero, bWF]
  · filter_upwards [F.open_source.mem_nhds hF0] with z hz
    have hh := wD (e z) hz.2
    change H (e z) ∈ closure U ↔ 0 ≤ z 0 ∧ 0 ≤ z 1
    simpa [e, m8, mo] using hh
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem oFI
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {T r : ℝ}
    (hr : 0 < r) (hrT : r < T) (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : Qf K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ K)
    (hfV : frontier V = gamma '' Icc 0 T ∪ K)
    (F : Qo (ℝ × ℝ) d6)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source)
    (hF : Qi ℝ ∞ F F.source) (hFi : Qi ℝ ∞ F.symm F.target)
    (hsub : F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ closure U)
    (terminal vertical : Bool)
    (mJ : ∀ s ∈ Icc (0 : ℝ) r,
      F (if vertical then (0, s) else (s, 0)) = gamma (if terminal then T - s else s)) :
    ∀ s ∈ Ioo (0 : ℝ) r, ∃ W : Set d6,
      IsOpen W ∧ gamma (if terminal then T - s else s) ∈ W ∧
      W ∩ closure U ⊆ F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} := by
  obtain ⟨face, hc, _, hone, htwo, C, basis, _, _, hs, o7, fq⟩ :=
    d61 F hr hsource hF hFi
  let k : Fin 3 := if vertical then 1 else 2
  have u6 (t : ℝ) : (face.boundary k).map t =
      F (if vertical then (0, t * r) else (t * r, 0)) := by
    cases vertical
    · exact htwo t
    · exact hone t
  have uIn : (face.boundary k).map '' Icc (0 : ℝ) 1 ⊆ gamma '' Icc 0 T := by
    rintro z ⟨t, ht, rfl⟩
    have htr : t * r ∈ Icc (0 : ℝ) r :=
      ⟨mul_nonneg ht.1 hr.le, by nlinarith [ht.2]⟩
    rw [u6, mJ _ htr]
    refine ⟨if terminal then T - t * r else t * r, ?_, rfl⟩
    cases terminal
    · exact ⟨htr.1, htr.2.trans hrT.le⟩
    · change T - t * r ∈ Icc (0 : ℝ) T
      exact ⟨by linarith [htr.2], by linarith [htr.1]⟩
  intro s hsr
  have hp : (if terminal then T - s else s) ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨hsr.1, hsr.2.trans hrT⟩
    · change T - s ∈ Ioo (0 : ℝ) T
      exact ⟨by linarith [hsr.2], by linarith [hsr.1]⟩
  have u7 : s / r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hsr.1 hr, (div_lt_one hr).mpr hsr.2⟩
  have hpoint : (face.boundary k).map (s / r) = gamma (if terminal then T - s else s) := by
    rw [u6, div_mul_cancel₀ _ hr.ne', mJ s (Ioo_subset_Icc_self hsr)]
  obtain ⟨W, hW, hpW, hcover⟩ := uIf
    hg hinj l7 hp hK (kO _ hp) hU hV hdisj hfU hfV
      face C basis hs o7 fq (hc ▸ hsub) k uIn u7 hpoint
  exact ⟨W, hW, hpW, hc ▸ hcover⟩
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
theorem uQn
    (N : ajz)
    {U V : Set d6}
    (hU : IsOpen U) (hV : IsOpen V) (hpV : IsPreconnected V)
    (hbV : ¬ Bornology.IsBounded V) (hd : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    {a b z w T epsilon : ℝ}
    (agL : r9 1 '' Icc a b ⊆ frontier U)
    (p8 : b - a < acA)
    (hz : z ∈ Icc a b) (hw : w ∈ Icc a b) (hT : 0 < T)
    {gamma : ℝ → d6}
    (hg : Ql gamma) (hi : InjOn gamma (Icc 0 T))
    (h0 : gamma 0 = r9 1 z)
    (h1 : gamma T = r9 1 w)
    (hprefix : ∀ t ∈ Ioo 0 T, gamma t ∈ U)
    (hleft : epsilon ≤ aki N.metric 1 a z)
    (hright : epsilon ≤ aki N.metric 1 z b) :
    ∃ U' V' : Set d6,
      IsOpen U' ∧ IsOpen V' ∧ IsPathConnected U' ∧ IsPathConnected V' ∧
      Bornology.IsBounded U' ∧ ¬ Bornology.IsBounded V' ∧ Disjoint U' V' ∧
      U' ∪ V' =
        (r9 1 '' Icc (min z w) (max z w) ∪ gamma '' Icc 0 T)ᶜ ∧
      frontier U' =
        r9 1 '' Icc (min z w) (max z w) ∪ gamma '' Icc 0 T ∧
      frontier V' =
        r9 1 '' Icc (min z w) (max z w) ∪ gamma '' Icc 0 T ∧
      Qf (closure U') ∧ U' ⊆ U ∧ closure U' ⊆ closure U ∧
      closure U' ⊆ ap4 ∧
      aki N.metric 1 (min z w) (max z w) ≤
        aki N.metric 1 a b - epsilon := by
  have hzw : z ≠ w := by
    intro heq
    have aAW : gamma 0 = gamma T := by rw [h0, h1, heq]
    exact hT.ne (hi ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ aAW)
  have rP :
      (gamma 0 = r9 1 (min z w) ∧
        gamma T = r9 1 (max z w)) ∨
      (gamma 0 = r9 1 (max z w) ∧
        gamma T = r9 1 (min z w)) := by
    rcases le_total z w with h | h
    · exact Or.inl (by simpa only [min_eq_left h, max_eq_right h] using And.intro h0 h1)
    · exact Or.inr (by simpa only [min_eq_right h, max_eq_left h] using And.intro h0 h1)
  obtain ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', hc', bLD, daw, hk',
      aGe, hclosure, aYz⟩ :=
    lcp hU hV hpV hbV hd hcover cW hsub
      agL (le_min hz.1 hw.1) (min_lt_max.mpr hzw) (max_le hz.2 hw.2)
      p8 hT hg hi rP hprefix
  have bdl : aki N.metric 1 (min z w) (max z w) ≤
      aki N.metric 1 a b - epsilon := by
    rcases le_total z w with h | h
    · have bBU :=
        (fLD N one_ne_zero hz.1 h hw.2).1
      simpa only [min_eq_left h, max_eq_right h] using
        bBU.trans (sub_le_sub_left hleft _)
    · have bBU :=
        (fLD N one_ne_zero hw.1 h hz.2).2
      simpa only [min_eq_right h, max_eq_left h] using
        bBU.trans (sub_le_sub_left hright _)
  exact ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', hc', bLD, daw, hk',
    aGe, hclosure, aYz, bdl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem oD9
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    {r : ℝ} (hr : 0 < r) (positive : Bool)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i t, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})) :
    let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
    let A := ⋃ i, ⋃ (_ : occupied i),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    IsCompact A ∧ closure (interior A) = A ∧
      frontier A ⊆
        ((fun t : ℝ => H (0, t * r)) '' Icc (0 : ℝ) 1 ∪
          (fun t : ℝ => H (t * r, 0)) '' Icc (0 : ℝ) 1) ∪
        ⋃ i, ⋃ (_ : occupied i),
          (fun t : ℝ => F i ((1 - t) * r, t * r)) '' Icc (0 : ℝ) 1 := by
  classical
  dsimp only
  choose face hc hzero hone htwo aM4 using fun i =>
    d61 (F i) hr (hsource i) (hF i) (hFi i)
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let A := ⋃ i : {i : Bool × Bool // occupied i}, (face i).carrier
  have hA : A = ⋃ i, ⋃ (_ : occupied i),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} := by
    ext z
    simp only [A, mem_iUnion, Subtype.exists, hc]
  have hcompact : IsCompact A := isCompact_iUnion (fun i => (face i).gvA)
  have l7 : closure (interior A) = A := by
    apply Poincare.Topology.fF7
      (fun i : {i : Bool × Bool // occupied i} => (face i).carrier)
      (fun i => (face i).aoL)
    intro i
    obtain ⟨C, b, _, _, hs, o7, _⟩ := aM4 i
    rw [o7]
    exact ckN C b hs
  rw [← hA]
  refine ⟨hcompact, l7, ?_⟩
  have ht {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * r ∈ Icc (0 : ℝ) r :=
    ⟨mul_nonneg ht.1 hr.le, by nlinarith [ht.2]⟩
  have hsub (i : Bool × Bool) : (face i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) := by
    rw [hc]
    exact aus i
  have bVN (i : Bool × Bool) (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) :
      ((face i).boundary 1).map t = H (aey 0 i (0, t * r)) := by
    rw [hone, kJ i _ (ht ht')]
  have a1l (i : Bool × Bool) (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) :
      ((face i).boundary 2).map t = H (aey 0 i (t * r, 0)) := by
    rw [htwo, fO i _ (ht ht')]
  have fe9 (i : Bool × Bool) (t : ℝ) :
      ((face i).boundary 0).map t =
        (1 - t) • H (aey 0 i (r, 0)) +
          t • H (aey 0 i (0, r)) := by
    rw [hzero, ahd, fO i r ⟨hr.le, le_rfl⟩,
      kJ i r ⟨hr.le, le_rfl⟩]
  cases positive
  · let idx : Fin 3 → Bool × Bool := ![(false, false), (false, true), (true, false)]
    have heq : A = ⋃ j : Fin 3, (face (idx j)).carrier := by
      ext z
      constructor
      · intro hz
        obtain ⟨⟨⟨i, j⟩, hij⟩, hi⟩ := mem_iUnion.mp hz
        cases i <;> cases j
        · exact mem_iUnion.mpr ⟨0, hi⟩
        · exact mem_iUnion.mpr ⟨1, hi⟩
        · exact mem_iUnion.mpr ⟨2, hi⟩
        · exact (hij rfl).elim
      · intro hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        refine mem_iUnion.mpr ⟨⟨idx j, ?_⟩, hj⟩
        fin_cases j <;> decide
    rw [heq]
    have cW := uDI H r face hsub
      bVN a1l fe9 aM4
    intro z hz
    rcases cW hz with (hv | hh) | htop
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr hh)
    · obtain ⟨j, t, htr, htz⟩ := mem_iUnion.mp htop
      apply Or.inr
      refine mem_iUnion.mpr ⟨idx j, mem_iUnion.mpr ⟨?_, t, htr, ?_⟩⟩
      · fin_cases j <;> decide
      · exact (hzero (idx j) t).symm.trans htz
  · have heq : A = (face (true, true)).carrier := by
      ext z
      simp [A, occupied]
    rw [heq, (face (true, true)).bLg]
    intro z hz
    obtain ⟨k, t, htr, rfl⟩ := mem_iUnion.mp hz
    fin_cases k
    · apply Or.inr
      refine mem_iUnion.mpr ⟨(true, true), mem_iUnion.mpr ⟨rfl, t, htr, ?_⟩⟩
      exact (hzero (true, true) t).symm
    · apply Or.inl (Or.inl ?_)
      refine ⟨t, htr, ?_⟩
      change H (0, t * r) = ((face (true, true)).boundary 1).map t
      have h := (bVN (true, true) t htr).symm
      simp only [awP, ↓reduceIte, Prod.fst_zero, Prod.snd_zero,
        add_zero] at h
      exact h
    · apply Or.inl (Or.inr ?_)
      refine ⟨t, htr, ?_⟩
      change H (t * r, 0) = ((face (true, true)).boundary 2).map t
      have h := (a1l (true, true) t htr).symm
      simp only [awP, ↓reduceIte, Prod.fst_zero, Prod.snd_zero,
        add_zero] at h
      exact h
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
theorem uGF
    {eta : ℝ → d6} {u T : ℝ}
    (he : Qg ℝ ∞ eta) (huT : u < T)
    {S : Set d6} (abP : MapsTo eta (Ioo u T) S)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap (eta T))
    (hzero : phi (eta T) = 0)
    (aij : ∀ᶠ z in 𝓝 (eta T), z ∈ S → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    0 ≤ (L (-deriv eta T)).1 ∧ 0 ≤ (L (-deriv eta T)).2 := by
  have hd : HasDerivAt (phi ∘ eta) (L (deriv eta T)) T :=
    jw.comp_hasDerivAt T ((he.differentiable (by simp) T).hasDerivAt)
  have hn : ∀ᶠ t in 𝓝[<] T, eta t ∈ S →
      0 ≤ (phi (eta t)).1 ∧ 0 ≤ (phi (eta t)).2 :=
    (he.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually aij
  have atw : L (deriv eta T) ≤ (0 : ℝ × ℝ) := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    filter_upwards [hn, Ioo_mem_nhdsLT huT] with t ht htu
    have hq := ht (abP htu)
    change (t - T)⁻¹ • (phi (eta t) - phi (eta T)) ≤ (0 : ℝ × ℝ)
    rw [hzero, sub_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero'.mpr (sub_neg.mpr htu.2)).le hq.1,
      mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero'.mpr (sub_neg.mpr htu.2)).le hq.2⟩
  constructor
  · simpa only [map_neg, Prod.fst_neg] using neg_nonneg.mpr atw.1
  · simpa only [map_neg, Prod.snd_neg] using neg_nonneg.mpr atw.2
theorem oFa
    (G : RiemannianMetric 2 d6)
    {alpha eta : ℝ → d6} {A u T c : ℝ}
    (ha : Qg ℝ ∞ alpha)
    (hA : 0 < A) (huT : u < T) (hc : 0 < c)
    (eNJ : G.og alpha (Icc 0 A))
    (bPc : G.og eta (Icc u T))
    (nZ : eta T = alpha A)
    {U : Set d6} (hU : IsOpen U)
    (kH : MapsTo alpha (Icc 0 A) (frontier U)) (lU : MapsTo eta (Ioo u T) U) :
    deriv eta T ≠ c • deriv alpha A := by
  intro abx
  let zeta := fun t : ℝ => alpha (c * t + (A - c * T))
  have apA : c * T + (A - c * T) = A := by ring
  have uGG : zeta T = alpha A := by dsimp only [zeta]; rw [apA]
  have eNK : HasDerivAt alpha (deriv alpha A) (c * T + (A - c * T)) := by
    rw [apA]
    exact (ha.differentiable (by simp) A).hasDerivAt
  have uGH : HasDerivAt zeta (c • deriv alpha A) T := by
    simpa only [zeta, Function.comp_def, id_eq, mul_one] using!
      eNK.scomp T (((hasDerivAt_id T).const_mul c).add_const (A - c * T))
  have heg : G.og eta {T} := by
    intro t ht
    have heq : t = T := ht
    subst t
    exact bPc T ⟨huT.le, le_rfl⟩
  have hzg : G.og zeta {T} := by
    intro t ht
    have heq : t = T := ht
    subst t
    apply eNJ.bip c (A - c * T)
    simpa only [mem_preimage, apA] using (right_mem_Icc.mpr hA.le)
  have hagree : eta =ᶠ[𝓝 T] zeta :=
    heg.dNj hzg (mem_singleton T) (eta T) (by simp)
      (nZ.trans uGG.symm) (by
        simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
          abx.trans uGH.deriv.symm)
  have ldH : Tendsto (fun t : ℝ => c * t + (A - c * T)) (𝓝[<] T) (𝓝 A) := by
    have hcont : ContinuousAt (fun t : ℝ => c * t + (A - c * T)) T := by fun_prop
    simpa only [apA] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, htu⟩, htpos⟩ :=
    ((hagree.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT huT) |>.and
      (ldH.eventually_const_lt hA)).exists
  have htA : c * t + (A - c * T) < A := by nlinarith [htu.2, hc]
  have cW : eta t ∈ frontier U := by
    rw [ht]
    exact kH ⟨htpos.le, htA.le⟩
  exact (show eta t ∉ U by simpa only [hU.interior_eq] using cW.2) (lU htu)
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
theorem uDB
    (N : ajz) (e : d6 → d6)
    (he : Qg ℝ ∞ e) {height : ℝ → ℝ} (hh : Measurable height)
    {S T : Set ℝ} (hS : Qp S) (hT : Qp T)
    (hinj : InjOn (fun a => e !₂[a, height a]) S)
    (l7 : ∀ a ∈ S, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, height a]))
    {target : ℝ → d6} (htarget : Qg ℝ ∞ target)
    (eNy : InjOn target T)
    (j6 : ∀ a ∈ S, e !₂[a, height a] ∈ target '' T)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ a ∈ S, ∀ v : d6,
      c ^ 2 * (aot N.metric 1 a ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e !₂[a, height a])
          (fderiv ℝ e !₂[a, height a] v) (fderiv ℝ e !₂[a, height a] v)) :
    ENNReal.ofReal c * (∫⁻ a in S, ENNReal.ofReal (aot N.metric 1 a)) ≤
      ∫⁻ t in T, ENNReal.ofReal
        (Real.sqrt (N.metric.inner (target t) (deriv target t) (deriv target t))) := by
  classical
  rcases S.eq_empty_or_nonempty with bSz | hNonempty
  · simp [bSz]
  have hInv (a : S) :
      ∃ F : Qo d6 d6,
        !₂[a.1, height a.1] ∈ F.source ∧
        (F : d6 → d6) = e ∧
        Qi ℝ ∞ F.symm F.target := by
    obtain ⟨F, hpoint, _, hF, _, hFi⟩ :=
      d6W isOpen_univ
        (contMDiff_iff_contDiff.mpr he).contMDiffOn (mem_univ !₂[a.1, height a.1])
        (l7 a a.2)
    exact ⟨F, hpoint, hF, hFi⟩
  choose F hpoint hF hFi using hInv
  obtain ⟨C, gvl, btb⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : S => (F a).source) (fun a => (F a).open_source)
  have uDC : C.Nonempty := by
    obtain ⟨a, ha⟩ := hNonempty
    have hmem : !₂[a, height a] ∈ ⋃ b : S, (F b).source :=
      mem_iUnion.mpr ⟨⟨a, ha⟩, hpoint ⟨a, ha⟩⟩
    rw [← btb] at hmem
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    obtain ⟨hbC, _⟩ := mem_iUnion.mp hb
    exact ⟨b, hbC⟩
  obtain ⟨v, hv⟩ := gvl.exists_eq_range uDC
  have hcover (a : ℝ) (ha : a ∈ S) : ∃ n : ℕ, !₂[a, height a] ∈ (F (v n)).source := by
    have hmem : !₂[a, height a] ∈ ⋃ b : S, (F b).source :=
      mem_iUnion.mpr ⟨⟨a, ha⟩, hpoint ⟨a, ha⟩⟩
    rw [← btb] at hmem
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    obtain ⟨hbC, fB9⟩ := mem_iUnion.mp hb
    rw [hv] at hbC
    obtain ⟨n, rfl⟩ := hbC
    exact ⟨n, fB9⟩
  let A : ℕ → Set ℝ := fun n => S ∩ (fun a => !₂[a, height a]) ⁻¹' (F (v n)).source
  have r7 : Measurable (fun a => (!₂[a, height a] : d6)) := by fun_prop
  have hA (n : ℕ) : Qp (A n) :=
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
  have hP (n : ℕ) : Qp (P n) := MeasurableSet.disjointed hA n
  have aFO (n : ℕ) : P n ⊆ S := (disjointed_subset A n).trans inter_subset_left
  have bam (n : ℕ) (a : ℝ) (ha : a ∈ P n) :
      !₂[a, height a] ∈ (F (v n)).source := (disjointed_subset A n ha).2
  have dQf : (⋃ n, P n) = S := by rw [iUnion_disjointed, lct]
  let B : ℕ → Set ℝ := fun n => jwX e height (P n) target T
  have hlocal (n : ℕ) : Qp (B n) ∧
      ENNReal.ofReal c * (∫⁻ a in P n, ENNReal.ofReal (aot N.metric 1 a)) ≤
        ∫⁻ t in B n, ENNReal.ofReal
          (Real.sqrt (N.metric.inner (target t) (deriv target t) (deriv target t))) :=
    uDx N e (he.differentiable (by simp))
      (F (v n)) (hF (v n)) (hFi (v n)) (hP n) hT hh htarget eNy (bam n)
      (fun a ha => j6 a (aFO n ha)) hc (fun a ha => hbound a (aFO n ha))
  have lcu : Pairwise (fun n m => Disjoint (B n) (B m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro t htn htm
    obtain ⟨_, a, ha, hat⟩ := htn
    obtain ⟨_, a', ha', g5Y⟩ := htm
    have haa' := hinj (aFO n ha) (aFO m ha') (hat.trans g5Y.symm)
    exact Set.disjoint_left.mp (disjoint_disjointed A hnm) ha (haa'.symm ▸ ha')
  have hBsub : (⋃ n, B n) ⊆ T := by
    intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact hn.1
  calc
    _ = ∑' n, ENNReal.ofReal c *
        (∫⁻ a in P n, ENNReal.ofReal (aot N.metric 1 a)) := by
      rw [← dQf, lintegral_iUnion hP (disjoint_disjointed A), ENNReal.tsum_mul_left]
    _ ≤ ∑' n, ∫⁻ t in B n, ENNReal.ofReal
        (Real.sqrt (N.metric.inner (target t) (deriv target t) (deriv target t))) :=
      ENNReal.tsum_le_tsum (fun n => (hlocal n).2)
    _ = ∫⁻ t in ⋃ n, B n, ENNReal.ofReal
        (Real.sqrt (N.metric.inner (target t) (deriv target t) (deriv target t))) :=
      (lintegral_iUnion (fun n => (hlocal n).1) lcu _).symm
    _ ≤ _ := lintegral_mono_set hBsub
theorem lcv
    (N : ajz) (e : d6 → d6)
    (he : Qg ℝ ∞ e) {height : ℝ → ℝ} (hh : Measurable height)
    {S : Set ℝ} (hS : Qp S) {l u : ℝ} (hSsub : S ⊆ Icc l u)
    (hinj : InjOn (fun a => e !₂[a, height a]) S)
    (l7 : ∀ a ∈ S, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, height a]))
    {target : ℝ → d6} (htarget : Qg ℝ ∞ target)
    {a b : ℝ} (hab : a ≤ b) (eNy : InjOn target (Icc a b))
    (hunit : ∀ t ∈ Icc a b,
      N.metric.inner (target t) (deriv target t) (deriv target t) = 1)
    (j6 : ∀ s ∈ S, e !₂[s, height s] ∈ target '' Icc a b)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ s ∈ S, ∀ v : d6,
      c ^ 2 * (aot N.metric 1 s ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e !₂[s, height s])
          (fderiv ℝ e !₂[s, height s] v) (fderiv ℝ e !₂[s, height s] v)) :
    c * (∫ s in S, aot N.metric 1 s) ≤ b - a := by
  have uj := uDB N e he hh hS
    measurableSet_Icc hinj l7 htarget eNy j6 hc hbound
  have uDD :
      (∫⁻ t in Icc a b, ENNReal.ofReal
        (Real.sqrt (N.metric.inner (target t) (deriv target t) (deriv target t)))) =
        ENNReal.ofReal (b - a) := by
    calc
      _ = ∫⁻ _ in Icc a b, (1 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro t ht
        change ENNReal.ofReal (Real.sqrt
          (N.metric.inner (target t) (deriv target t) (deriv target t))) = 1
        rw [hunit t ht, Real.sqrt_one, ENNReal.ofReal_one]
      _ = _ := by simp
  have hs := (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
  rw [uDD, ← ofReal_integral_eq_lintegral_ofReal
    (hs.integrableOn_Icc.mono_set hSsub)
    (Eventually.of_forall (fun _ => Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_mul hc] at uj
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp uj
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Matrix ENNReal
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uEE
    (N : ajz) (e : d6 → d6)
    (he : Qg ℝ ∞ e) {height : ℝ → ℝ} (hh : Measurable height)
    (ldE : ∀ a, 0 ≤ height a)
    {Good : Set ℝ} (aMv : Qp Good) (dAH : Good =ᵐ[volume] univ)
    {delta r alpha R rho kappa : ℝ}
    (hdelta : 0 < delta) (aGb : delta < 1 / 100) (hr : 0 < r)
    (fO : r < aki N.metric 1 0 acA)
    (aqn : N.bdL delta r) (aal : 100 * delta / r ≤ alpha)
    (hR : 0 < R) (jD : 0 < rho) (aaS : 0 < kappa)
    (hangle : kappa * rho ≤ Real.pi / 4)
    (cll : rho ≤ 3 * r / (1600 * delta))
    (aeW : aAU N.metric < (1 - delta) ^ 2 * R * (r / 10))
    (acX : ∀ a ∈ Ico (0 : ℝ) acA,
      aD1 N.metric N.connection 1 a ≤ alpha →
      InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)))
    (hfocus : ∀ a ∈ Ico (0 : ℝ) acA,
      aD1 N.metric N.connection 1 a ≤ alpha →
      ∀ b ∈ Ico (0 : ℝ) acA,
        aD1 N.metric N.connection 1 b ≤ alpha → a < b →
        (∃ t ∈ Icc 0 (height a), ∃ s ∈ Icc 0 (height b),
          e !₂[a, t] = e !₂[b, s]) →
        (Real.cos (kappa * rho) * aki N.metric 1 a b ≤
          (Real.sin (kappa * rho) / kappa) *
            aMs N.metric N.connection 1 a b) ∨
        (Real.cos (kappa * rho) * aki N.metric 1 b (a + acA) ≤
          (Real.sin (kappa * rho) / kappa) *
            aMs N.metric N.connection 1 b (a + acA)))
    (d7 : ∀ x : d6, x 0 ∈ Ico (0 : ℝ) acA →
      aD1 N.metric N.connection 1 (x 0) ≤ alpha →
      x 1 ∈ Icc 0 (height (x 0)) → ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v)
            (mfderiv (𝓡 2) (𝓡 2) e x v))
    (himage : ∀ x : d6, x 0 ∈ Ico (0 : ℝ) acA →
      aD1 N.metric N.connection 1 (x 0) ≤ alpha →
      x 1 ∈ Icc 0 (height (x 0)) → e x ∈ ap4)
    (uGr : ∀ a ∈ Ico (0 : ℝ) acA,
      aD1 N.metric N.connection 1 a ≤ alpha →
      height a < R →
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, height a]))
    (o9 : ∀ a ∈ Ico (0 : ℝ) acA,
      aD1 N.metric N.connection 1 a ≤ alpha →
      height a < R → a ∈ Good → ‖e !₂[a, height a]‖ = 2) :
    (3 / 4 : ℝ) * aki N.metric 1 0 acA <
      aki N.metric 2 0 acA := by
  obtain ⟨E, hE, bai, h9I, hS, hZ, hinj, _, atN, tO⟩ :=
    uGs N e
      (he.differentiable (by simp)) hh
      hdelta aGb hr fO aqn aal hR jD aaS hangle cll aeW
      acX hfocus d7 himage
  let Z : Set ℝ :=
    ((Ico (0 : ℝ) acA ∩
      {s | aD1 N.metric N.connection 1 s ≤ alpha}) \ E) ∩
        {s | height s < R}
  have b9l : Z = ((Ico (0 : ℝ) acA ∩
      {s | aD1 N.metric N.connection 1 s ≤ alpha}) \ E) ∩
        {s | height s < R} := rfl
  have eNI : Z ⊆ Ico (0 : ℝ) acA := by
    intro a ha
    exact ha.1.1.1
  have erH : ∀ a ∈ Z ∩ Good, ‖e !₂[a, height a]‖ = 2 := by
    intro a ha
    exact o9 a ha.1.1.1.1 ha.1.1.1.2 ha.1.2 ha.2
  have hZinj : InjOn (fun a => e !₂[a, height a]) Z := by
    intro a ha b hb hab
    have hpair : !₂[a, height a] = !₂[b, height b] := by
      apply hinj
      · exact ⟨ha.1, ⟨ldE a, le_rfl⟩⟩
      · exact ⟨hb.1, ⟨ldE b, le_rfl⟩⟩
      · exact hab
    have jU := congrArg (fun z : d6 => z 0) hpair
    simpa only [Matrix.cons_val_zero] using jU
  have uGt : ∀ a ∈ Z,
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, height a]) := by
    intro a ha
    exact uGr a ha.1.1.1 ha.1.1.2 ha.2
  have fLr : ∀ a ∈ Z, ∀ v : d6,
      (1 - delta) ^ 2 *
          (aot N.metric 1 a ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e !₂[a, height a])
          (fderiv ℝ e !₂[a, height a] v) (fderiv ℝ e !₂[a, height a] v) := by
    intro a ha v
    convert d7 !₂[a, height a] ha.1.1.1 ha.1.1.2
        ⟨ldE a, le_rfl⟩ v using 1 <;>
      simp only [mfderiv_eq_fderiv, Matrix.cons_val_zero]
    all_goals rfl
  have r8 := uDR N e
    he hh (hZ.inter aMv) (inter_subset_left.trans eNI)
    (hZinj.mono inter_subset_left) (fun a ha => uGt a ha.1) erH
    (sub_nonneg.mpr (by linarith)) (fun a ha => fLr a ha.1)
  have hAE : (Z ∩ Good : Set ℝ) =ᵐ[volume] Z := inter_ae_eq_left_of_ae_eq_univ dAH
  rw [setIntegral_congr_set hAE] at r8
  have dlr : (1 - delta) *
      (∫ s in Z, aot N.metric 1 s) ≤
      aki N.metric 2 0 acA := by
    simpa only [b9l] using r8
  have eKE : (3 / 4 : ℝ) *
      aki N.metric 1 0 acA <
      (1 - delta) * (∫ s in Z, aot N.metric 1 s) := by
    simpa only [Z] using tO
  exact eKE.trans_le dlr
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
theorem oIb
    {gamma : ℝ → d6} {T r : ℝ} (hr : 0 < r) (hrT : r < T)
    (hinj : InjOn gamma (Ico 0 T))
    (H : Qo (ℝ × ℝ) d6) (hbase : H 0 = gamma 0)
    (mJ : ∀ s : ℝ, H (s, 0) = gamma s)
    (aEv : ∀ s : ℝ, H (0, s) = gamma (T - s))
    (F : Bool × Bool → Qo (ℝ × ℝ) d6)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r, F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r, F i (0, s) = H (aey 0 i (0, s)))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (positive terminal : Bool) :
    ∀ i : Bool × Bool, (if positive then i = (true, true) else i ≠ (true, true)) →
      gamma (if terminal then T - r else r) ∈
        F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} →
      i = if terminal then (positive, true) else (true, positive) := by
  let C (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  let p := if terminal then T - r else r
  let q := H.symm (gamma p)
  have aM4 (i : Bool × Bool) (hz : gamma p ∈ C i) :
      (if i.1 then 0 ≤ q.1 else q.1 ≤ 0) ∧
        (if i.2 then 0 ≤ q.2 else q.2 ≤ 0) := by
    obtain ⟨_, ⟨hs, u, hu, rfl⟩, heq⟩ := aus i hz
    have hq : q = aey 0 i u := by
      change H.symm (gamma p) = _
      rw [← heq, H.left_inv hs]
    rw [hq]
    rcases i with ⟨i, j⟩
    cases i <;> cases j <;> simp [awP, hu.1, hu.2]
  have htip : gamma p ∈ C (true, true) := by
    cases terminal
    · refine ⟨(r, 0), ⟨hr.le, le_rfl, by simp⟩, ?_⟩
      simpa [p, awP, mJ] using fO (true, true) r ⟨hr.le, le_rfl⟩
    · refine ⟨(0, r), ⟨le_rfl, hr.le, by simp⟩, ?_⟩
      simpa [p, awP, aEv] using kJ (true, true) r ⟨hr.le, le_rfl⟩
  have hqpos : 0 ≤ q.1 ∧ 0 ≤ q.2 := aM4 (true, true) htip
  have jyl : gamma p ∈ H.target := by
    obtain ⟨u, hu, heq⟩ := aus (true, true) htip
    exact heq ▸ H.map_source hu.1
  have hp : p ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨hr, hrT⟩
    · exact ⟨sub_pos.mpr hrT, sub_lt_self T hr⟩
  have a7I : q ≠ 0 := by
    intro hzero
    have heq : gamma p = gamma 0 := by
      rw [← H.right_inv jyl]
      change H q = gamma 0
      rw [hzero, hbase]
    have hpzero := hinj ⟨hp.1.le, hp.2⟩ ⟨le_rfl, hp.1.trans hp.2⟩ heq
    exact hp.1.ne' hpzero
  intro i hi bb2
  cases positive
  · have hci := aM4 i bb2
    cases terminal
    · have abZ : gamma p ∈ C (true, false) := by
        refine ⟨(r, 0), ⟨hr.le, le_rfl, by simp⟩, ?_⟩
        simpa [p, awP, mJ] using fO (true, false) r ⟨hr.le, le_rfl⟩
      have hq2 : q.2 = 0 := le_antisymm (aM4 (true, false) abZ).2 hqpos.2
      have hq1 : 0 < q.1 := lt_of_le_of_ne hqpos.1 (fun heq => a7I (Prod.ext heq.symm hq2))
      rcases i with ⟨i, j⟩
      cases i <;> cases j <;> simp_all <;> linarith
    · have abZ : gamma p ∈ C (false, true) := by
        refine ⟨(0, r), ⟨le_rfl, hr.le, by simp⟩, ?_⟩
        simpa [p, awP, aEv] using kJ (false, true) r ⟨hr.le, le_rfl⟩
      have hq1 : q.1 = 0 := le_antisymm (aM4 (false, true) abZ).1 hqpos.1
      have hq2 : 0 < q.2 := lt_of_le_of_ne hqpos.2 (fun heq => a7I (Prod.ext hq1 heq.symm))
      rcases i with ⟨i, j⟩
      cases i <;> cases j <;> simp_all <;> linarith
  · cases terminal <;> exact hi
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
private theorem iaZ
    (G : RiemannianMetric 2 d6)
    {f g : ℝ → d6} {x : ℝ}
    (hg : G.og g {x}) (heq : f =ᶠ[𝓝 x] g) :
    G.og f {x} := by
  intro t ht
  have ht' : t = x := mem_singleton_iff.mp ht
  subst t
  obtain ⟨p, q, w, hlocal⟩ := hg x (mem_singleton x)
  refine ⟨p, q, w, ?_⟩
  filter_upwards [hlocal, heq] with y hy hey
  exact ⟨hey.trans hy.1, hy.2⟩
theorem oEu
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} {s t : ℝ}
    (ha : Qg ℝ ∞ alpha) (hb : Qg ℝ ∞ beta)
    (hga : G.og alpha (Icc 0 s)) (hgb : G.og beta (Icc 0 t))
    (hs : 0 < s) (ht : 0 < t) (nZ : alpha s = beta t)
    (atY : deriv alpha s = -deriv beta t) :
    ∃ gamma : ℝ → d6,
      (∀ x ≤ s, gamma x = alpha x) ∧
      (∀ x ≥ s, gamma x = beta (s + t - x)) ∧
      Qg ℝ ∞ gamma ∧ G.og gamma (Icc 0 (s + t)) ∧
      gamma 0 = alpha 0 ∧ gamma (s + t) = beta 0 ∧
      gamma '' Icc 0 (s + t) = alpha '' Icc 0 s ∪ beta '' Icc 0 t := by
  classical
  let eta : ℝ → d6 := fun x => beta (s + t - x)
  have he : Qg ℝ ∞ eta := hb.comp (contDiff_const.sub contDiff_id)
  have hes : eta s = beta t := by
    dsimp only [eta]
    congr 1
    ring
  have hd : deriv eta s = -deriv beta t := by
    rw [deriv_comp_const_sub]
    congr 2
    ring
  have bPc : G.og eta (Icc s (s + t)) := by
    have h : G.og (fun x => beta (-1 * x + (s + t))) (Icc s (s + t)) := by
      intro x hx
      apply hgb.bip (-1) (s + t)
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hf : eta = (fun x => beta (-1 * x + (s + t))) := by
      funext x
      dsimp only [eta]
      congr 1
      ring
    rwa [hf]
  have oHA : G.og alpha {s} := by
    intro x hx
    have hx' : x = s := mem_singleton_iff.mp hx
    subst x
    exact hga s ⟨hs.le, le_rfl⟩
  have uNf : G.og eta {s} := by
    intro x hx
    have hx' : x = s := mem_singleton_iff.mp hx
    subst x
    exact bPc s ⟨le_rfl, by linarith⟩
  have jU : deriv (fun x => extChartAt (𝓡 2) (alpha s) (alpha x)) s =
      deriv (fun x => extChartAt (𝓡 2) (alpha s) (eta x)) s := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      using atY.trans hd.symm
  have hagree : alpha =ᶠ[𝓝 s] eta :=
    oHA.dNj uNf (mem_singleton s) (alpha s) (by simp)
      (nZ.trans hes.symm) jU
  let gamma : ℝ → d6 := fun x => if x ≤ s then alpha x else eta x
  have hleft (x : ℝ) (hx : x < s) : gamma =ᶠ[𝓝 x] alpha := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact if_pos hy.le
  have hright (x : ℝ) (hx : s < x) : gamma =ᶠ[𝓝 x] eta := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact if_neg (not_le.mpr hy)
  have hjoin : gamma =ᶠ[𝓝 s] alpha := by
    filter_upwards [hagree] with y hy
    by_cases hys : y ≤ s
    · exact if_pos hys
    · exact (if_neg hys).trans hy.symm
  have hgc : Qg ℝ ∞ gamma := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_trichotomy x s with hx | rfl | hx
    · exact ha.contDiffAt.congr_of_eventuallyEq (hleft x hx)
    · exact ha.contDiffAt.congr_of_eventuallyEq hjoin
    · exact he.contDiffAt.congr_of_eventuallyEq (hright x hx)
  have hgg : G.og gamma (Icc 0 (s + t)) := by
    intro x hx
    rcases lt_trichotomy x s with hxs | rfl | hsx
    · have hgx : G.og alpha {x} := by
        intro y hy
        have hxy : y = x := mem_singleton_iff.mp hy
        subst y
        exact hga x ⟨hx.1, hxs.le⟩
      exact iaZ G hgx (hleft x hxs) x (mem_singleton x)
    · exact iaZ G oHA hjoin x (mem_singleton x)
    · have hgx : G.og eta {x} := by
        intro y hy
        have hxy : y = x := mem_singleton_iff.mp hy
        subst y
        exact bPc x ⟨hsx.le, hx.2⟩
      exact iaZ G hgx (hright x hsx) x (mem_singleton x)
  have hgl (x : ℝ) (hx : x ≤ s) : gamma x = alpha x := if_pos hx
  have hgr (x : ℝ) (hx : s ≤ x) : gamma x = beta (s + t - x) := by
    rcases hx.eq_or_lt with hxs | hxs
    · rw [← hxs, hgl s le_rfl, nZ]
      congr 1
      ring
    · exact if_neg (not_le.mpr hxs)
  refine ⟨gamma, hgl, hgr, hgc, hgg, hgl 0 hs.le, ?_, ?_⟩
  · rw [hgr (s + t) (by linarith), sub_self]
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxs : x ≤ s
      · exact Or.inl ⟨x, ⟨hx.1, hxs⟩, (hgl x hxs).symm⟩
      · exact Or.inr ⟨s + t - x, ⟨by linarith [hx.2], by linarith⟩,
          (hgr x (le_of_not_ge hxs)).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, ⟨hx.1, by linarith [hx.2]⟩, hgl x hx.2⟩
      · refine ⟨s + t - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
        rw [hgr (s + t - x) (by linarith [hx.2])]
        congr 1
        ring
theorem uNg
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} {s t : ℝ}
    (ha : Qg ℝ ∞ alpha) (hb : Qg ℝ ∞ beta)
    (hga : G.og alpha (Icc 0 s)) (hgb : G.og beta (Icc 0 t))
    (hs : 0 < s) (ht : 0 < t) (nZ : alpha s = beta t)
    (atY : deriv alpha s = -deriv beta t)
    (hai : InjOn alpha (Icc 0 s)) (hbi : InjOn beta (Icc 0 t))
    (kS : ∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 t,
      alpha x = beta y → x = s ∧ y = t) :
    ∃ gamma : ℝ → d6,
      (∀ x ≤ s, gamma x = alpha x) ∧
      (∀ x ≥ s, gamma x = beta (s + t - x)) ∧
      Qg ℝ ∞ gamma ∧ G.og gamma (Icc 0 (s + t)) ∧
      InjOn gamma (Icc 0 (s + t)) ∧
      gamma 0 = alpha 0 ∧ gamma (s + t) = beta 0 ∧
      gamma '' Icc 0 (s + t) = alpha '' Icc 0 s ∪ beta '' Icc 0 t := by
  obtain ⟨gamma, hleft, hright, hgc, hgg, hg0, erp, hgi⟩ :=
    oEu G ha hb hga hgb hs ht nZ atY
  refine ⟨gamma, hleft, hright, hgc, hgg, ?_, hg0, erp, hgi⟩
  intro x hx y hy heq
  by_cases hxs : x ≤ s
  · by_cases hys : y ≤ s
    · rw [hleft x hxs, hleft y hys] at heq
      exact hai ⟨hx.1, hxs⟩ ⟨hy.1, hys⟩ heq
    · rw [hleft x hxs, hright y (le_of_not_ge hys)] at heq
      obtain ⟨hxeq, a0u⟩ := kS x ⟨hx.1, hxs⟩ (s + t - y)
        ⟨by linarith [hy.2], by linarith⟩ heq
      linarith
  · by_cases hys : y ≤ s
    · rw [hright x (le_of_not_ge hxs), hleft y hys] at heq
      obtain ⟨a0u, hxeq⟩ := kS y ⟨hy.1, hys⟩ (s + t - x)
        ⟨by linarith [hx.2], by linarith⟩ heq.symm
      linarith
    · rw [hright x (le_of_not_ge hxs), hright y (le_of_not_ge hys)] at heq
      have h := hbi ⟨by linarith [hx.2], by linarith⟩
        ⟨by linarith [hy.2], by linarith⟩ heq
      linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uFZ
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {T r : ℝ}
    (hr : 0 < r) (hrT : r < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (F : Qo (ℝ × ℝ) d6)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source)
    (hF : Qi ℝ ∞ F F.source) (hFi : Qi ℝ ∞ F.symm F.target)
    (hsub : F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ closure U)
    (terminal : Bool)
    (mJ : ∀ s ∈ Icc (0 : ℝ) r,
      F (if terminal then (0, s) else (s, 0)) = gamma (if terminal then T - s else s)) :
    ∀ s ∈ Ioo (0 : ℝ) r, ∃ W : Set d6,
      IsOpen W ∧ gamma (if terminal then T - s else s) ∈ W ∧
      W ∩ closure U ⊆ F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} := by
  obtain ⟨face, hc, _, hone, htwo, C, basis, _, _, hs, o7, fq⟩ :=
    d61 F hr hsource hF hFi
  let k : Fin 3 := if terminal then 1 else 2
  have u6 (t : ℝ) : (face.boundary k).map t =
      F (if terminal then (0, t * r) else (t * r, 0)) := by
    cases terminal
    · exact htwo t
    · exact hone t
  have uMG : (face.boundary k).map '' Icc (0 : ℝ) 1 ⊆ gamma '' Icc 0 T := by
    rintro z ⟨t, ht, rfl⟩
    have htr : t * r ∈ Icc (0 : ℝ) r :=
      ⟨mul_nonneg ht.1 hr.le, by nlinarith [ht.2]⟩
    rw [u6, mJ _ htr]
    refine ⟨if terminal then T - t * r else t * r, ?_, rfl⟩
    cases terminal
    · exact ⟨htr.1, htr.2.trans hrT.le⟩
    · change T - t * r ∈ Icc (0 : ℝ) T
      exact ⟨by linarith [htr.2], by linarith [htr.1]⟩
  intro s hsr
  have hp : (if terminal then T - s else s) ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨hsr.1, hsr.2.trans hrT⟩
    · change T - s ∈ Ioo (0 : ℝ) T
      exact ⟨by linarith [hsr.2], by linarith [hsr.1]⟩
  have u7 : s / r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hsr.1 hr, (div_lt_one hr).mpr hsr.2⟩
  have hpoint : (face.boundary k).map (s / r) = gamma (if terminal then T - s else s) := by
    rw [u6, div_mul_cancel₀ _ hr.ne', mJ s (Ioo_subset_Icc_self hsr)]
  obtain ⟨W, hW, hpW, hcover⟩ := uMH
    hg j6 hinj l7 hp hU hV hdisj hfU hfV face C basis hs o7 fq
      (hc ▸ hsub) k uMG u7 hpoint
  exact ⟨W, hW, hpW, hc ▸ hcover⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem uDZ
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hind : LinearIndependent ℝ
      (![deriv gamma 0, -deriv gamma T] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) :
    ∃ (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (r : ℝ)
      (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (W : Set d6) (positive : Bool),
      let C (i : Bool × Bool) :=
        F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
      let A := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)), C i
      0 < r ∧ r ≤ T / 3 ∧ (0 : ℝ × ℝ) ∈ H.source ∧ H 0 = gamma 0 ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      (∀ s : ℝ, H (s, 0) = gamma s) ∧
      (∀ s : ℝ, H (0, s) = gamma (T - s)) ∧
      (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) r,
        aey 0 i (s, 0) ∈ H.source ∧
        aey 0 i (0, s) ∈ H.source) ∧
      (∀ q ∈ H.source, H q ∈ gamma '' Icc 0 T ↔
        (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
      (∀ q ∈ H.source, H q ∈ closure U ↔
        if positive then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0) ∧
      (∀ i,
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source ∧
        (F i).target ⊆ H.target ∧
        ContDiffOn ℝ ∞ (F i) (F i).source ∧
        ContDiffOn ℝ ∞ (F i).symm (F i).target ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (s, 0) = H (aey 0 i (s, 0))) ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (0, s) = H (aey 0 i (0, s))) ∧
        (∀ t : ℝ, F i ((1 - t) * r, t * r) =
          (1 - t) • F i (r, 0) + t • F i (0, r)) ∧
        C i ⊆ H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
        C i ∩ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
          H '' ((aey 0 i) ''
            ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)))) ∧
      IsOpen W ∧ gamma 0 ∈ W ∧ A ⊆ closure U ∧ W ∩ closure U ⊆ A ∧
      A ∩ gamma '' Icc 0 T = gamma '' Icc 0 r ∪ gamma '' Icc (T - r) T := by
  classical
  obtain ⟨H, h0, hbase, hH, hHi, mJ, aEv, aM0, kH⟩ :=
    uMJ hg hT j6 hinj hind hU hV hdisj hfU hfV
  obtain ⟨eta, jh, hball⟩ := Metric.mem_nhds_iff.mp (H.open_source.mem_nhds h0)
  obtain ⟨r, F, W, hr, aSD, hW, hpW, hWt, hF⟩ :=
    oFZ H h0 hH hHi
      (lt_min (show (0 : ℝ) < T / 3 by positivity) (half_pos jh))
  have hrT : r ≤ T / 3 := aSD.trans (min_le_left _ _)
  have hre : r < eta := (aSD.trans (min_le_right _ _)).trans_lt (half_lt_self jh)
  have cQ (i : Bool × Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r) (vertical : Bool) :
      aey 0 i (if vertical then (0, s) else (s, 0)) ∈ H.source := by
    apply hball
    rcases i with ⟨i, j⟩
    cases i <;> cases j <;> cases vertical <;>
      simp [awP, Metric.mem_ball,
        abs_of_nonneg hs.1, hs.2.trans_lt hre, jh]
  obtain ⟨positive, bCC⟩ : ∃ positive : Bool, ∀ q ∈ H.source,
      H q ∈ closure U ↔ if positive then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0 := by
    rcases kH with hpos | hneg
    · exact ⟨true, hpos⟩
    · exact ⟨false, hneg⟩
  let C (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let A := ⋃ i, ⋃ (_ : occupied i), C i
  have hcap (i : Bool × Bool) := (hF i).2.2.2.2.2.2.2.1
  have axW (i : Bool × Bool) := (hF i).2.2.2.2.2.2.2.2.1
  have hcover (i : Bool × Bool) := (hF i).2.2.2.2.2.2.2.2.2
  have kS (i : Bool × Bool) : C i ∩ gamma '' Icc 0 T ⊆
      gamma '' Icc 0 r ∪ gamma '' Icc (T - r) T := by
    intro z hz
    have hzt : z ∈ H.target := by
      obtain ⟨q, hq, rfl⟩ := hz.1
      exact (hF i).2.1 ((F i).map_source ((hF i).1 hq))
    have hq := H.map_target hzt
    have uMK := (aM0 (H.symm z) hq).mp (by simpa only [H.right_inv hzt] using hz.2)
    have gv6 : z ∈ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) := by
      refine ⟨H.symm z, ⟨hq, ?_⟩, H.right_inv hzt⟩
      exact uMK.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have cy5 := (axW i).subset ⟨hz.1, gv6⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hpz⟩ := cy5
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have hp : p = (p.1, 0) := Prod.ext rfl hp2
      rw [hp] at hpz
      have iaT := (aM0 _ (cQ i hp1 false)).mp (hpz.symm ▸ hz.2)
      rcases i with ⟨i, j⟩
      cases i
      · have hs0 : p.1 = 0 := by
          simp only [awP] at iaT
          rcases iaT with hs | hs <;> dsimp at hs <;> linarith [hp1.1]
        apply Or.inl
        refine ⟨0, ⟨le_rfl, hr.le⟩, ?_⟩
        simpa [awP, hs0, mJ] using hpz
      · apply Or.inl
        exact ⟨p.1, hp1, by simpa [awP, mJ] using hpz⟩
    · have hp : p = (0, p.2) := Prod.ext hp1 rfl
      rw [hp] at hpz
      have iaT := (aM0 _ (cQ i hp2 true)).mp (hpz.symm ▸ hz.2)
      rcases i with ⟨i, j⟩
      cases j
      · have hs0 : p.2 = 0 := by
          simp only [awP] at iaT
          rcases iaT with hs | hs <;> dsimp at hs <;> linarith [hp2.1]
        apply Or.inl
        refine ⟨0, ⟨le_rfl, hr.le⟩, ?_⟩
        simpa [awP, hs0, mJ] using hpz
      · apply Or.inr
        exact ⟨T - p.2, ⟨by linarith [hp2.2], by linarith [hp2.1]⟩,
          by simpa [awP, aEv] using hpz⟩
  have hsub : A ⊆ closure U := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨fL6, hz⟩ := mem_iUnion.mp hi
    obtain ⟨_, ⟨hq, p, hp, rfl⟩, rfl⟩ := hcap i hz
    apply (bCC _ hq).mpr
    cases positive
    · rcases i with ⟨i, j⟩
      cases i <;> cases j <;> simp_all [occupied, awP]
    · have hi' : i = (true, true) := fL6
      simp [hi', awP, hp.1, hp.2]
  have cf0 : W ∩ closure U ⊆ A := by
    intro z hz
    have hzt := hWt hz.1
    let q := H.symm z
    have hq : q ∈ H.source := H.map_target hzt
    have hqz : H q = z := H.right_inv hzt
    have cHJ := (bCC q hq).mp (hqz.symm ▸ hz.2)
    have bb2 (i : Bool × Bool) (hi : occupied i) (p : ℝ × ℝ)
        (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (heq : aey 0 i p = q) : z ∈ A :=
      mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi,
        hcover i ⟨hz.1, q, ⟨hq, p, hp, heq⟩, hqz⟩⟩⟩
    cases positive
    · by_cases hq1 : q.1 ≤ 0
      · by_cases hq2 : q.2 ≤ 0
        · exact bb2 (false, false) (by simp [occupied]) (-q.1, -q.2)
            ⟨neg_nonneg.mpr hq1, neg_nonneg.mpr hq2⟩ (by simp [awP])
        · exact bb2 (false, true) (by simp [occupied]) (-q.1, q.2)
            ⟨neg_nonneg.mpr hq1, (lt_of_not_ge hq2).le⟩ (by simp [awP])
      · have hq2 : q.2 ≤ 0 := cHJ.resolve_left hq1
        exact bb2 (true, false) (by simp [occupied]) (q.1, -q.2)
          ⟨(lt_of_not_ge hq1).le, neg_nonneg.mpr hq2⟩ (by simp [awP])
    · exact bb2 (true, true) (by simp [occupied]) q cHJ
        (by simp [awP])
  refine ⟨H, r, F, W, positive, hr, hrT, h0, hbase, hH, hHi, mJ, aEv,
    fun i s hs => ⟨cQ i hs false, cQ i hs true⟩, aM0, bCC, ?_, hW,
    hbase ▸ hpW, hsub, cf0, ?_⟩
  · intro i
    exact ⟨(hF i).1, (hF i).2.1, (hF i).2.2.1, (hF i).2.2.2.1,
      (hF i).2.2.2.2.1, (hF i).2.2.2.2.2.1, (hF i).2.2.2.2.2.2.1,
      hcap i, axW i⟩
  · ext z
    constructor
    · rintro ⟨hz, uML⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨_, hz⟩ := mem_iUnion.mp hi
      exact kS i ⟨hz, uML⟩
    · intro hz
      constructor
      · rcases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · apply mem_iUnion.mpr
          refine ⟨(true, positive), mem_iUnion.mpr ⟨?_, ?_⟩⟩
          · cases positive <;> simp
          · refine ⟨(s, 0), ⟨hs.1, le_rfl, by simpa using hs.2⟩, ?_⟩
            simpa [awP, mJ] using (hF (true, positive)).2.2.2.2.1 s hs
        · have hs' : T - s ∈ Icc (0 : ℝ) r := ⟨by linarith [hs.2], by linarith [hs.1]⟩
          apply mem_iUnion.mpr
          refine ⟨(positive, true), mem_iUnion.mpr ⟨?_, ?_⟩⟩
          · cases positive <;> simp
          · refine ⟨(0, T - s), ⟨le_rfl, hs'.1, by simpa using hs'.2⟩, ?_⟩
            simpa [awP, aEv] using
              (hF (positive, true)).2.2.2.2.2.1 (T - s) hs'
      · rcases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
        · exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem oG3
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0)
    (hind : LinearIndependent ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    {K U V O : Set d6} (hK : IsCompact K) (hpK : alpha 0 ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ K)
    (hfV : frontier V = frontier U) (hO : IsOpen O) (hpO : alpha 0 ∈ O) :
    ∃ (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (r : ℝ)
      (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (W : Set d6) (positive : Bool),
      let C (i : Bool × Bool) :=
        F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
      let D := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)), C i
      0 < r ∧ r ≤ min A B / 3 ∧ (0 : ℝ × ℝ) ∈ H.source ∧ H 0 = alpha 0 ∧
      H.target ⊆ O ∧ ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      (∀ s : ℝ, H (s, 0) = alpha s) ∧ (∀ s : ℝ, H (0, s) = beta s) ∧
      (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) r,
        aey 0 i (s, 0) ∈ H.source ∧
        aey 0 i (0, s) ∈ H.source) ∧
      (∀ q ∈ H.source, H q ∈ frontier U ↔
        (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
      (∀ q ∈ H.source, H q ∈ closure U ↔
        if positive then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0) ∧
      (∀ i,
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source ∧
        (F i).target ⊆ H.target ∧
        ContDiffOn ℝ ∞ (F i) (F i).source ∧
        ContDiffOn ℝ ∞ (F i).symm (F i).target ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (s, 0) = H (aey 0 i (s, 0))) ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (0, s) = H (aey 0 i (0, s))) ∧
        (∀ t : ℝ, F i ((1 - t) * r, t * r) =
          (1 - t) • F i (r, 0) + t • F i (0, r)) ∧
        C i ⊆ H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
        C i ∩ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
          H '' ((aey 0 i) ''
            ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)))) ∧
      IsOpen W ∧ alpha 0 ∈ W ∧ D ⊆ O ∧ D ⊆ closure U ∧ W ∩ closure U ⊆ D ∧
      D ∩ frontier U = alpha '' Icc 0 r ∪ beta '' Icc 0 r := by
  classical
  obtain ⟨H, h0, hpoint, htarget, hH, hHi, mJ, aEv, cW, kH⟩ :=
    oDx ha hb hA hB hai hbi hbase hind
      hK hpK hU hV hdisj hfU hfV hO hpO
  obtain ⟨eta, jh, hball⟩ := Metric.mem_nhds_iff.mp (H.open_source.mem_nhds h0)
  have hmin : 0 < min A B / 3 := div_pos (lt_min hA hB) (by norm_num)
  obtain ⟨r, F, W, hr, aSD, hW, hpW, hWt, hF⟩ :=
    oFZ H h0 hH hHi (lt_min hmin (half_pos jh))
  have uL8 : r ≤ min A B / 3 := aSD.trans (min_le_left _ _)
  have hrA : r ≤ A := by have h := min_le_left A B; linarith
  have hrB : r ≤ B := by have h := min_le_right A B; linarith
  have hre : r < eta := (aSD.trans (min_le_right _ _)).trans_lt (half_lt_self jh)
  have cQ (i : Bool × Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r) (vertical : Bool) :
      aey 0 i (if vertical then (0, s) else (s, 0)) ∈ H.source := by
    apply hball
    rcases i with ⟨i, j⟩
    cases i <;> cases j <;> cases vertical <;>
      simp [awP, Metric.mem_ball,
        abs_of_nonneg hs.1, hs.2.trans_lt hre, jh]
  obtain ⟨positive, bCC⟩ : ∃ positive : Bool, ∀ q ∈ H.source,
      H q ∈ closure U ↔ if positive then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0 := by
    rcases kH with hpos | hneg
    · exact ⟨true, hpos⟩
    · exact ⟨false, hneg⟩
  let C (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let D := ⋃ i, ⋃ (_ : occupied i), C i
  have hcap (i : Bool × Bool) := (hF i).2.2.2.2.2.2.2.1
  have axW (i : Bool × Bool) := (hF i).2.2.2.2.2.2.2.2.1
  have hcover (i : Bool × Bool) := (hF i).2.2.2.2.2.2.2.2.2
  have kS (i : Bool × Bool) : C i ∩ frontier U ⊆
      alpha '' Icc 0 r ∪ beta '' Icc 0 r := by
    intro z hz
    have hzt : z ∈ H.target := by
      obtain ⟨q, hq, rfl⟩ := hz.1
      exact (hF i).2.1 ((F i).map_source ((hF i).1 hq))
    have hq := H.map_target hzt
    have aCe := (cW (H.symm z) hq).mp (by simpa only [H.right_inv hzt] using hz.2)
    have gv6 : z ∈ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) := by
      refine ⟨H.symm z, ⟨hq, ?_⟩, H.right_inv hzt⟩
      exact aCe.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    obtain ⟨_, ⟨p, hp, rfl⟩, hpz⟩ := (axW i).subset ⟨hz.1, gv6⟩
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have hp : p = (p.1, 0) := Prod.ext rfl hp2
      rw [hp] at hpz
      have cQN := (cW _ (cQ i hp1 false)).mp (hpz.symm ▸ hz.2)
      rcases i with ⟨i, j⟩
      cases i
      · have hs0 : p.1 = 0 := by
          simp only [awP] at cQN
          rcases cQN with hs | hs <;> dsimp at hs <;> linarith [hp1.1]
        exact Or.inl ⟨0, ⟨le_rfl, hr.le⟩,
          by simpa [awP, hs0, mJ] using hpz⟩
      · exact Or.inl ⟨p.1, hp1, by simpa [awP, mJ] using hpz⟩
    · have hp : p = (0, p.2) := Prod.ext hp1 rfl
      rw [hp] at hpz
      have cQN := (cW _ (cQ i hp2 true)).mp (hpz.symm ▸ hz.2)
      rcases i with ⟨i, j⟩
      cases j
      · have hs0 : p.2 = 0 := by
          simp only [awP] at cQN
          rcases cQN with hs | hs <;> dsimp at hs <;> linarith [hp2.1]
        exact Or.inr ⟨0, ⟨le_rfl, hr.le⟩,
          by simpa [awP, hs0, aEv] using hpz⟩
      · exact Or.inr ⟨p.2, hp2, by simpa [awP, aEv] using hpz⟩
  have hsub : D ⊆ closure U := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨fL6, hz⟩ := mem_iUnion.mp hi
    obtain ⟨_, ⟨hq, p, hp, rfl⟩, rfl⟩ := hcap i hz
    apply (bCC _ hq).mpr
    cases positive
    · rcases i with ⟨i, j⟩
      cases i <;> cases j <;> simp_all [occupied, awP]
    · have hi' : i = (true, true) := fL6
      simp [hi', awP, hp.1, hp.2]
  have cf0 : W ∩ closure U ⊆ D := by
    intro z hz
    have hzt := hWt hz.1
    let q := H.symm z
    have hq : q ∈ H.source := H.map_target hzt
    have hqz : H q = z := H.right_inv hzt
    have cHJ := (bCC q hq).mp (hqz.symm ▸ hz.2)
    have bb2 (i : Bool × Bool) (hi : occupied i) (p : ℝ × ℝ)
        (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (heq : aey 0 i p = q) : z ∈ D :=
      mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi,
        hcover i ⟨hz.1, q, ⟨hq, p, hp, heq⟩, hqz⟩⟩⟩
    cases positive
    · by_cases hq1 : q.1 ≤ 0
      · by_cases hq2 : q.2 ≤ 0
        · exact bb2 (false, false) (by simp [occupied]) (-q.1, -q.2)
            ⟨neg_nonneg.mpr hq1, neg_nonneg.mpr hq2⟩ (by simp [awP])
        · exact bb2 (false, true) (by simp [occupied]) (-q.1, q.2)
            ⟨neg_nonneg.mpr hq1, (lt_of_not_ge hq2).le⟩ (by simp [awP])
      · have hq2 : q.2 ≤ 0 := cHJ.resolve_left hq1
        exact bb2 (true, false) (by simp [occupied]) (q.1, -q.2)
          ⟨(lt_of_not_ge hq1).le, neg_nonneg.mpr hq2⟩ (by simp [awP])
    · exact bb2 (true, true) (by simp [occupied]) q cHJ
        (by simp [awP])
  refine ⟨H, r, F, W, positive, hr, uL8, h0, hpoint, htarget, hH, hHi, mJ, aEv,
    fun i s hs => ⟨cQ i hs false, cQ i hs true⟩, cW, bCC, ?_, hW,
    hpoint ▸ hpW, ?_, hsub, cf0, ?_⟩
  · intro i
    exact ⟨(hF i).1, (hF i).2.1, (hF i).2.2.1, (hF i).2.2.2.1,
      (hF i).2.2.2.2.1, (hF i).2.2.2.2.2.1, (hF i).2.2.2.2.2.2.1,
      hcap i, axW i⟩
  · rintro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨_, q, hq, rfl⟩ := mem_iUnion.mp hi
    exact htarget ((hF i).2.1 ((F i).map_source ((hF i).1 hq)))
  · ext z
    constructor
    · rintro ⟨hz, hzf⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨_, hz⟩ := mem_iUnion.mp hi
      exact kS i ⟨hz, hzf⟩
    · intro hz
      constructor
      · rcases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · apply mem_iUnion.mpr
          refine ⟨(true, positive), mem_iUnion.mpr ⟨?_, ?_⟩⟩
          · cases positive <;> simp
          · refine ⟨(s, 0), ⟨hs.1, le_rfl, by simpa using hs.2⟩, ?_⟩
            simpa [awP, mJ] using (hF (true, positive)).2.2.2.2.1 s hs
        · apply mem_iUnion.mpr
          refine ⟨(positive, true), mem_iUnion.mpr ⟨?_, ?_⟩⟩
          · cases positive <;> simp
          · refine ⟨(0, s), ⟨le_rfl, hs.1, by simpa using hs.2⟩, ?_⟩
            simpa [awP, aEv] using (hF (positive, true)).2.2.2.2.2.1 s hs
      · rw [hfU]
        rcases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · exact Or.inl (Or.inl ⟨s, ⟨hs.1, hs.2.trans hrA⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨s, ⟨hs.1, hs.2.trans hrB⟩, rfl⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open scoped Manifold Matrix
namespace PoincareMT
theorem oDH
    (G : RiemannianMetric 2 d6) (p v w : d6)
    (hv : G.inner p v v = 1) (hw : G.inner p w w = 1)
    (hne : v ≠ w) (a7r : v ≠ -w) :
    Qu ℝ (![v, w] : Fin 2 → d6) := by
  have hwn : w ≠ 0 := by
    intro hz
    simp only [hz, map_zero] at hw
    exact zero_ne_one hw
  rw [linearIndependent_fin2]
  refine ⟨hwn, ?_⟩
  intro c hc
  change c • w = v at hc
  have hsq : c ^ 2 = 1 := by
    rw [← hc] at hv
    simp only [map_smul, smul_apply, smul_eq_mul, hw] at hv
    nlinarith only [hv]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show c ^ 2 = (1 : ℝ) ^ 2 by simpa only [one_pow] using hsq) with rfl | rfl
  · exact hne (by simpa only [one_smul] using hc.symm)
  · exact a7r (by simpa only [neg_one_smul] using hc.symm)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
universe u
namespace PoincareMT.avb
open aqW
theorem oqw {M : Type u} {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} {γ : q9 → M} :
    ∃ R : ℝ, 0 < R ∧ ∀ (F : awE e γ) {p : ℂ}, ‖p‖ = 1 →
      let S := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
      MemLp (fun z => e (F.value (aoX p z))) 2 (volume.restrict S) ∧
        ∀ i, MemLp (aW7 F p i) 2 (volume.restrict S) := by
  obtain ⟨R, hR, apj⟩ := fJG
  refine ⟨R, hR, ?_⟩
  intro F p hp
  obtain ⟨_hleft, _hcap, _hreg, C, hC, hdom⟩ := apj p hp
  let S := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  let P := aoX p
  have hS : IsCompact S := (isCompact_closedBall (0 : aW) R).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hP := bWn p
  have hpull {v : aW → EuclideanSpace ℝ (Fin N)}
      (hv : MemLp v 2 (volume.restrict n7)) :
      MemLp (fun z => v (P z)) 2 (volume.restrict S) :=
    (hv.of_measure_le_smul hC hdom).comp_of_map hP.continuous.measurable.aemeasurable
  refine ⟨hpull ((Lp.memLp F.bAb).ae_eq F.czJ), ?_⟩
  intro i
  let a (k : Fin 2) (z : aW) :=
    (fderiv ℝ P z (EuclideanSpace.basisFun (Fin 2) ℝ i)) k
  have ha (k : Fin 2) : Continuous (a k) :=
    (EuclideanSpace.proj k).continuous.comp
      ((hP.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hterm (k : Fin 2) : MemLp (fun z => a k z • F.derivative k (P z))
      2 (volume.restrict S) := by
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (ha k).continuousOn
    have hd := hpull (Lp.memLp (F.derivative k))
    apply hd.of_le_mul (c := B) ((ha k).aestronglyMeasurable.smul hd.1)
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    change ‖a k z • F.derivative k (P z)‖ ≤ B * ‖F.derivative k (P z)‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _)
  have hsum := (hterm 0).add (hterm 1)
  convert hsum using 1
  funext z
  ext j
  simp only [aW7, Fin.sum_univ_two, Pi.add_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, a, P]
theorem t4U {M : Type u} {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ R : ℝ, 0 < R ∧
      let S := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
      MemLp (fun z => e (F.value (aoX p z))) 2 (volume.restrict S) ∧
        ∀ i, MemLp (aW7 F p i) 2 (volume.restrict S) := by
  obtain ⟨R, hR, h⟩ := oqw (e := e) (γ := γ)
  exact ⟨R, hR, h F hp⟩
theorem k4T {M : Type u} [Qb M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qa ℝ (Fin N)}
    (he : Qt (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ q, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e q))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    {γ : q9 → M} (F : awE e γ) {p : ℂ} (hp : ‖p‖ = 1)
    {S : Set aW} (hS : Qf S)
    (hleft : ∀ z ∈ S, bfr p (aoX p z) = z)
    (hcap : aoX p '' S ⊆ n7) :
    (∫ z in S, axJ g e
      (fun z => F.value (aoX p z)) (aW7 F p) z) ≤
        F.energy g := by
  let P := aoX p
  let E := axJ g e F.value (fun i z => F.derivative i z)
  have hP := bWn p
  have bOZ : InjOn P S := fun x hx y hy hxy => by
    have h := congrArg (bfr p) hxy
    change bfr p (aoX p x) =
      bfr p (aoX p y) at h
    rwa [hleft x hx, hleft y hy] at h
  have apo : (∫ z in S, axJ g e
      (fun z => F.value (aoX p z)) (aW7 F p) z) =
      ∫ z in P '' S, E z := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet
      (fun z _ => (hP.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) bOZ]
    apply setIntegral_congr_fun hS.measurableSet
    intro z _
    dsimp only
    rw [oqr g F hp, h5V hp,
      abs_of_nonneg (sq_nonneg _)]
    rfl
  rw [apo]
  exact setIntegral_mono_set (F.boa g he hinj hemb compact)
    (ae_of_all _ fun z => fdO g e F.value
      (fun i z => F.derivative i z) z) (ae_of_all _ fun _ hz => hcap hz)
theorem t4V {f : aW → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1})) :
    Qs
      (fun s => ∫ z in closedBall (0 : aW) s ∩ {z | 0 ≤ z 1}, f z) 0 R ∧
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R),
      IntegrableOn (fun θ => f (r • Proofs.lT.lO θ)) (Icc (0 : ℝ) Real.pi) ∧
      HasDerivAt
        (fun s => ∫ z in closedBall (0 : aW) s ∩ {z | 0 ≤ z 1}, f z)
        (r * ∫ θ in Icc (0 : ℝ) Real.pi, f (r • Proofs.lT.lO θ)) r := by
  classical
  let H : Set aW := {z | 0 ≤ z 1}
  let g := H.indicator f
  have hH : Qp H :=
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hg : IntegrableOn g (closedBall (0 : aW) R) := by
    rw [IntegrableOn, integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH,
      inter_comm]
    exact hf
  have heq : (fun s => ∫ z in closedBall (0 : aW) s, g z) =
      fun s => ∫ z in closedBall (0 : aW) s ∩ H, f z := by
    funext s
    dsimp only [g]
    rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
  obtain ⟨hac, hrad⟩ := ook hR hg
  rw [heq] at hac hrad
  refine ⟨hac, ?_⟩
  filter_upwards [hrad, ae_restrict_mem measurableSet_Ioo] with r hr hrR
  have aA8 (θ : ℝ) : ad2 0 (r, θ) = r • Proofs.lT.lO θ := by
    simp only [ad2, zero_add]
  have hmem (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      r • Proofs.lT.lO θ ∈ H ↔ 0 ≤ θ := by
    change 0 ≤ (r • Proofs.lT.lO θ) 1 ↔ 0 ≤ θ
    simp only [PiLp.smul_apply, smul_eq_mul, Proofs.lT.lO,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_nonneg_iff_of_pos_left hrR.1]
    constructor
    · intro hs
      by_contra hn
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (lt_of_not_ge hn) hθ.1).not_ge hs
    · intro hs
      exact Real.sin_nonneg_of_nonneg_of_le_pi hs hθ.2.le
  have hgi : IntegrableOn (fun θ => f (r • Proofs.lT.lO θ))
      (Ioo (0 : ℝ) Real.pi) := by
    apply (hr.1.mono_set (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)).congr_fun
      _ measurableSet_Ioo
    intro θ hθ
    dsimp only
    rw [aA8]
    exact indicator_of_mem ((hmem θ ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩).mpr hθ.1.le) f
  have hμ : volume.restrict (Ioo (0 : ℝ) Real.pi) =
      volume.restrict (Icc (0 : ℝ) Real.pi) := Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hint : (∫ θ in Ioo (-Real.pi) Real.pi, g (ad2 0 (r, θ))) =
      ∫ θ in Icc (0 : ℝ) Real.pi, f (r • Proofs.lT.lO θ) := by
    calc
      _ = ∫ θ in Ioo (-Real.pi) Real.pi,
          (Ici (0 : ℝ)).indicator (fun θ => f (r • Proofs.lT.lO θ)) θ := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro θ hθ
        dsimp only
        rw [aA8]
        by_cases h : 0 ≤ θ
        · dsimp only [g]
          rw [indicator_of_mem ((hmem θ hθ).mpr h), indicator_of_mem (show θ ∈ Ici 0 from h)]
        · dsimp only [g]
          rw [indicator_of_notMem (mt (hmem θ hθ).mp h),
            indicator_of_notMem (show θ ∉ Ici 0 from h)]
      _ = ∫ θ in Ico (0 : ℝ) Real.pi, f (r • Proofs.lT.lO θ) := by
        have hs : Ici (0 : ℝ) ∩ Ioo (-Real.pi) Real.pi = Ico (0 : ℝ) Real.pi := by
          ext θ
          simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
          constructor
          · exact fun h => ⟨h.1, h.2.2⟩
          · exact fun h => ⟨h.1, by linarith [Real.pi_pos], h.2⟩
        rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hs]
      _ = _ := setIntegral_congr_set Ico_ae_eq_Icc
  rw [hint] at hr
  exact ⟨by simpa only [IntegrableOn, hμ] using hgi, hr.2⟩
theorem t31 {M : Type u} [TopologicalSpace M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ q, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e q))
    (hemb : Topology.IsEmbedding e) (compact : IsCompact (univ : Set M))
    {γ : q9 → M} (hγ : Continuous γ)
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (l7 : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0)
    (F : awE e γ) (hmin : F.cQj g) {p0 : ℂ} (hp0 : ‖p0‖ = 1) :
    ∃ R K η : ℝ, 0 < R ∧ 1 ≤ K ∧ 0 < η ∧
      ∀ {p : ℂ}, ‖p‖ = 1 → dist p p0 < η →
      let en := axJ g e
        (fun z => F.value (aoX p z)) (aW7 F p)
      let E := fun s => ∫ z in closedBall (0 : aW) s ∩ {z | 0 ≤ z 1}, en z
      IntegrableOn en (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}) ∧
        AbsolutelyContinuousOnInterval E 0 R ∧
        ∀ ε : ℝ, 0 < ε → ε < R → ∀ᵐ r ∂volume.restrict (Ioo ε R),
          E r ≤ K * r * deriv E r := by
  obtain ⟨R0, δ, A, η, hR0, hδ, hA, hη, mK⟩ :=
    t3x g he hinj hemb compact hγ hsmooth l7
      F hmin hp0
  obtain ⟨R1, hR1, hLp⟩ := oqw (e := e) (γ := γ)
  have hclosed : IsClosed (range e) := by
    simpa only [image_univ] using (compact.image he.continuous).isClosed
  obtain ⟨R2, hR2, t4W⟩ := oqx he.continuous hγ hclosed
  obtain ⟨R3, hR3, apj⟩ := fJG
  let R := min R0 (min R1 (min R2 R3))
  have hR : 0 < R := lt_min hR0 (lt_min hR1 (lt_min hR2 hR3))
  have cHt : R ≤ R0 := min_le_left _ _
  have fJH : R ≤ R1 := (min_le_right _ _).trans (min_le_left _ _)
  have t4X : R ≤ R2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have t4Y : R ≤ R3 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hE0 : 0 ≤ F.energy g := integral_nonneg fun z =>
    fdO g e F.value (fun i z => F.derivative i z) z
  obtain ⟨c, C, hc, _hC, hb⟩ := eqk g e he hinj compact
  let a := 2 * A / c
  let b := 2 * Real.pi * F.energy g / (c * δ ^ 2)
  let K := 1 + a + b
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  have haK : a ≤ K := by dsimp only [K]; linarith
  have hbK : b ≤ K := by dsimp only [K]; linarith
  refine ⟨R, K, η, hR, hK, hη, ?_⟩
  intro p hp iJ
  dsimp only
  obtain ⟨hvalue, aaL⟩ := hLp F hp
  have k5h := t4W F hp
  have acM := mK hp iJ
  obtain ⟨hleft, hcap, _hinv, _C, _hC', _hmap⟩ := apj p hp
  let S (s : ℝ) := closedBall (0 : aW) s ∩ {z | 0 ≤ z 1}
  have hSS {r s : ℝ} (hrs : r ≤ s) : S r ⊆ S s :=
    inter_subset_inter_left _ (closedBall_subset_closedBall hrs)
  let P := aoX p
  let D := aW7 F p
  let en := axJ g e (fun z => F.value (P z)) D
  let E (s : ℝ) := ∫ z in S s, en z
  have hFi := hvalue.mono_measure (Measure.restrict_mono (hSS fJH) le_rfl)
  have hDi (i : Fin 2) := (aaL i).mono_measure (Measure.restrict_mono (hSS fJH) le_rfl)
  have hei : IntegrableOn en (S R) :=
    gs1 g e he hinj hemb compact hFi.1 hDi
  have hen (z : aW) : 0 ≤ en z :=
    fdO g e (fun z => F.value (P z)) D z
  obtain ⟨hac, hrad⟩ := t4V hR hei
  refine ⟨hei, hac, ?_⟩
  intro ε hε _hεR
  have d4O := ae_restrict_of_ae_restrict_of_subset
    (show Ioo ε R ⊆ Icc ε R2 from fun _ h => ⟨h.1.le, h.2.le.trans t4X⟩)
    (k5h ε hε)
  have bLB := ae_restrict_of_ae_restrict_of_subset
    (show Ioo ε R ⊆ Ioo (0 : ℝ) R from fun _ h => ⟨hε.trans h.1, h.2⟩) hrad
  filter_upwards [d4O, bLB, ae_restrict_mem measurableSet_Ioo]
    with r d4O bLB hrange
  have hr : 0 < r := hε.trans hrange.1
  obtain ⟨hW, V, hVC, _hVAE, htarget, hV0, hVπ, hinc, alh⟩ := d4O
  obtain ⟨js0, hderiv⟩ := bLB
  let W (θ : ℝ) := (-r * Real.sin θ) • D 0 (r • Proofs.lT.lO θ) +
    (r * Real.cos θ) • D 1 (r • Proofs.lT.lO θ)
  have e9J : 0 ≤ deriv E r := by
    rw [hderiv.deriv]
    exact mul_nonneg hr.le (integral_nonneg fun θ => hen (r • Proofs.lT.lO θ))
  have hX : 0 ≤ r * deriv E r := mul_nonneg hr.le e9J
  have hpoint (θ : ℝ) : (c / 2) * ‖W θ‖ ^ 2 ≤
      r ^ 2 * en (r • Proofs.lT.lO θ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (k3Q (D 0 (r • Proofs.lT.lO θ))
        (D 1 (r • Proofs.lT.lO θ)) r θ) (show 0 ≤ c / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (fJl g e hb (fun z => F.value (P z)) D
        (r • Proofs.lT.lO θ)).1 (sq_nonneg r)
    simp only [Fin.sum_univ_two] at h2
    dsimp only [W, en]
    nlinarith only [h1, h2]
  have hi : (c / 2) * (∫ θ in Icc (0 : ℝ) Real.pi, ‖W θ‖ ^ 2) ≤
      r ^ 2 * ∫ θ in Icc (0 : ℝ) Real.pi, en (r • Proofs.lT.lO θ) := by
    simpa only [integral_const_mul] using integral_mono_ae
      (hW.norm.integrable_sq.const_mul (c / 2)) (js0.const_mul (r ^ 2))
      (ae_of_all _ hpoint)
  have aTm : (∫ θ in Icc (0 : ℝ) Real.pi, ‖W θ‖ ^ 2) ≤
      (2 / c) * (r * deriv E r) := by
    calc
      _ ≤ (r ^ 2 * ∫ θ in Icc (0 : ℝ) Real.pi,
          en (r • Proofs.lT.lO θ)) / (c / 2) := by
        apply (le_div_iff₀ (show 0 < c / 2 by positivity)).mpr
        simpa only [mul_comm] using hi
      _ = _ := by rw [hderiv.deriv]; dsimp only [en]; field_simp
  have hSr : IsCompact (S r) := (isCompact_closedBall (0 : aW) r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have oqy : S r ⊆ closedBall (0 : aW) R3 ∩ {z | 0 ≤ z 1} :=
    hSS (hrange.2.le.trans t4Y)
  have hEr : E r ≤ F.energy g := k4T g he hinj hemb compact F hp hSr
    (fun z hz => hleft z (oqy hz).1) (by rintro _ ⟨z, hz, rfl⟩; exact hcap (oqy hz))
  by_cases cQ : ∀ θ ∈ Icc (0 : ℝ) Real.pi, ‖V θ - V 0‖ < δ
  · have hbound := acM r hr (hrange.2.le.trans cHt)
      (hFi.mono_measure (Measure.restrict_mono (hSS hrange.2.le) le_rfl))
      (fun i => (hDi i).mono_measure (Measure.restrict_mono (hSS hrange.2.le) le_rfl))
      V W hVC htarget hV0 hVπ hW hinc cQ alh
    calc
      E r ≤ A * ∫ θ in Icc (0 : ℝ) Real.pi, ‖W θ‖ ^ 2 := hbound
      _ ≤ A * ((2 / c) * (r * deriv E r)) := mul_le_mul_of_nonneg_left aTm hA.le
      _ = a * (r * deriv E r) := by dsimp only [a]; ring
      _ ≤ K * r * deriv E r := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right haK hX
  · push Not at cQ
    obtain ⟨θ, hθ, hθδ⟩ := cQ
    have aE5 := gta Real.pi_pos.le hW hinc
      0 ⟨le_rfl, Real.pi_pos.le⟩ θ hθ
    have hdelta : δ ^ 2 ≤ (2 * Real.pi / c) * (r * deriv E r) := by
      calc
        _ ≤ ‖V θ - V 0‖ ^ 2 := pow_le_pow_left₀ hδ.le hθδ 2
        _ ≤ Real.pi * ∫ θ in Icc (0 : ℝ) Real.pi, ‖W θ‖ ^ 2 := by
          simpa only [sub_zero] using aE5
        _ ≤ Real.pi * ((2 / c) * (r * deriv E r)) :=
          mul_le_mul_of_nonneg_left aTm Real.pi_pos.le
        _ = _ := by ring
    have abo : F.energy g ≤ b * (r * deriv E r) := by
      have h := mul_le_mul_of_nonneg_left hdelta (show 0 ≤ F.energy g / δ ^ 2 by positivity)
      calc
        F.energy g = (F.energy g / δ ^ 2) * δ ^ 2 := by field_simp
        _ ≤ (F.energy g / δ ^ 2) * ((2 * Real.pi / c) * (r * deriv E r)) := h
        _ = _ := by dsimp only [b]; ring
    exact hEr.trans (abo.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbK hX))
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT.aLT
theorem tWU {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {N : ℕ} {g : RiemannianMetric 3 M} (D : aO g)
    (e : M → Qa ℝ (Fin N)) (he : Qt (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (d4b : ∀ gE : RiemannianMetric 3 (Qa ℝ (Fin 3)),
      h5l gE)
    {U : Set aW} (hU : IsOpen U) (F : atO e U)
    (hmin : czI g F) :
    ∃ q : aW → M, Qj (𝓡 2) (𝓡 3) ∞ q U ∧
      q =ᵐ[volume.restrict U] F.value ∧
      (∀ i : Fin 2, (fun z => fderiv ℝ (e ∘ q) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        =ᵐ[volume.restrict U] F.derivative i) ∧
      ∀ z ∈ U, b91 D q z = 0 := by
  obtain ⟨q, hq1, hq⟩ := tWV g e he hinj hemb compact hU F hmin
  have hqs := tWW g e he hemb.injective hinj
    d4b hU F hmin q hq1.continuousOn hq
  refine ⟨q, hqs, hq, ?_, fun z hz =>
    tWX D e he hemb.injective hinj hU F hmin q hqs hq hz⟩
  intro i
  have hcomp : Qi ℝ 1 (e ∘ q) U :=
    (he.comp_contMDiffOn hqs).contDiffOn.of_le (by simp)
  apply jsE hU F q hcomp _ i
  filter_upwards [hq] with z hz
  rw [hz]
theorem tWY {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    {N : ℕ} {g : RiemannianMetric 3 M} (D : aO g)
    (e : M → Qa ℝ (Fin N)) (he : Qt (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (d4b : ∀ gE : RiemannianMetric 3 (Qa ℝ (Fin 3)),
      h5l gE)
    (γ : yW (M := M)) (a b c : q9) :
    k3w g D e γ a b c := by
  intro F hmin
  have hlocal := F.tWZ g e he hinj hemb compact γ.continuous a b c hmin
  obtain ⟨q, hqs, hq, hD, ai3⟩ := tWU D e he hinj
    hemb compact d4b isOpen_ball F.bb7 hlocal
  exact ⟨q, ⟨hqs, hq, hD, ai3⟩⟩
end PoincareMT.aLT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Bundle MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.aKP
variable {P : Type*} [Qk P] [Qw ℝ P]
  {M : Type*} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M] [T2Space M] {a b : ℝ} {J : Set ℝ}
omit [Qw ℝ P] [T2Space M] in
theorem t9x (F : bY 3 M (Icc a b)) (hJ : IsOpen J)
    (C : bFj F J)
    (Gamma : P → ℝ → yW (M := M))
    (hbase : ∀ q ∈ J, ∀ x, qo (Gamma 0 q) x = qo (C.loops q) x)
    (eMz : ∀ q ∈ J, ∀ x,
      jV (n := 3) (fun t => qo (C.loops t) x) q =
        adK F (fun y t => qo (C.loops t) y) q x)
    (q : ℝ) (hq : q ∈ J) (x : ℝ) :
    (F.metric q).cV (qo (Gamma 0 q) x)
      (jV (n := 3) (fun t => qo (Gamma 0 t) x) q -
        adK F (fun y t => qo (Gamma 0 t) y) q x) = 0 := by
  have he : (fun t => qo (Gamma 0 t) x) =ᶠ[𝓝 q]
      (fun t => qo (C.loops t) x) := by
    filter_upwards [hJ.mem_nhds hq] with t ht
    exact hbase t ht x
  have hv : (jV (n := 3) (fun t => qo (Gamma 0 t) x) q :
      lQ) = jV (n := 3) (fun t => qo (C.loops t) x) q :=
    congrArg (fun A : ℝ →L[ℝ] lQ => A 1)
      (he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  have hs : qo (Gamma 0 q) = qo (C.loops q) :=
    funext (hbase q hq)
  have hH : (adK F (fun y t => qo (Gamma 0 t) y) q x :
      lQ) = adK F (fun y t => qo (C.loops t) y) q x := by
    let H (c : ℝ → M) : lQ :=
      ((F.metric q).cV (c x) (jV (n := 3) c x))⁻¹ •
        adf (F.connection q) c
          (fun y => ((F.metric q).cV (c y) (jV (n := 3) c y))⁻¹ •
            jV (n := 3) c y) x
    change H (qo (Gamma 0 q)) = H (qo (C.loops q))
    exact congrArg H hs
  have hzero : (jV (n := 3) (fun t => qo (Gamma 0 t) x) q -
      adK F (fun y t => qo (Gamma 0 t) y) q x : lQ) = 0 := by
    rw [hv, hH, eMz q hq x, sub_self]
  simp only [RiemannianMetric.cV, hzero, map_zero, Real.sqrt_zero]
theorem t9l (F : bY 3 M (Icc a b))
    (hJ : IsOpen J) (hJF : J ⊆ Ioo a b) (C : bFj F J)
    (Gamma : P → ℝ → yW (M := M)) (delta : ℝ) (hdelta : 0 < delta)
    (ahj : Qj 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z => qo (Gamma z.1 z.2.2) z.2.1) (ball 0 delta ×ˢ (univ ×ˢ J)))
    (ajq : ∀ p ∈ ball 0 delta, ∀ q ∈ J, ∀ x,
      jV (n := 3) (qo (Gamma p q)) x ≠ 0)
    (hbase : ∀ q ∈ J, ∀ x, qo (Gamma 0 q) x = qo (C.loops q) x)
    (eMz : ∀ q ∈ J, ∀ x,
      jV (n := 3) (fun t => qo (C.loops t) x) q =
        adK F (fun y t => qo (C.loops t) y) q x)
    (K : Set ℝ) (hK : Qf K) (hKJ : K ⊆ J)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ delta ∧
      ∀ p ∈ ball 0 eta, ∀ q ∈ K, ∀ x,
        (F.metric q).cV (qo (Gamma p q) x)
          (jV (n := 3) (fun t => qo (Gamma p t) x) q -
            adK F (fun y t => qo (Gamma p t) y) q x) ≤ epsilon := by
  let U : Set (P × (ℝ × ℝ)) := ball 0 delta ×ˢ (univ ×ˢ J)
  let R : P × (ℝ × ℝ) → ℝ := fun z =>
    (F.metric z.2.2).cV (qo (Gamma z.1 z.2.2) z.2.1)
      (jV (n := 3) (fun t => qo (Gamma z.1 t) z.2.1) z.2.2 -
        adK F (fun y t => qo (Gamma z.1 t) y) z.2.2 z.2.1)
  have hU : IsOpen U := isOpen_ball.prod (isOpen_univ.prod hJ)
  have hR : Qr R U := t8a F _ U hU
    (fun z hz => Ioo_subset_Icc_self (hJF hz.2.2)) ahj
      (fun z hz => ajq z.1 hz.1 z.2.2 hz.2.2 z.2.1)
  have p8 : 0 < acA := by unfold acA; positivity
  have ae3 : ∀ z ∈ Icc 0 acA ×ˢ K,
      ∀ᶠ w in 𝓝 ((0 : P), z), R w < epsilon := by
    intro z hz
    have hmem : ((0 : P), z) ∈ U :=
      ⟨mem_ball_self hdelta, mem_univ _, hKJ hz.2⟩
    have hzero : R (0, z) = 0 := t9x F hJ C Gamma hbase eMz
      z.2 (hKJ hz.2) z.1
    exact (hR.continuousAt (hU.mem_nhds hmem)).eventually_lt_const (hzero ▸ hepsilon)
  have hall : ∀ᶠ p in 𝓝 (0 : P), ∀ z ∈ Icc 0 acA ×ˢ K, R (p, z) < epsilon :=
    (isCompact_Icc.prod hK).eventually_forall_of_forall_eventually
      (x₀ := (0 : P)) (P := fun p z => R (p, z) < epsilon) ae3
  obtain ⟨eta, jh, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨min eta delta, lt_min jh hdelta, min_le_right _ _, ?_⟩
  intro p hp q hq x
  obtain ⟨y, hy, hxy⟩ := (t9u F (Gamma p) q).exists_mem_Ico₀ p8 x
  rw [hxy]
  exact (hball (ball_subset_ball (min_le_left _ _) hp) (y, q)
    ⟨Ico_subset_Icc_self hy, hq⟩).le
omit [T2Space M] in
theorem t9k {N : ℕ} (F : bY 3 M (Icc a b))
    (hJ : IsOpen J) (hJF : J ⊆ Ioo a b)
    (Gamma : (Fin N → ℝ) → ℝ → yW (M := M))
    (delta : ℝ) (hdelta : 0 < delta)
    (ahj : Qj 𝓘(ℝ, (Fin N → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z => qo (Gamma z.1 z.2.2) z.2.1) (ball 0 delta ×ˢ (univ ×ˢ J)))
    (ajq : ∀ p ∈ ball 0 delta, ∀ q ∈ J, ∀ x,
      jV (n := 3) (qo (Gamma p q)) x ≠ 0)
    (K : Set ℝ) (hK : Qf K) (hKJ : K ⊆ J) :
    ∃ eta L : ℝ, 0 < eta ∧ eta ≤ delta ∧ 0 ≤ L ∧
      ∀ p ∈ ball 0 eta, ∀ q ∈ K, ayZ (F.metric q) (Gamma p q) ≤ L := by
  let V : (Fin N → ℝ) × (ℝ × ℝ) → ℝ := fun z =>
    oc F (fun x t => qo (Gamma z.1 t) x) z.2.2 z.2.1
  have hV : ContinuousOn V (ball 0 delta ×ˢ (univ ×ˢ J)) :=
    (k5V F _ _ (isOpen_ball.prod (isOpen_univ.prod hJ))
      (fun z hz => Ioo_subset_Icc_self (hJF hz.2.2)) ahj
        (fun z hz => ajq z.1 hz.1 z.2.2 hz.2.2 z.2.1)).continuousOn
  have hsub : closedBall (0 : Fin N → ℝ) (delta / 2) ×ˢ (Icc 0 acA ×ˢ K) ⊆
      ball 0 delta ×ˢ (univ ×ˢ J) := by
    intro z hz
    refine ⟨?_, mem_univ _, hKJ hz.2.2⟩
    exact mem_ball.mpr ((mem_closedBall.mp hz.1).trans_lt (by linarith))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Fin N → ℝ) (delta / 2)).prod
    (isCompact_Icc.prod hK)).exists_bound_of_continuousOn (hV.mono hsub)
  have p8 : 0 ≤ acA := by unfold acA; positivity
  refine ⟨delta / 2, acA * max B 0, by positivity, by linarith,
    mul_nonneg p8 (le_max_right _ _), ?_⟩
  intro p hp q hq
  have hi := (Proofs.lT.dxo (F.metric q) (Gamma p q)).intervalIntegrable
    (μ := volume) (0 : ℝ) acA
  have hbound : ∀ x ∈ Icc 0 acA,
      (F.metric q).cV (qo (Gamma p q) x)
        (jV (n := 3) (qo (Gamma p q)) x) ≤ max B 0 := by
    intro x hx
    exact (le_abs_self (V (p, (x, q)))).trans (by
      simpa only [Real.norm_eq_abs] using
        (hB (p, (x, q)) ⟨ball_subset_closedBall hp, hx, hq⟩).trans (le_max_left B 0))
  have h := intervalIntegral.integral_mono_on p8 hi
    (intervalIntegrable_const (c := max B 0)) hbound
  simpa only [ayZ, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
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
  [Qh M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {K : oz n M} {S : afq K}
theorem jZQ
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qr l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ))) :
    Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (univ ×ˢ Ioi (0 : ℝ)) := by
  apply bY.cbL.wmc G.limit.flow hl
  intro φ hφ hφc hφs
  exact G.p4K P hl hl0 hlim hφ hφc hφs
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoC {n : ℕ} (C : d5 n) :
    Qe C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {M : Type} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M] [Qh M] [Qn M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
structure cn4 {b : ℝ} (F : bY 3 M (Iic b))
    (κ : ℝ) (p : M) where
  center : ℕ → M
  radius : ℕ → ℝ
  flow : ℕ → bY 3 M (Iic 0)
  ahx : ∀ i, 0 < (F.connection b).aF (center i)
  radius_pos : ∀ i, 0 < radius i
  homothety : ∀ i s, aI5
    (F.metric (b + s / (F.connection b).aF (center i)))
    ((flow i).metric s) (Diffeomorph.refl (𝓡 3) M ∞)
    ((F.connection b).aF (center i))
  complete : ∀ i t, t ≤ 0 → mC ((flow i).metric t)
  nonnegative : ∀ i t, t ≤ 0 → ∀ x,
    ((flow i).connection t).aaO x
  asd : ∀ i, aBl (flow i) κ
  normalized : ∀ i, ((flow i).connection 0).aF (center i) = 1
  j0n : ∀ i t, t ≤ 0 → ((flow i).connection t).aF (center i) ≤ 1
  apC : ∀ i t, t ≤ 0 → ∀ x ∈ ((flow i).metric 0).ball (center i)
    (radius i * Real.sqrt ((F.connection b).aF (center i))),
      |((flow i).connection t).iQ x| ≤ 4
  iCL : Tendsto (fun i => ((F.metric b).edist p (center i)).toReal) atTop atTop
  p6f : Tendsto (fun i => (F.connection b).aF (center i)) atTop atTop
  iCN : Tendsto (fun i => radius i *
    Real.sqrt ((F.connection b).aF (center i))) atTop atTop
  p6g : Tendsto (fun i => ((F.metric b).edist p (center i)).toReal *
    Real.sqrt ((F.connection b).aF (center i))) atTop atTop
  p6h : Tendsto
    (fun i => radius i / ((F.metric b).edist p (center i)).toReal) atTop (𝓝 0)
structure j0o {b κ : ℝ} {F : bY 3 M (Iic b)} {p : M}
    (S : cn4 F κ p) (δ : ℝ) where
  convergence : al3
    (fun _ => d5.btL 3 M)
    (fun i t => (S.flow i).metric (t - δ)) S.center δ
  complete : ∀ t < δ, convergence.f9.aio (convergence.m4.metric t)
  apC : ∀ t < δ, ∀ x,
    (convergence.m4.connection t).iQ x ≤ 4
  nonnegative : ∀ t < δ, ∀ x,
    (convergence.m4.connection t).aaO x
  md7 : (1 / 2 : ℝ) ≤
    (convergence.m4.connection 0).aF convergence.base
  solution : oz 3 convergence.f9.carrier
  yHh : solution.kappa = κ / 27
  yHi : solution.flow.metric = convergence.m4.metric
  line : ℝ → convergence.f9.carrier
  yHj : ∀ s t, (convergence.m4.metric 0).edist (line s) (line t) =
    ENNReal.ofReal |s - t|
  yHl : line 0 = convergence.base
  surface : d5.{0} 2
  factor : oz 2 surface.carrier
  yHm : factor.kappa = κ / 54
  round : bC7 factor
  product : (surface.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
    convergence.f9.carrier
  bMR : ∀ t ≤ 0, ∀ (z : surface.carrier × ℝ)
    (v w : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
    (convergence.m4.metric t).inner (product z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) product z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) product z w) =
        (factor.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2
  lTe : ∀ t ≤ 0, ∀ x,
    (factor.flow.connection t).iQ (product.symm x).1 =
      (convergence.m4.connection t).iQ x
private theorem iBG
    {X : Type} [Qb X]
    [Qc (Qa ℝ (Fin 3)) X]
    [Qd (𝓡 3) ∞ X] {g h : RiemannianMetric 3 X}
    (D : aO g) (E : aO h) (heq : g = h) (x : X) :
    D.iQ x = E.iQ x := by
  subst h
  exact D.dyg E x
namespace cn4
variable {b κ : ℝ} {F : bY 3 M (Iic b)} {p : M}
  (S : cn4 F κ p)
theorem p6i (i : ℕ) :
    (S.flow i).metric 0 = ac3 (F.metric b)
      ((F.connection b).aF (S.center i)) (S.ahx i) := by
  let g := F.metric b
  let h := (S.flow i).metric 0
  let Q := (F.connection b).aF (S.center i)
  have hnn (a : RiemannianMetric 3 M) (x : M) (v : Qm (𝓡 3) x) :
      0 ≤ a.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (a.pos x v hv).le
  have hself (x : M) (v : Qm (𝓡 3) x) : h.inner x v v = Q * g.inner x v v := by
    have hh := (S.homothety i 0).n17 x v
    simpa only [Diffeomorph.coe_refl, id_eq, mfderiv_id,
      ContinuousLinearMap.id_apply, zero_div, add_zero, RiemannianMetric.cV,
      Real.sq_sqrt (hnn _ _ _)] using hh
  have hinner (x : M) (v w : Qm (𝓡 3) x) :
      h.inner x v w = Q * g.inner x v w := by
    have hh := hself x (v + w)
    simp only [map_add, add_apply] at hh
    rw [h.symm x w v, g.symm x w v, hself x v, hself x w] at hh
    linarith
  have heq : h.inner = (ac3 g Q (S.ahx i)).inner := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact hinner x v w
  have hext {a c : RiemannianMetric 3 M} (hh : a.inner = c.inner) : a = c := by
    cases a
    cases c
    cases hh
    rfl
  exact hext heq
theorem yHn (i : ℕ)
    (N : d9 ((S.flow i).metric 0)) (jg : N.scale = 1) :
    ∃ N' : d9 (F.metric b),
      N'.epsilon = N.epsilon ∧
      N'.scale = 1 / Real.sqrt ((F.connection b).aF (S.center i)) ∧
      N'.center = N.center ∧ N'.carrier = N.carrier ∧
      N'.cO = N.cO ∧ N'.dD = N.dD ∧
      N'.lK = N.lK := by
  obtain ⟨A, hεA, hsA, hcA, yHo, b2A, yHp, yHq⟩ :=
    d9.gCW (S.p6i i) N
  obtain ⟨B, hεB, hsB, hcB, yHr, yHs, yHt, yHu⟩ :=
    d9.pe0 _ (S.ahx i) A
  exact ⟨B, hεB.trans hεA, by rw [hsB, hsA, jg], hcB.trans hcA,
    yHr.trans yHo, yHs.trans b2A, yHt.trans yHp,
    yHu.trans yHq⟩
theorem p6j
    (P : auG) (hκ : 0 < κ)
    (hc : mC (F.metric b))
    (hop : ∀ x, (F.connection b).aaO x)
    (hmono : ∀ s t, s ≤ t → t ≤ b → ∀ x,
      (F.connection s).aF x ≤ (F.connection t).aF x)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ δ ≤ η ∧ Nonempty (j0o S δ) := by
  let C := fun _ : ℕ => d5.btL 3 M
  let L := fun i => S.radius i * Real.sqrt ((F.connection b).aF (S.center i))
  obtain ⟨δ, hδ, aBe, hδη, G, hcomplete, hbound, yZ, hscalar⟩ :=
    bGs.yG9
      C S.flow S.center P hκ S.complete S.nonnegative S.asd L S.iCN
      S.apC S.normalized S.j0n η hη
  have yHv (i : ℕ) := yHw
    (S.ahx i) (S.homothety i) hmono
  obtain ⟨K, hKκ, fhy⟩ := bGs.yHg
    C S.flow S.center P hκ hδ S.nonnegative S.asd yHv G hcomplete hbound
    yZ (lt_of_lt_of_le (by norm_num) hscalar)
  letI := G.f9.aTE (G.m4.metric 0)
  obtain ⟨γ, hγ, f0Q⟩ := F.yG8 P hc hop p
    S.center S.radius (fun i => (F.connection b).aF (S.center i))
    S.radius_pos S.ahx S.flow S.homothety S.complete S.nonnegative
    S.apC S.iCL S.p6g S.iCN
    S.p6h hδ G (hcomplete 0 hδ)
  have p6k (s t : ℝ) : (G.m4.metric 0).edist (γ s) (γ t) =
      ENNReal.ofReal |s - t| := by
    have h := hγ.edist_eq s t
    change (G.m4.metric 0).edist (γ s) (γ t) = edist s t at h
    simpa only [edist_dist, Real.dist_eq] using h
  have fX3 (t : ℝ) (x : G.f9.carrier) :
      (K.flow.connection t).iQ x =
        (G.m4.connection t).iQ x :=
    iBG (K.flow.connection t) (G.m4.connection t)
      (congrFun fhy t) x
  have bKL : ∀ t ≤ 0, ∀ x, (K.flow.connection t).iQ x ≤ 4 := by
    intro t ht x
    rw [fX3]
    exact hbound t (ht.trans_lt hδ) x
  obtain ⟨D, A, hAκ, ⟨aeV⟩, e, cOm, d4i⟩ :=
    K.iyQ P (by norm_num) bKL
      G.base γ (by intro s t; rw [congrFun fhy 0]; exact p6k s t)
  refine ⟨δ, hδ, aBe, hδη, ⟨{
    convergence := G
    complete := hcomplete
    apC := hbound
    nonnegative := yZ
    md7 := hscalar
    solution := K
    yHh := hKκ
    yHi := fhy
    line := γ
    yHj := p6k
    yHl := f0Q
    surface := D
    factor := A
    yHm := by rw [hAκ, hKκ]; ring
    round := aeV
    product := e
    bMR := ?_
    lTe := ?_
  }⟩⟩
  · intro t ht z v w
    rw [← congrFun fhy t]
    exact cOm t ht z v w
  · intro t ht x
    exact (d4i t ht x).trans (fX3 t x)
theorem md1
    (P : auG)
    {ε : ℝ} (hε : 0 < ε) (aHu : ε < 1 / 2) :
    ∃ η > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ η →
      ∀ G : al3
          (fun _ => d5.btL 3 M)
          (fun i t => (S.flow i).metric (t - δ)) S.center δ,
        G.f9.aio (G.m4.metric 0) →
        (1 / 2 : ℝ) ≤ (G.m4.connection 0).aF G.base →
      ∀ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
          G.f9.carrier) (q : aZ),
        Φ (q, 0) = G.base →
        (fun z v w => (G.m4.connection 0).aF G.base *
          oP (G.m4.metric 0) Φ z v w) =
            ada 0 →
        ∀ᶠ i in atTop, ∃ N : d9 ((S.flow (G.subsequence i)).metric 0),
          N.epsilon = ε ∧ N.scale = 1 ∧ N.center = S.center (G.subsequence i) ∧
          N.connection = (S.flow (G.subsequence i)).connection 0 ∧
          N.cO = (fun z => G.embedding i (Φ z)) := by
  exact bGs.md1
    (fun _ => d5.btL 3 M) S.flow S.center P
    S.complete S.nonnegative
    (fun i => S.radius i * Real.sqrt ((F.connection b).aF (S.center i)))
    S.iCN S.apC S.normalized S.j0n hε aHu
theorem j0m :
    Tendsto (fun i => 1 / Real.sqrt ((F.connection b).aF (S.center i)))
      atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp S.p6f)
end cn4
theorem yHy
    (P : auG)
    {b κ : ℝ} (F : bY 3 M (Iic b)) (hκ : 0 < κ)
    (hc : ∀ t ≤ b, mC (F.metric t))
    (hop : ∀ t ≤ b, ∀ x, (F.connection t).aaO x)
    (hmono : ∀ s t, s ≤ t → t ≤ b → ∀ x,
      (F.connection s).aF x ≤ (F.connection t).aF x)
    (hnc : ∀ t ≤ b, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (F.metric t).ball p r,
        |(F.connection s).iQ x| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ 3) ≤ m7 (F.metric t)
        ((F.metric t).ball p r))
    (p : M) (aFo : ¬ BddAbove (range (F.connection b).aF)) :
    ∃ S : cn4 F κ p,
      ∀ η > 0, ∃ δ, 0 < δ ∧ δ < 1 ∧ δ ≤ η ∧ Nonempty (j0o S δ) := by
  obtain ⟨q, r, H, hsource, hd, hQ, hL, hD, cQ⟩ :=
    F.yG2 P hc hop
      (fun s hs x => hmono s b hs le_rfl x) hnc p aFo
  choose hpos hr atI hcH md2 yHz hnorm hbase hbound using hsource
  let S : cn4 F κ p := {
    center := q
    radius := r
    flow := H
    ahx := hpos
    radius_pos := hr
    homothety := atI
    complete := hcH
    nonnegative := md2
    asd := yHz
    normalized := hnorm
    j0n := hbase
    apC := hbound
    iCL := hd
    p6f := hQ
    iCN := hL
    p6g := hD
    p6h := cQ
  }
  exact ⟨S, fun η hη => S.p6j P hκ (hc b le_rfl)
    (hop b le_rfl) hmono η hη⟩
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem yEN
    {κ : ℝ} (S : ami κ)
    (P : auG) :
    eyL S := by
  by_contra hn
  obtain ⟨C, g, D, p, hc, hflat, z9, cGi⟩ :=
    S.yFs P hn
  simp only [auP] at z9 cGi
  have hunit := g.yFt
    D hc hflat p S.aqS z9 1 (by norm_num)
  rw [one_pow, mul_one] at hunit
  rw [hunit] at cGi
  have hω := RiemannianMetric.bzK 3
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ (3 / 4 : ℝ) * RiemannianMetric.axf 3)).mp cGi
  linarith
end PoincareMT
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
theorem yQE
    (P : b6R.{u})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (S : aew.{u})
    {epsilon aQJ kappa r₀ mu : ℝ} {T₀ : ℝ≥0∞}
    (H : cS5 S epsilon aQJ kappa r₀ mu T₀)
    (hbound : bDu S)
    (gLP : ed0 S kappa r₀ T₀) :
    Nonempty (ab9 S (acV T₀)) := by
  obtain ⟨rho, v, jD, hv, z9⟩ :=
    gLB P.m04
      H.tobf6 hbound
  exact yQC
    P.m04.local_derivative_estimates_small bPi bJI bFE S
    H.cSP jD hv H.bXL
    gLP
    z9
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
  d5.isManifold
theorem yQD
    (hC : kD.{u})
    {S : aew.{u}} {T0 : ℝ≥0∞}
    {epsilon C kappa r0 mu : ℝ}
    (H : cS5 S epsilon C kappa r0 mu T0)
    (G : ab9 S (acV T0)) :
    ed0
      (bGt S G.subsequence G.ahP) kappa r0 T0 := by
  let S' := bGt S G.subsequence G.ahP
  refine { bounds := ?_ }
  intro T hT b9P
  have hI : Icc (-T) 0 ⊆ acV T0 :=
    iDA b9P
  obtain ⟨K, _hK, bKL⟩ :=
    G.limit.c2X (Icc (-T) 0) isCompact_Icc hI
  have hscalar : ∀ s ∈ Icc (-T) 0, ∀ x,
      (G.limit.flow.connection s).aF x ≤ 9 * K := by
    intro s hs x
    have habs := (G.limit.flow.connection s).bkD x
    norm_num only [Nat.cast_ofNat, sq] at habs
    have hnorm := (le_abs_self _).trans (bKL s hs x)
    have hle := (le_abs_self _).trans habs
    nlinarith
  let D : ℝ := max 4 (9 * K + 1)
  have hD : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hmax : max D 1 = D :=
    max_eq_left ((by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _))
  obtain ⟨aHx, _hTplusNonneg, bQj, eW1⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp b9P
  have cvz : 0 < aHx := ENNReal.ofReal_pos.mp
    ((ENNReal.ofReal_pos.mpr hT).trans bQj)
  have eW2 : T < aHx :=
    (ENNReal.ofReal_lt_ofReal_iff cvz).mp bQj
  refine ⟨13 * D, mul_nonneg (by norm_num) hD, ?_⟩
  intro A hA eta jh
  have hprefix := p8Y
    G hA (H.aHW aHx cvz eW1 A hA) T hT eW2 hI
    (fun s hs x _hx => hscalar s hs x)
  have ab5 := G.ahP.tendsto_atTop.eventually
    (j0M hC S H.branch D hD eta jh)
  filter_upwards [hprefix, ab5] with k hk iDn
  obtain ⟨e, he⟩ := hk
  let e' : bAW S' k A aHx kappa r0 := {
    embedding := e.embedding
    aL2 := e.aL2
    asd := e.asd }
  refine ⟨aHx, cvz, eW2, eW1, e', ?_, ?_⟩
  · intro s hs x hx
    let p := (bDy.bMU e eW2).aaF s hs x
    have hp : p.1 ∈ (S.flow (G.subsequence k)).interval :=
      ((S.flow (G.subsequence k)).aXf p.1).mp ⟨p.2⟩
    have h := (iDn p.1 hp p.2 (he s hs x hx)).1
    rw [hmax] at h
    exact h
  · intro s hs x hx
    let p := (bDy.bMU e eW2).aaF s hs x
    have hp : p.1 ∈ (S.flow (G.subsequence k)).interval :=
      ((S.flow (G.subsequence k)).aXf p.1).mp ⟨p.2⟩
    exact (iDn p.1 hp p.2 (he s hs x hx)).2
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
  d5.isManifold d5.t2Space d5.t3Space
  d5.measurableSpace d5.borelSpace d5.abd
theorem yNX
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ (S : aew.{u}) (epsilon C : ℝ),
        0 < epsilon → epsilon ≤ oB → 0 < C →
        GeneralizedBoundedDistanceHypotheses S epsilon C →
      ∀ (T : ℝ), 0 < T →
      ∀ G : ab9 S (Ioc (-T) 0),
      ∀ A : ℝ, 0 < A →
        ∃ B : ℝ, 0 ≤ B ∧
          ∀ t, t ∈ Ioc (-T) 0 →
          ∀ x, x ∈ closure ((G.limit.flow.metric 0).ball G.limit.base A) →
            (G.limit.flow.connection t).aF x ≤ B := by
  obtain ⟨p9a, yPr, yPs, dE5⟩ :=
    yPt P
  obtain ⟨p9b, yPu, _hComparisonMax, yPv⟩ :=
    p9c P
  obtain ⟨p9d, yPw, _hCompactMax, yPx⟩ :=
    yPy P
  refine ⟨min p9a (min p9b p9d),
    lt_min yPr (lt_min yPu yPw),
    (min_le_left _ _).trans yPs, ?_⟩
  intro S epsilon C hepsilon cn2 hC H T hT G A hA
  have yPz : epsilon ≤ p9a := cn2.trans (min_le_left _ _)
  have yPA : epsilon ≤ p9b :=
    cn2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have yPB : epsilon ≤ p9d :=
    cn2.trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hcompact : Qf (univ : Set G.limit.carrier.carrier)
  · obtain ⟨B, hB, hbound⟩ := yPx S epsilon C hepsilon yPB hC H T hT G hcompact
    exact ⟨B, hB, fun t ht x _hx => hbound t ht x⟩
  · obtain ⟨y, yPC, _hBmin, yPD⟩ :=
      dE5 S epsilon C hepsilon yPz hC H T hT G hcompact
    let : Qe G.limit.carrier.carrier := G.limit.connectedSpace
    let g := G.limit.flow.metric 0
    let : MetricSpace G.limit.carrier.carrier := G.limit.carrier.aTE g
    let rho := max A ((g.edist G.limit.base y).toReal + 1)
    have jD : 0 < rho := hA.trans_le (le_max_left _ _)
    let X := closure (g.ball G.limit.base rho)
    have yPE : Qf X := by
      apply IsCompact.of_isClosed_subset
        (g.aEl
          (G.limit.complete 0 G.limit.zero_mem) G.limit.base rho) isClosed_closure
      apply closure_minimal
        (fun x (hx : g.edist G.limit.base x < ENNReal.ofReal rho) => hx.le)
      exact isClosed_le (continuous_const.edist continuous_id) continuous_const
    have a5s : G.limit.base ∈ g.ball G.limit.base rho := by
      change g.edist G.limit.base G.limit.base < ENNReal.ofReal rho
      simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
        ENNReal.ofReal_pos.mpr jD
    have dbt : IsConnected X :=
      ⟨⟨G.limit.base, subset_closure a5s⟩,
        (g.isPreconnected_ball G.limit.base rho).closure⟩
    have hyX : y ∈ X := by
      apply subset_closure
      change g.edist G.limit.base y < ENNReal.ofReal rho
      apply (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top G.limit.base y)).mpr
      exact (lt_add_one _).trans_le (le_max_right _ _)
    obtain ⟨B, hB, hbound⟩ := yPv S epsilon C hepsilon yPA hC H T hT
      G X yPE dbt yPC (fun t ht => ⟨y, hyX, yPD t ht⟩)
    have hsubset : closure (g.ball G.limit.base A) ⊆ X := by
      apply closure_mono
      intro x hx
      exact hx.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    exact ⟨B, hB, fun t ht x hx => hbound t ht x (hsubset hx)⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.measurableSpace d5.borelSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem yPg :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ {S : aew.{u}} {T : ℝ}, 0 < T →
      ∀ (G : ab9 S (Ioc (-T) 0))
        (epsilon C : ℝ), 0 < epsilon → epsilon ≤ oB →
        (∀ k, c0I
          (S.flow (G.subsequence k)) epsilon C
          (S.base (G.subsequence k)).1 (S.base (G.subsequence k)).2) →
      ∀ F : bY 3 G.limit.carrier.carrier (Icc (-T) 0),
        (∀ t ∈ Ioc (-T) 0, F.metric t = G.limit.flow.metric t) →
        mC (F.metric (-T)) →
      ∀ x : G.limit.carrier.carrier,
        4 < (F.connection (-T)).aF x →
        (∃ N : d9 (F.metric (-T)),
          N.epsilon = 4 * epsilon ∧ N.connection = F.connection (-T) ∧
          (F.connection (-T)).aF x ≤
            16 * max 1 C * (F.connection (-T)).aF N.center) ∨
          Qf (univ : Set G.limit.carrier.carrier) := by
  classical
  obtain ⟨oB, mo, cQ, hshape⟩ :=
    p9r.{u}
  refine ⟨oB, mo, cQ, ?_⟩
  intro S T hT G epsilon C hepsilon hle hdense F d7 hcomplete x hx
  by_cases hcompact : Qf (univ : Set G.limit.carrier.carrier)
  · exact Or.inr hcompact
  apply Or.inl
  apply yNI hT hepsilon
    (hle.trans cQ) F hcomplete ?_ x hx
  intro t ht y hy
  have hleft : ∃ delta : ℝ, 0 < delta ∧ Icc (t - delta) t ⊆ Ioc (-T) 0 := by
    refine ⟨(t + T) / 2, by linarith [ht.1], ?_⟩
    intro s hs
    exact ⟨by linarith [hs.1, ht.1], hs.2.trans ht.2⟩
  have a0E
      (g' : RiemannianMetric 3 G.limit.carrier.carrier)
      (heq : g' = G.limit.flow.metric t) (D' : aO g')
      (hy' : 4 < D'.aF y) :
      ∃ N : d9 g',
        N.epsilon = 2 * epsilon ∧ N.connection = D' ∧
        D'.aF y ≤ 4 * max 1 C * D'.aF N.center ∧
        N.carrier ⊆ g'.ball y
          (4 * max 1 C + (2 * Real.pi + 2 * (2 * epsilon)⁻¹) * max 1 C + 1) := by
    subst g'
    have aZ5 : 4 < (G.limit.flow.connection t).aF y := by
      simpa only [D'.aMm (G.limit.flow.connection t)] using hy'
    have hs := (or_assoc.mpr
      (hshape G epsilon C hepsilon hle hdense t ht hleft y aZ5)).resolve_right hcompact
    obtain ⟨N, byk, _hNconnection, hratio, hball⟩ :=
      yOJ (G.limit.flow.connection t) aZ5 hs
    let N' : d9 (G.limit.flow.metric t) := {
      N with
      connection := D'
      aiy := by
        rw [D'.aMm N.connection]
        exact N.aiy
      aye := by
        rw [D'.aMm N.connection]
        exact N.aye }
    refine ⟨N', byk, rfl, ?_, hball⟩
    change D'.aF y ≤ 4 * max 1 C * D'.aF N.center
    simpa only [D'.aMm (G.limit.flow.connection t)] using hratio
  exact a0E (F.metric t) (d7 t ht) (F.connection t) hy
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yRv
    {S : aew.{u}} {T0 : ℝ≥0∞} {kappa r0 : ℝ}
    (G : ab9 S (acV T0))
    (H : ed0 S kappa r0 T0)
    {t : ℝ} (ht : t ∈ acV T0)
    (p : G.limit.carrier.carrier) :
    ∀ᶠ k in atTop, ∀ htk : t ∈ Icc (-G.exhaustion.time k) 0,
      chx (S.flow (G.subsequence k))
        ((G.embedding k).aaF t htk p) kappa r0 := by
  have hT0 : 0 < T0 := yQY.mp G.limit.zero_mem
  obtain ⟨T, _hmono, hT, _hcofinal, hcover⟩ :=
    mgn hT0
  obtain ⟨j, hj⟩ := (hcover {t} isCompact_singleton (singleton_subset_iff.mpr ht)).exists
  have htT : t ∈ Icc (-T j) 0 := hj (mem_singleton t)
  obtain ⟨R, hR, gLQ⟩ :=
    mgO G (K := {p}) isCompact_singleton
  obtain ⟨i, hi⟩ := edY G (K := {p}) isCompact_singleton
  obtain ⟨B, _hB, acg⟩ := H.yQB (T j) (hT j).1 (hT j).2
  have cej := G.ahP.tendsto_atTop.eventually
    (acg R hR 1 zero_lt_one)
  filter_upwards [gLQ, eventually_ge_atTop i, cej] with k hk hik hEk htk
  obtain ⟨y, hy, hzero⟩ := hk p (mem_singleton p)
  obtain ⟨_Tplus, _hTplus, _hTT, _hTT0, ⟨E⟩⟩ := hEk
  have hp : p ∈ G.exhaustion.space k :=
    G.exhaustion.avu hik (hi (mem_singleton p))
  have h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have h0T : (0 : ℝ) ∈ Icc (-T j) 0 :=
    ⟨neg_nonpos.mpr (hT j).1.le, le_rfl⟩
  have nZ : (G.embedding k).aaF 0 h0 p = E.embedding.aaF 0 h0T y :=
    (hzero h0).trans (E.aL2 h0T y hy).symm
  have hpoint := Cylinder.j0P (G.embedding k) E.embedding
    ordConnected_Icc ordConnected_Icc hp hy h0 h0T nZ t htk htT
  rw [hpoint]
  exact E.asd t htT y hy
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem ySq :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ (_hC : kD.{u})
        {S : aew.{u}}
        {epsilon aQJ kappa r0 mu : ℝ}
        (_H : bf6 S epsilon aQJ kappa r0 mu),
        epsilon ≤ oB → bDu S →
      ∀ (G : bep
          (ba7 S) (bDz S) 1),
        G.f9.aio G.adP →
      ∀ (D : aO G.adP) (x : G.f9.carrier),
        4 < D.aF x →
        (∃ N : d9 G.adP,
          N.epsilon = 2 * epsilon ∧ N.connection = D ∧
            D.aF x ≤
              max 1 (2 * aQJ) * D.aF N.center) ∨
          Qf (univ : Set G.f9.carrier) := by
  classical
  obtain ⟨oB, mo, cQ, b1Y⟩ :=
    ySb.{u, 0, 0}
  refine ⟨oB, mo, cQ, ?_⟩
  intro hC S epsilon aQJ kappa r0 mu H hepsilon hbound G hcomplete D x hx
  let : Qe G.f9.carrier :=
    connectedSpace_iff_univ.mpr G.f9.connected
  let : MetricSpace G.f9.carrier := G.f9.aTE G.adP
  have iDK := H.epsilon_pos
  let rho := max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (aQJ / 2) + 1
  have jD : 0 < rho := by
    have hp : 0 < (2 * Real.pi + 2 * epsilon⁻¹) / 2 := by positivity
    have hm := le_max_left ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (aQJ / 2)
    dsimp only [rho]
    linarith
  let R := 2 * rho + 1
  have hR : 0 < R := by dsimp only [R]; linarith
  have adr : 2 * rho < R := by dsimp only [R]; linarith
  have hclosure : Qf (closure (G.adP.ball x R)) := by
    apply IsCompact.of_isClosed_subset
      (G.adP.aEl hcomplete x R) isClosed_closure
    apply closure_minimal
      (fun y (hy : G.adP.edist x y < ENNReal.ofReal R) => hy.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  let K := closure (G.adP.ball x R) ∪ {G.base}
  have hK : Qf K := hclosure.union isCompact_singleton
  have hpK : G.base ∈ K := Or.inr (mem_singleton G.base)
  have hxK : x ∈ K := by
    apply Or.inl
    apply subset_closure
    change EDist.edist x x < ENNReal.ofReal R
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr hR
  obtain ⟨j, hj⟩ := G.aoZ hK
  let Y : TopologicalSpace.Opens G.f9.carrier :=
    ⟨G.exhaustion j, G.ae9 j⟩
  obtain ⟨centers, radius, akf, hcover⟩ :=
    hK.jCp (𝓡 3) (G.ae9 j) hj
  let ι := {q : G.f9.carrier // q ∈ centers}
  let q : ι → G.f9.carrier := Subtype.val
  let c (i : ι) := extChartAt (𝓡 3) (q i)
  let U (i : ι) := ball (c i (q i)) (2 * radius (q i))
  let L (i : ι) := closedBall (c i (q i)) (radius (q i))
  have hr (i : ι) : 0 < radius (q i) := (akf i.val i.property).2.1
  have hU (i : ι) : IsOpen (U i) := isOpen_ball
  have hL (i : ι) : Qf (L i) := isCompact_closedBall _ _
  have hLU (i : ι) : L i ⊆ U i :=
    closedBall_subset_ball (by linarith [hr i])
  have cvC (i : ι) : U i ⊆ (c i).target :=
    fun _ hz => ((akf i.val i.property).2.2 (ball_subset_closedBall hz)).1
  have b7a (i : ι) : ∀ z ∈ U i, (c i).symm z ∈ G.exhaustion j :=
    fun _ hz => ((akf i.val i.property).2.2 (ball_subset_closedBall hz)).2
  let psi (i : ι) (z : Qa ℝ (Fin 3)) : Y :=
    if hz : z ∈ U i then ⟨(c i).symm z, b7a i z hz⟩
    else ⟨G.base, G.a1H j⟩
  have dek (i : ι) (z : Qa ℝ (Fin 3)) (hz : z ∈ U i) :
      (psi i z).val = (c i).symm z := by simp only [psi, dif_pos hz]
  have aad (i : ι) : Qj (𝓡 3) (𝓡 3) ∞ (psi i) (U i) := by
    intro z hz
    apply (ContMDiffWithinAt.subtypeVal_comp_iff Y (psi i) (U i) z).mp
    exact (((contMDiffOn_extChartAt_symm (q i)).mono (cvC i)) z hz).congr
      (fun y hy => dek i y hy) (dek i z hz)
  have dVI (i : ι) : L i ⊆ (c i).target := (hLU i).trans (cvC i)
  have ed1 (i : ι) : (c i).symm '' L i ⊆ G.exhaustion j := by
    rintro _ ⟨z, hz, rfl⟩
    exact b7a i z (hLU i hz)
  have asK : K ⊆ ⋃ i : ι, (c i).symm '' L i := by
    intro y hy
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hcover hy)
    obtain ⟨hzmem, hzy⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨⟨z, hzmem⟩, ?_⟩
    exact ⟨extChartAt (𝓡 3) z y, ball_subset_closedBall hzy.2,
      (extChartAt (𝓡 3) z).left_inv hzy.1⟩
  obtain ⟨W, T, B, _hW, hT, _hB, N, E, P, himage, hP, yP, _hcurv⟩ :=
    qac hC H hbound G hcomplete j
  let d := ⌊(2 * epsilon)⁻¹⌋₊ + 1
  obtain ⟨s, hs, _hdelta, adX, _hjets0, _hscalar0, qO, hscalar, hmaps⟩ :=
    yRO S G j N hT E P himage hP yP
      D epsilon aQJ (fun k => H.canonical (G.subsequence (k + N)))
      q U L hU cvC hL hLU psi aad dek K hK hj asK d x jD adr
      (show closure (G.adP.ball x R) ⊆ K from subset_union_left)
  let nu (k : ℕ) := G.subsequence (k + N)
  let Q (k : ℕ) := S.scale (nu k)
  let t (k : ℕ) := (S.base (nu k)).1 + s k / Q k
  let f (k : ℕ) (y : G.f9.carrier) :=
    (E k).embedding.forward (s k) (hs k) (G.embedding (k + N) y).val
  let h : ∀ k, RiemannianMetric 3 ((S.flow (nu k)).slice (t k)).carrier :=
    fun k => M13.ado ((S.flow (nu k)).metric (t k)) (Q k)
      (S.aez (nu k))
  change TendstoUniformlyOn
    (fun k y => (S.flow (nu k)).scalar ⟨t k, f k y⟩ / Q k)
    D.aF atTop K at hscalar
  have tW : ∀ᶠ k in atTop, 4 < (S.flow (nu k)).scalar ⟨t k, f k x⟩ / Q k :=
    (hscalar.tendsto_at hxK).eventually (Ioi_mem_nhds hx)
  have ae8 : ∀ᶠ k in atTop, Nonempty
      (aRg (F := S.flow (nu k))
        (t k) (f k x) epsilon aQJ) := by
    filter_upwards [tW] with k hk
    exact (adX k).2 (f k x) ((lt_div_iff₀ (S.aez (nu k))).mp hk).le
  have bSx : G.adP.ball x (2 * rho) ⊆ K := by
    intro y hy
    apply Or.inl
    apply subset_closure
    exact hy.trans_le (ENNReal.ofReal_le_ofReal adr.le)
  have w7 : ∀ᶠ k in atTop, ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3)
      G.f9.carrier ((S.flow (nu k)).slice (t k)).carrier ∞,
      e.source = G.exhaustion j ∧
      (e : G.f9.carrier → ((S.flow (nu k)).slice (t k)).carrier) = f k ∧
      (h k).ball (f k x) rho ⊆ f k '' K := by
    filter_upwards [hmaps] with k hk
    obtain ⟨e, hes, hef, _het, hball⟩ := hk
    exact ⟨e, hes, hef, hball.trans (image_mono bSx)⟩
  exact b1Y (ι := ι) G.adP D G.base x
    (qab S G D) hx epsilon aQJ
    iDK hepsilon (fun k => S.flow (nu k)) t Q
    (fun k => S.aez (nu k)) f (G.exhaustion j) K
    (G.ae9 j) (G.bhm j).isPreconnected
    hK hj hpK hxK q L hL dVI ed1 asK hscalar ae8 w7 qO
end PoincareMT.M30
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
theorem wbb
    (P : aXn.{u})
    {kappa D : ℝ} (aaS : 0 < kappa) (hD : 0 ≤ D) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qh M] [Qn M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qe M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa →
        (K.flow.connection 0).aF p = 1 →
        Qf (univ : Set M) →
        au4 (K.flow.metric 0) univ ≤ D →
        ∀ y : M, ∀ v w : Qm (𝓡 3) y,
          Qu ℝ ![v, w] →
          c < (K.flow.connection 0).oH y v w := by
  obtain ⟨c, hc, hbound⟩ := wbi P aaS hD
  refine ⟨c, hc, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aUG aiA hcompact hdiam y v w hvw
  let B := K.toSmallBased p aaS aUG aiA
  let e := Poincare.Manifold.buK (𝓡 3) M
  have bBP : Qf (univ : Set B.carrier.carrier) :=
    K.toSmallBased_isCompact p aaS aUG aiA hcompact
  have jeX : au4 (B.flow.flow.metric 0) univ ≤ D := by
    change au4 (K.flow.shrink.metric 0) univ ≤ D
    rwa [bY.jKQ]
  have hind : Qu ℝ
      ![mfderiv (𝓡 3) (𝓡 3) e y v, mfderiv (𝓡 3) (𝓡 3) e y w] := by
    let de := e.mfderivToContinuousLinearEquiv (by simp) y
    convert! hvw.map' de.toLinearMap (LinearMap.ker_eq_bot.mpr de.injective) using 1
    funext i
    fin_cases i <;> rfl
  have h := hbound B bBP jeX (e y)
    (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w) hind
  have hsec := Homothety.dkO
    (K.flow.metric 0) (B.flow.flow.metric 0) e 1 zero_lt_one
    (K.flow.gCX 0) (K.flow.connection 0)
    (B.flow.flow.connection 0) y v w
  simpa only [div_one] using h.trans_eq hsec
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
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
theorem we6
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    {δ ε : ℝ} (N : amh G.limit.flow 0 δ)
    (hδε : δ < ε) (au7 : ε < 1 / 200) :
    ∃ U : Set G.limit.carrier.carrier, IsOpen U ∧ N.center ∈ U ∧
      ∀ᶠ k in atTop, ∀ x ∈ U,
        ∃ Q : amh (S.term (G.subsequence k)).flow 0 ε,
          Q.center = ((e k).toFun (0, x)).2 := by
  have hδ : 0 < δ := N.aZU ▸ N.adU.epsilon_pos
  have hε : 0 < ε := hδ.trans hδε
  have kF : ε < 1 / 2 := au7.trans (by norm_num : (1 / 200 : ℝ) < 1 / 2)
  have cQ : N.adU.epsilon < 1 / 200 := by
    rw [N.aZU]
    exact hδε.trans au7
  have hcompact := N.adU.djY
    (G.limit.flow.complete 0 le_rfl)
  have hR : 0 < (G.limit.flow.flow.connection 0).aF N.center := by
    simpa only [N.bPO, N.bhz] using N.adU.aiy
  have lZ : aiP N.adU.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => (G.limit.flow.flow.connection 0).aF N.center *
        oP
          (G.limit.flow.flow.metric (u / (G.limit.flow.flow.connection 0).aF N.center))
          N.adU.cO z v w) := by
    rw [N.aZU]
    simpa only [zero_add] using N.aj0
  have hscalar := hconv.gDj
    (fun k t ht x hx => nT k t 0 x ht le_rfl hx) N.center
  have acg := hconv.wfA nT
    N.adU hcompact cQ hR lZ
    (Prod.fst : ℕ × G.limit.carrier.carrier → ℕ) tendsto_fst hscalar
  have b6x := hconv.wfe nT
    N.adU hcompact cQ
  let b := δ⁻¹ - ε⁻¹
  have hb : 0 < b := sub_pos.mpr ((inv_lt_inv₀ hε hδ).mpr hδε)
  have hcenter : N.center ∈ N.adU.carrier := by
    rw [← N.bhz]
    exact N.adU.abQ N.adU.aay
  have mJ : (N.adU.dD N.center).2 = 0 := by
    rw [← N.bhz]
    exact ((N.adU.aDr _).mp
      N.adU.aay).2
  have wfD : ContinuousAt (fun x => (N.adU.dD x).2) N.center :=
    (N.adU.afX.contMDiffAt
      (N.adU.rO.mem_nhds hcenter)).continuousAt.snd
  have wfE : ∀ᶠ x in 𝓝 N.center,
      (N.adU.dD x).2 ∈ Ioo (-b) b :=
    wfD.preimage_mem_nhds (isOpen_Ioo.mem_nhds
      (by rw [mJ]; exact ⟨neg_lt_zero.mpr hb, hb⟩))
  have wfF : ∀ᶠ x in 𝓝 N.center, x ∈ N.adU.carrier :=
    N.adU.rO.mem_nhds hcenter
  have iJ := wfF.and wfE
  have ad7 : ∀ᶠ p : ℕ × G.limit.carrier.carrier in atTop ×ˢ 𝓝 N.center,
      ∃ Q : amh (S.term (G.subsequence p.1)).flow 0 ε,
        Q.center = ((e p.1).toFun (0, p.2)).2 := by
    filter_upwards [acg, hscalar.eventually (isOpen_Ioi.mem_nhds hR),
      tendsto_fst.eventually b6x, tendsto_snd.eventually iJ]
      with p wfG hpR hpB jK9
    obtain ⟨B, hBε, _, _, _, cGs, _⟩ := hpB
    let q := (N.adU.dD p.2).1
    let s := (N.adU.dD p.2).2
    have hsub : MapsTo (fun t : ℝ => t + s)
        (Ioo (-ε⁻¹) ε⁻¹) (Ioo (-δ⁻¹) δ⁻¹) := by
      intro t ht
      have hs : -b < s ∧ s < b := jK9.2
      dsimp only [b] at hs
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    have hmap : B.cO (q, s) = ((e p.1).toFun (0, p.2)).2 := by
      rw [cGs, G.pbI]
      rw [show N.adU.cO (q, s) = p.2 from
        N.adU.aif jK9.1]
    obtain ⟨Q, hQ, _, _, _⟩ := a0P.wfu
      (S.term (G.subsequence p.1)).flow B hδ hδε.le kF
      (hBε.trans N.aZU).le q s hsub
      (by rwa [hmap]) (by simpa only [hmap, cGs, N.aZU] using wfG)
    exact ⟨Q, hQ.trans hmap⟩
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_prod_iff.mp ad7
  obtain ⟨U, hUV, hUopen, hUc⟩ := mem_nhds_iff.mp hV
  refine ⟨U, hUopen, hUc, ?_⟩
  filter_upwards [hA] with k hk x hx
  have hmem : (k, x) ∈ A ×ˢ V := ⟨hk, hUV hx⟩
  exact hAV hmem
end aqw
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
private theorem v9i
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (x : M) (a b : Qm (𝓡 3) x)
    (ha : g.inner x a a = 1) (hb : g.inner x b b = 1) (hab : g.inner x a b = 0) :
    Qu ℝ ![a, b] := by
  apply linearIndependent_fin2.mpr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun hz => by simp [hz] at hb, ?_⟩
  intro r hr
  have hh := congrArg (fun w => g.inner x w b) hr
  simp only [map_smul, smul_apply, smul_eq_mul, hb, mul_one, hab] at hh
  subst r
  simp only [zero_smul] at hr
  simp [← hr] at ha
theorem v9j
    (P : a6Q.{u})
    (eaf : fSL) :
    imT.{u} := by
  let atS : ℝ := min buV (1 / 8)
  have ab8 : 0 < atS := lt_min jJ8 (by norm_num)
  refine ⟨atS, ab8, ?_⟩
  intro epsilon hε pbV
  have au7 : epsilon < 1 / 4 :=
    (pbV.trans (min_le_right _ _)).trans_lt (by norm_num)
  have lDs : epsilon ≤ buV := pbV.trans (min_le_left _ _)
  obtain ⟨D, hD, ach⟩ := v9k P hε au7 lDs
  obtain ⟨C, hC, j4⟩ := v9l P hD
  obtain ⟨B, hB, jG⟩ := v9m P eaf hD
  let D₁ : ℝ := max B C
  have hBD : B ≤ D₁ := le_max_left _ _
  have hCD : C ≤ D₁ := le_max_right _ _
  have hD₁ : 1 < D₁ := hC.trans_le hCD
  have hCpos : 0 < C := zero_lt_one.trans hC
  have am1 : 0 < B := zero_lt_one.trans hB
  refine ⟨D, D₁, hD, hD₁, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp _hpositive
  let : NoncompactSpace M := not_compactSpace_iff.mp fun hcompact =>
    amp (isCompact_univ_iff.mpr hcompact)
  intro S
  obtain ⟨A⟩ := P.normalization M K S.center 0 le_rfl
  have hR : 0 < (K.flow.connection 0).aF S.center := A.baS ▸ A.iO
  obtain ⟨b1Q, lDt, lDu⟩ := j4 K S.center amp
  refine {
    epsilon_pos := hε
    jJ9 := hR
    v9n := hD
    v9o := hD₁
    lC8 := ach K amp S
    fSh := ?_
    inm := ?_ }
  · intro x hx a b ha hb hab
    have hlin := v9i (K.flow.metric 0) x a b ha hb hab
    constructor
    · exact (mul_le_mul_of_nonneg_right (inv_anti₀ am1 hBD) hR.le).trans_lt
        (jG K S amp x hx a b hlin)
    · exact (b1Q x hx a b).trans_le (mul_le_mul_of_nonneg_right hCD hR.le)
  · have jg : 0 ≤ (K.flow.connection 0).aF S.center ^ (-3 / 2 : ℝ) :=
      Real.rpow_nonneg hR.le _
    constructor
    · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hCpos hCD (by norm_num : (-3 / 2 : ℝ) ≤ 0))
        jg)).trans_lt lDt
    · exact lDu.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hCpos.le hCD (by norm_num : (0 : ℝ) ≤ 3 / 2)) jg))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace PoincareMT
local instance ae6y :
    Qc (Qa ℝ (Fin 3)) e8 :=
  RiemannianMetric.aAN (n := 2) (M := aZ)
local instance ae6z :
    Qd (𝓡 3) ∞ e8 :=
  RiemannianMetric.aKB (n := 2) (M := aZ)
def iod (q : aZ)
    (x : Qa ℝ (Fin 3)) : e8 :=
  evl q ((RiemannianMetric.alu 2).symm x)
theorem pe5 (q : aZ) :
    Qt (𝓡 3) (𝓡 3) ∞ (iod q) :=
  (pe6 q).comp
    (RiemannianMetric.alu 2).symm.toContinuousLinearMap.contMDiff
theorem jLf (q : aZ)
    (x v : Qa ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (iod q) x v =
      mfderiv 𝓘(ℝ, n6) (𝓡 3) (evl q)
        ((RiemannianMetric.alu 2).symm x)
        ((RiemannianMetric.alu 2).symm v) := by
  let T := (RiemannianMetric.alu 2).symm.toContinuousLinearMap
  have h := mfderiv_comp_apply x
    ((pe6 q).mdifferentiable (by simp) _)
    T.mdifferentiableAt v
  rw [T.mfderiv_eq] at h
  exact h
theorem pe7 (q : aZ)
    (x v w : Qa ℝ (Fin 3)) :
    aPd.inner x v w =
      aHr.inner (iod q x)
        (mfderiv (𝓡 3) (𝓡 3) (iod q) x v)
        (mfderiv (𝓡 3) (𝓡 3) (iod q) x w) := by
  rw [jLf,
    jLf]
  exact (wgL q
    ((RiemannianMetric.alu 2).symm x)
    ((RiemannianMetric.alu 2).symm v)
    ((RiemannianMetric.alu 2).symm w)).symm
theorem jLd
    (D : aO aPd)
    (x : Qa ℝ (Fin 3)) : D.aF x = 1 := by
  let q : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩
  rw [D.av9 aHr.abj isOpen_univ
    (pe5 q).contMDiffOn
    (fun y _ v w => pe7 q y v w) (mem_univ x),
    pe8]
theorem wgM
    (D : aO aPd)
    (x v w : Qa ℝ (Fin 3)) :
    D.e4 x v w =
      (16 / (‖((RiemannianMetric.alu 2).symm x).1‖ ^ 2 + 4) ^ 2) *
        ⟪((RiemannianMetric.alu 2).symm v).1,
          ((RiemannianMetric.alu 2).symm w).1⟫_ℝ := by
  let q : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩
  rw [D.bgB aHr.abj isOpen_univ
    (pe5 q).contMDiffOn
    (fun y _ a b => pe7 q y a b) (mem_univ x),
    jLf,
    jLf]
  exact wgN aHr.abj q
    ((RiemannianMetric.alu 2).symm x)
    ((RiemannianMetric.alu 2).symm v)
    ((RiemannianMetric.alu 2).symm w)
theorem lFv
    (D : aO aPd)
    (v w : Qa ℝ (Fin 3)) :
    D.e4 0 v w = ⟪((RiemannianMetric.alu 2).symm v).1,
      ((RiemannianMetric.alu 2).symm w).1⟫_ℝ := by
  rw [wgM]
  norm_num
theorem lFu
    (D : aO aPd) (i j : Fin 3) :
    D.e4 0 (afE i) (afE j) =
      if i = j ∧ i ≠ 2 then 1 else 0 := by
  rw [lFv,
    fkl,
    fkl]
  fin_cases i <;> fin_cases j <;>
    norm_num [oK, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply] <;> decide
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
theorem vaR {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qh M] [Qn M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N : d9 g), N.epsilon ≤ oB →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ v : Qa ℝ (Fin 3),
      |N.connection.e4 (N.cO (q, s))
        (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0 v)
        (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0 v) -
        ‖((RiemannianMetric.alu 2).symm v).1‖ ^ 2| ≤ α * ‖v‖ ^ 2 := by
  obtain ⟨oB, hpos, hcap, adh⟩ := vaS.{u} hα
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N hepsilon q s hs v
  obtain ⟨h, D, V, hV, h0, aa9, heq⟩ :=
    N.lmh q hs
  have iJ : h.jd =ᶠ[𝓝 0] N.b51 q s :=
    Filter.mem_of_superset (hV.mem_nhds h0) heq
  have asQ := adh N hepsilon q hs h D iJ v
  rw [N.vaT q s h D hV h0 aa9 heq,
    vaU] at asQ
  exact asQ
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u v
namespace PoincareMT.nF
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
theorem vg0
    {dQ : E3 → ak9 S} {z : E3}
    (aaV : MDifferentiableAt (𝓡 3) (𝓡 3) dQ z) :
    ((zS.aRk S H).metric 0).c7 dQ z =
      (S.scale⁻¹ ^ 2) • (F.metric t).c7
        ((Subtype.val : ak9 S → (F.slice t).carrier) ∘ dQ) z := by
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : ak9 S → (F.slice t).carrier) (dQ z) :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := ak9 S) (n := 1)).mdifferentiable
      one_ne_zero (dQ z)
  ext v w
  change (H.rescaling.flow.metric 0).inner (dQ z)
      (mfderiv (𝓡 3) (𝓡 3) dQ z v) (mfderiv (𝓡 3) (𝓡 3) dQ z w) =
    (S.scale⁻¹ ^ 2) * (F.metric t).inner (dQ z).val
      (mfderiv (𝓡 3) (𝓡 3)
        ((Subtype.val : ak9 S → (F.slice t).carrier) ∘ dQ) z v)
      (mfderiv (𝓡 3) (𝓡 3)
        ((Subtype.val : ak9 S → (F.slice t).carrier) ∘ dQ) z w)
  rw [mfderiv_comp z hi aaV]
  exact zS.fOD S H (dQ z)
    (mfderiv (𝓡 3) (𝓡 3) dQ z v) (mfderiv (𝓡 3) (𝓡 3) dQ z w)
variable {M : Type v} [Qb M]
  [Qc E3 M] [Qd (𝓡 3) ∞ M]
theorem vg1
    (hepsilon : epsilon ≤ (1 / 200 : ℝ)) {R : ℝ} (hR : R < 1 / 8)
    (dQ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 (ak9 S) ∞)
    (hsource : dQ.source = Metric.ball 0 R)
    (htarget : dQ.target =
      ((zS.aRk S H).metric 0).ball
        (baF S) R)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M (F.slice t).carrier ∞)
    (K : Set M)
    (lP : ∀ y ∈ S.carrier,
      |(S.dD y).2| ≤ 2 * epsilon⁻¹ / 3 →
        y ∈ e.target ∧ e.symm y ∈ K)
    (ayB : RiemannianMetric 3 M) (Q Ri delta : ℝ) (hRi : 0 < Ri)
    (hdelta : 0 < 1 + delta)
    (bkK : ∀ x ∈ K, ∀ v : TangentSpace (𝓡 3) x,
      (1 + delta)⁻¹ * ayB.inner x v v ≤
        Q * (F.metric t).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v) ∧
      Q * (F.metric t).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
        (1 + delta) * ayB.inner x v v) :
    let Psi := d8m S dQ e
    let a := Q * S.scale ^ 2
    ∀ z ∈ Metric.ball 0 R, ∀ v : E3,
      (Ri * a) / (1 + delta) *
          ((zS.aRk S H).metric 0).c7 dQ z v v ≤
        RiemannianMetric.c7 (M13.ado ayB Ri hRi)
          Psi z v v ∧
      RiemannianMetric.c7 (M13.ado ayB Ri hRi)
          Psi z v v ≤
        (Ri * a) * (1 + delta) *
          ((zS.aRk S H).metric 0).c7
            dQ z v v := by
  let Psi := d8m S dQ e
  obtain ⟨aMq, hpoint, _, _, _, _⟩ :=
    loD S H hepsilon hR dQ hsource htarget e K lP
  dsimp only
  intro z hz v
  have aaV : MDifferentiableAt (𝓡 3) (𝓡 3) dQ z :=
    dQ.mdifferentiableAt (by simp) (hsource.symm ▸ hz)
  have vg2 : MDifferentiableAt (𝓡 3) (𝓡 3) Psi z :=
    Psi.mdifferentiableAt (by simp) (aMq.symm ▸ hz)
  have ju := oS9 S H hepsilon hR dQ hsource htarget hz
  have loK := lP (dQ z).val (dQ z).property
    (ju.trans (by have hi := inv_pos.mpr S.epsilon_pos; linarith))
  have gyt : Psi z ∈ e.source := e.symm.toPartialEquiv.map_source loK.1
  have bZS : MDifferentiableAt (𝓡 3) (𝓡 3) e (Psi z) :=
    e.mdifferentiableAt (by simp) gyt
  have etq : e ∘ Psi =ᶠ[𝓝 z]
      ((Subtype.val : ak9 S → (F.slice t).carrier) ∘ dQ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact (hpoint y hy).2
  have hnorm := vg0 S H aaV
  have z8 : Q * (F.metric t).inner (e (Psi z))
        (mfderiv (𝓡 3) (𝓡 3) e (Psi z) (mfderiv (𝓡 3) (𝓡 3) Psi z v))
        (mfderiv (𝓡 3) (𝓡 3) e (Psi z) (mfderiv (𝓡 3) (𝓡 3) Psi z v)) =
      (Q * S.scale ^ 2) *
        ((zS.aRk S H).metric 0).c7
          dQ z v v := by
    calc
      _ = Q * (F.metric t).c7 (e ∘ Psi) z v v := by
        change _ = Q * (F.metric t).inner (e (Psi z))
          (mfderiv (𝓡 3) (𝓡 3) (e ∘ Psi) z v)
          (mfderiv (𝓡 3) (𝓡 3) (e ∘ Psi) z v)
        rw [mfderiv_comp z bZS vg2]
        rfl
      _ = Q * (F.metric t).c7
          ((Subtype.val : ak9 S → (F.slice t).carrier) ∘ dQ) z v v := by
        rw [(F.metric t).esS₉₉ etq]
      _ = _ := by
        rw [hnorm]
        simp only [smul_apply, smul_eq_mul]
        field_simp [S.iO.ne']
  let a := Q * S.scale ^ 2
  let h := ((zS.aRk S H).metric 0).c7 dQ z v v
  let l := ayB.c7 Psi z v v
  have hrel : (1 + delta)⁻¹ * l ≤ a * h ∧ a * h ≤ (1 + delta) * l := by
    have hh := bkK (Psi z) (hpoint z hz).1 (mfderiv (𝓡 3) (𝓡 3) Psi z v)
    rw [z8] at hh
    exact hh
  have jG : a * h / (1 + delta) ≤ l := by
    apply (div_le_iff₀ hdelta).mpr
    nlinarith only [hrel.2]
  have j4 : l ≤ (1 + delta) * (a * h) := by
    have hh := mul_le_mul_of_nonneg_left hrel.1 hdelta.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hdelta.ne', one_mul] using hh
  change (Ri * a) / (1 + delta) * h ≤ Ri * l ∧
    Ri * l ≤ (Ri * a) * (1 + delta) * h
  constructor
  · calc
      (Ri * a) / (1 + delta) * h = Ri * (a * h / (1 + delta)) := by ring
      _ ≤ Ri * l := mul_le_mul_of_nonneg_left jG hRi.le
  · calc
      Ri * l ≤ Ri * ((1 + delta) * (a * h)) :=
        mul_le_mul_of_nonneg_left j4 hRi.le
      _ = (Ri * a) * (1 + delta) * h := by ring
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
theorem vgC :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ {F : uO.{u}} {t epsilon : ℝ}
        (S : zS F t epsilon)
        (H : btv (C := F.slice t)
          (U := ak9 S) (J := bfO)
          (a7Y S) (zS.bqX S)),
        epsilon ≤ oB →
        ∀ (M : Type v) [Qb M]
          [Qc E3 M] [Qd (𝓡 3) ∞ M]
          (ayB : RiemannianMetric 3 M) (D : aO ayB)
          {R : ℝ}, R < 1 / 8 →
          ∀ (dQ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 (ak9 S) ∞),
            dQ.source = Metric.ball 0 R →
            dQ.target =
              ((zS.aRk S H).metric 0).ball
                (baF S) R →
          ∀ (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M (F.slice t).carrier ∞)
            (K : Set M),
            (∀ y ∈ S.carrier,
              |(S.dD y).2| ≤ 2 * epsilon⁻¹ / 3 →
                y ∈ e.target ∧ e.symm y ∈ K) →
          ∀ (Q Ri : ℝ), 0 < Q → 0 < Ri → Ri * (Q * S.scale ^ 2) ≤ 2 →
            (∀ x ∈ K, |F.scalar ⟨t, e x⟩ / Q - D.aF x| ≤ 1) →
            ∀ z ∈ Metric.ball 0 R,
              Ri / 4 - 1 ≤ D.aF (d8m S dQ e z) := by
  obtain ⟨oB, hpos, cQ, hratio⟩ :=
    iG.cIg.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro F t epsilon S H hepsilon M _ _ _ ayB D R hR dQ hsource htarget
    e K lP Q Ri hQ hRi jg hscalar z hz
  have b50 : epsilon ≤ (1 / 200 : ℝ) := hepsilon.trans cQ
  have kF : epsilon < 1 / 2 := b50.trans_lt (by norm_num)
  let N := bPt S kF
  let Psi := d8m S dQ e
  obtain ⟨_, hpoint, _, _, _, _⟩ :=
    loD S H b50 hR dQ hsource htarget e K lP
  have ach : F.scalar ⟨t, S.center⟩ ≤ 2 * F.scalar ⟨t, (dQ z).val⟩ :=
    hratio (F.slice t).carrier (F.metric t) (F.connection t) N hepsilon
      N.center (N.abQ N.aay)
      (dQ z).val (dQ z).property
  have hnormal : S.scale ^ 2 * F.scalar ⟨t, S.center⟩ = 1 :=
    iG.c0X N (F.connection t)
  have vgD : 0 < F.scalar ⟨t, (dQ z).val⟩ := by
    have hcenter : 0 < F.scalar ⟨t, S.center⟩ := S.aiy
    linarith
  have aiA := mul_le_mul_of_nonneg_left ach (sq_nonneg S.scale)
  rw [hnormal] at aiA
  let a := Q * S.scale ^ 2
  let b := F.scalar ⟨t, (dQ z).val⟩ / Q
  have hbpos : 0 < b := div_pos vgD hQ
  have hab : a * b = S.scale ^ 2 * F.scalar ⟨t, (dQ z).val⟩ := by
    dsimp only [a, b]
    field_simp [hQ.ne']
  have vgE : 1 ≤ 2 * (a * b) := by
    rw [hab]
    nlinarith only [aiA]
  change Ri * a ≤ 2 at jg
  have fO := mul_le_mul_of_nonneg_left vgE hRi.le
  have kJ := mul_le_mul_of_nonneg_right jg hbpos.le
  have hb : Ri / 4 ≤ b := by nlinarith only [fO, kJ]
  have zL := hscalar (Psi z) (hpoint z hz).1
  rw [(hpoint z hz).2] at zL
  change |b - D.aF (Psi z)| ≤ 1 at zL
  linarith only [hb, (abs_le.mp zL).2]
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
  (Q : ℝ) (hQ : 0 < Q)
include hQ
theorem zS.lov {tau s : ℝ}
    (ko : tau ≤ Q * S.scale ^ 2 / 4) (hs : s ∈ Icc (-tau) 0) :
    s / (Q * S.scale ^ 2) ∈ Ioc (-1 : ℝ) 0 := by
  have h := zS.jCS S Q hQ ko hs
  exact ⟨by linarith [h.1], h.2⟩
def zS.etp (tau : ℝ)
    (ko : tau ≤ Q * S.scale ^ 2 / 4) (s : ℝ) (hs : s ∈ Icc (-tau) 0) :
    ak9 S →
      (F.slice (t + (s / (Q * S.scale ^ 2)) / (S.scale⁻¹ ^ 2))).carrier :=
  fun x => S.alC.forward (s / (Q * S.scale ^ 2))
    (zS.lov S Q hQ ko hs) x.val
theorem zS.oS8 (tau : ℝ)
    (ko : tau ≤ Q * S.scale ^ 2 / 4) (s : ℝ) (hs : s ∈ Icc (-tau) 0) :
    Qt (𝓡 3) (𝓡 3) ∞
      (zS.etp S Q hQ tau ko s hs) :=
  (S.alC.aa6 _ _).comp_contMDiff contMDiff_subtype_val
    (fun x => x.property)
theorem zS.ifv
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4)
    (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : ak9 S)
    (v w : TangentSpace (𝓡 3) x) :
    let f := zS.etp S Q hQ tau ko s hs
    ((zS.bye S H Q hQ tau kB ko).metric s).inner
      x v w =
      Q * (F.metric (t + (s / (Q * S.scale ^ 2)) / (S.scale⁻¹ ^ 2))).inner
        (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  let f := zS.etp S Q hQ tau ko s hs
  let sigma := s / (Q * S.scale ^ 2)
  have hsig := zS.lov S Q hQ ko hs
  have hderiv (z : TangentSpace (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) f x z =
        mfderiv (𝓡 3) (𝓡 3) (S.alC.forward sigma hsig) x.val
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : ak9 S → (F.slice t).carrier) x z) := by
    exact mfderiv_comp_apply x
      ((S.alC.aa6 sigma hsig).contMDiffAt
        (S.rO.mem_nhds x.property) |>.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)) z
  change _ = Q * (F.metric _).inner (f x)
    (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)
  rw [zS.loJ,
    zS.oSW,
    zS.oSz S H _ hsig, hderiv, hderiv]
  unfold abI.abL
  dsimp only [f, zS.etp, sigma]
  field_simp [S.iO.ne']
theorem zS.vgi
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4)
    (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : ak9 S) :
    let f := zS.etp S Q hQ tau ko s hs
    ((zS.bye S H Q hQ tau kB ko).connection s).aF
      x = (F.connection (t + (s / (Q * S.scale ^ 2)) / (S.scale⁻¹ ^ 2))).aF
        (f x) / Q := by
  let f := zS.etp S Q hQ tau ko s hs
  let time := t + (s / (Q * S.scale ^ 2)) / (S.scale⁻¹ ^ 2)
  let D := (zS.bye S H Q hQ tau kB ko).connection s
  let DQ := M13.aol (F.connection time) Q hQ
  have d7 : ∀ y ∈ (univ : Set (ak9 S)),
      ∀ a b : TangentSpace (𝓡 3) y,
      ((zS.bye S H Q hQ tau kB ko).metric s).inner
          y a b = (M13.ado (F.metric time) Q hQ).inner
            (f y) (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b) := by
    intro y _ a b
    exact zS.ifv S H Q hQ tau kB ko
      s hs y a b
  have hi := D.av9 DQ isOpen_univ
    (zS.oS8 S Q hQ tau ko s hs).contMDiffOn
    d7 (mem_univ x)
  have hh := M13.bgV
    (F.metric time) (M13.ado (F.metric time) Q hQ)
    (Diffeomorph.refl (𝓡 3) (F.slice time).carrier ∞) Q hQ
    (M13.aNS (F.metric time) Q hQ) (F.connection time) DQ (f x)
  exact hi.trans hh
theorem zS.vgh
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4)
    (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : ak9 S)
    (v w y z : TangentSpace (𝓡 3) x) :
    let f := zS.etp S Q hQ tau ko s hs
    ((zS.bye S H Q hQ tau kB ko).connection s).jW
      x v w y z =
      Q * (F.connection (t + (s / (Q * S.scale ^ 2)) / (S.scale⁻¹ ^ 2))).jW (f x)
          (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)
          (mfderiv (𝓡 3) (𝓡 3) f x y) (mfderiv (𝓡 3) (𝓡 3) f x z) := by
  let f := zS.etp S Q hQ tau ko s hs
  let time := t + (s / (Q * S.scale ^ 2)) / (S.scale⁻¹ ^ 2)
  let D := (zS.bye S H Q hQ tau kB ko).connection s
  let DQ := M13.aol (F.connection time) Q hQ
  have d7 : ∀ a ∈ (univ : Set (ak9 S)),
      ∀ b c : TangentSpace (𝓡 3) a,
      ((zS.bye S H Q hQ tau kB ko).metric s).inner
          a b c = (M13.ado (F.metric time) Q hQ).inner
            (f a) (mfderiv (𝓡 3) (𝓡 3) f a b) (mfderiv (𝓡 3) (𝓡 3) f a c) := by
    intro a _ b c
    exact zS.ifv S H Q hQ tau kB ko
      s hs a b c
  have hi := D.bdj DQ isOpen_univ
    (zS.oS8 S Q hQ tau ko s hs).contMDiffOn
    d7 (mem_univ x) v w y z
  have hh := M13.d4j
    (F.metric time) (M13.ado (F.metric time) Q hQ)
    (Diffeomorph.refl (𝓡 3) (F.slice time).carrier ∞) Q
    (M13.aNS (F.metric time) Q hQ) (F.connection time) DQ (f x)
    (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)
    (mfderiv (𝓡 3) (𝓡 3) f x y) (mfderiv (𝓡 3) (𝓡 3) f x z)
  change DQ.jW (f x)
    (mfderiv (𝓡 3) (𝓡 3) id (f x) (mfderiv (𝓡 3) (𝓡 3) f x v))
    (mfderiv (𝓡 3) (𝓡 3) id (f x) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (mfderiv (𝓡 3) (𝓡 3) id (f x) (mfderiv (𝓡 3) (𝓡 3) f x y))
    (mfderiv (𝓡 3) (𝓡 3) id (f x) (mfderiv (𝓡 3) (𝓡 3) f x z)) = _ at hh
  simp only [mfderiv_id] at hh
  exact hi.trans hh
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
theorem oSU
    (axL : bvE.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
          ∃ B : ℕ → ℝ, (∀ m, 0 < B m) ∧
            ∀ (F : uO.{u}) (t : ℝ)
              (S : zS F t epsilon)
              (H : btv (C := F.slice t)
                (U := ak9 S) (J := bfO)
                (a7Y S) (zS.bqX S)),
              let G := zS.aRk S H
              (∀ s ∈ Icc (-(1 / 2 : ℝ)) 0, ∀ x : ak9 S,
                (G.connection s).iQ x ≤ K) ∧
              ∀ m : ℕ, ∀ s ∈ Icc (-(1 / 4 : ℝ)) 0,
                ∀ q ∈ (G.metric 0).ball (baF S) (epsilon⁻¹ / 16),
                  (G.connection s).aah m q ≤ B m := by
  classical
  obtain ⟨l8, aIk, ap3, K, hK, acn⟩ :=
    oSG.{u}
  refine ⟨l8, aIk, ap3, K, hK, ?_⟩
  intro epsilon hepsilon cQ
  choose B hB hderiv using
    fun m => oSV axL hepsilon hK m
  refine ⟨B, hB, ?_⟩
  intro F t S H
  let G := zS.aRk S H
  have hRm : ∀ s ∈ Icc (-(1 / 2 : ℝ)) 0, ∀ x : ak9 S,
      (G.connection s).iQ x ≤ K :=
    acn F t epsilon S H cQ
  refine ⟨hRm, ?_⟩
  have kF : epsilon < 1 / 2 :=
    lt_of_le_of_lt (cQ.trans ap3) (by norm_num)
  let N := zS.dRz S H kF
  intro m s hs q hq
  exact hderiv m (ak9 S) G N rfl rfl hRm s hs q hq
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
theorem vgk
    (axL : bvE.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
          ∃ B : ℕ → ℝ, (∀ m, 0 < B m) ∧
            ∀ (F : uO.{u}) (t : ℝ)
              (S : zS F t epsilon)
              (H : btv (C := F.slice t)
                (U := ak9 S) (J := bfO)
                (a7Y S) (zS.bqX S)),
              let G := zS.aRk S H
              (∀ s ∈ Icc (-(1 / 2 : ℝ)) 0, ∀ x : ak9 S,
                (G.connection s).iQ x ≤ K) ∧
              ∀ m : ℕ, ∀ q ∈ (G.metric 0).ball (baF S)
                (epsilon⁻¹ / 16), (G.connection 0).aah m q ≤ B m := by
  classical
  obtain ⟨l8, aIk, ap3, K, hK, acn⟩ :=
    oSG.{u}
  refine ⟨l8, aIk, ap3, K, hK, ?_⟩
  intro epsilon hepsilon cQ
  choose B hB hderiv using
    fun m => vgl axL hepsilon hK m
  refine ⟨B, hB, ?_⟩
  intro F t S H
  let G := zS.aRk S H
  have hRm : ∀ s ∈ Icc (-(1 / 2 : ℝ)) 0, ∀ x : ak9 S,
      (G.connection s).iQ x ≤ K :=
    acn F t epsilon S H cQ
  refine ⟨hRm, ?_⟩
  have kF : epsilon < 1 / 2 :=
    lt_of_le_of_lt (cQ.trans ap3) (by norm_num)
  let N := zS.dRz S H kF
  intro m q hq
  exact hderiv m (ak9 S) G N rfl rfl hRm q hq
end PoincareMT.nF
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
noncomputable def o0Z
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) : acB G T x := by
  let P (Z : G.Horizontal x) (s : ℝ) (hs : (Z, s) ∈ aXj G T x)
      (hpos : 0 < s) :=
    gAn ⟨hpos, (doE hpos).mp hs⟩
  let EP (Z : G.Horizontal x) (s : ℝ) (hs : (Z, s) ∈ aXj G T x)
      (hpos : 0 < s) :=
    Classical.choice (jGd (P Z s hs hpos).adZ)
  let Q (Z : G.Horizontal x) (s : ℝ) (hs : (Z, s) ∈ aXj G T x)
      (hpos : 0 < s) (W : G.Horizontal x) :=
    bTq jo j5 (P Z s hs hpos) W
  have hdiff (Z : G.Horizontal x) (s : ℝ) (hs : (Z, s) ∈ aXj G T x)
      (hpos : 0 < s) (W : G.Horizontal x) :
      ∃ hEq : (P Z s hs hpos).adZ.curve s = aNV G T x Z s,
        eQY G T x Z s W = hEq ▸ (Q Z s hs hpos W).field s := by
    have hsC : s ∈ nU 0 (s ^ 2) := by
      simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
        (show s ∈ Icc 0 s from ⟨hpos.le, le_rfl⟩)
    let hEq := (doD jo j5 (P Z s hs hpos) hsC).symm
    refine ⟨hEq, eq_of_heq ?_⟩
    exact (ijm jo j5 (P Z s hs hpos) W hsC).symm.trans
      (eqRec_heq hEq ((Q Z s hs hpos W).field s)).symm
  exact {
    a0H := hbase
    domain := aXj G T x
    cII := fQB hbase
    d8W := vG1 jo j5 hbase
    bkW := lwK
    gamma := aNV G T x
    bfQ := fiz
    dCi := o0X jo j5 hbase
    fPN := vG2 jo j5 hbase
    clock := fun _ _ hs => gAp hbase hs
    path := fun Z s hs hpos => (P Z s hs hpos).path
    cH8 := fun Z s hs hpos _ hr =>
      o0U jo j5 (P Z s hs hpos) hr
    jEE := EP
    ltM := fun Z s hs hpos =>
      lw1 j5 (P Z s hs hpos).adZ
        (P Z s hs hpos).extension (P Z s hs hpos).euler (EP Z s hs hpos)
    dnr := fun _ _ hpos => doE hpos
    gzA := fun _ _ _ _ A => o0U jo j5 A
    adZ := fun Z s hs hpos => (P Z s hs hpos).adZ
    c0O := fun Z s hs hpos => (P Z s hs hpos).extension
    da5 := fun Z s hs hpos => (P Z s hs hpos).euler
    eO0 := fun Z s hs hpos => (P Z s hs hpos).bSZ
    action := doF G T x
    bPp := fun Z s hs hpos => iji jo j5 hpos (P Z s hs hpos)
    ltN := fun Z s hs hpos hmin =>
      (iji jo j5 hpos (P Z s hs hpos)).trans
        (dol (P Z s hs hpos).path hmin)
    d8X := fun Z s hs hpos =>
      vGq jo j5 hpos (P Z s hs hpos)
    bmG := fun Z s => doF G T x Z s / (2 * s)
    c0M := fun _ _ _ _ => rfl
    fNx := fun Z s hs hpos hmin => by
      rw [aQx, Real.sqrt_sq hpos.le,
        iji jo j5 hpos (P Z s hs hpos),
        dol (P Z s hs hpos).path hmin]
    doj := fun Z s hs hpos => vGe (P Z s hs hpos)
    differential := fun Z s _ => eQY G T x Z s
    ltO := fun Z s _ =>
      dof G (aNV G T x) s Z
    vw3 := fun _ _ _ => rfl
    d8Y := fun _ _ hs W =>
      lwJ jo j5 hbase hs W
    vw4 := fun _ _ hs W => lwJ jo j5 hbase hs W
    vw5 := fun Z s hs hpos W => ⟨Q Z s hs hpos W, hdiff Z s hs hpos W⟩
    gzx := fun Z s hs hpos W => ⟨Q Z s hs hpos W,
      ijn jo j5 (P Z s hs hpos) W,
      ijl jo j5 (P Z s hs hpos) W⟩
    oXF := fun Z s hs hpos W _ hr V =>
      jF5 jo j5 (P Z s hs hpos) W hr V
    vw6 := hdiff
    vw7 := fun Z s hs hpos W =>
      ijn jo j5 (P Z s hs hpos) W
    vw8 := fun Z s hs hpos W =>
      ijl jo j5 (P Z s hs hpos) W
    bIZ := vGQ }
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem o01 {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} (hv : HEq v (0 : G.Horizontal r)) : v = 0 := by
  cases h
  exact eq_of_heq hv
theorem vGz
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z W : G.Horizontal x)
    {b c : ℝ} (hb : (Z, b) ∈ E.domain) (hc : c ∈ Ioo 0 b)
    {U : Set ℝ} (hU : IsOpen U) (hzero : 0 ∈ U)
    (akt : ∀ r ∈ U, (Z + r • W, b) ∈ E.domain)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) {V : Set G.Point} (hV : IsOpen V)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift V)
    (hright : ∀ q ∈ V, (G.jN.cylinder j).tol9 (lift q) = q)
    (hcenter : E.gamma Z c ∈ V)
    (apV : deriv (fun r : ℝ => (lift (E.gamma (Z + r • W) c)).2.val) 0 = 0)
    (aev : deriv (fun r : ℝ =>
      deriv (fun s => (lift (E.gamma (Z + r • W) s)).2.val) c) 0 = 0) :
    let Q := bTq jo j5
      (cIP E Z b hb (hc.1.trans hc.2)) W
    Q.field c = 0 ∧ bjg Q c = 0 := by
  let P := cIP E Z b hb (hc.1.trans hc.2)
  let Q := bTq jo j5 P W
  let γ := fun z : ℝ × ℝ => E.gamma (Z + z.1 • W) z.2
  have hγ : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ γ
      (U ×ˢ Icc 0 b) :=
    (o00 E Z W akt).comp
      (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn (fun _ hz => ⟨hz.2, hz.1⟩)
  have iJ : γ ⁻¹' V ∈ 𝓝[U ×ˢ Icc 0 b] (0, c) :=
    (hγ.continuousOn (0, c) ⟨hzero, hc.1.le, hc.2.le⟩).preimage_mem_nhdsWithin
      (hV.mem_nhds (by simpa only [γ, zero_smul, add_zero] using hcenter))
  obtain ⟨N, hN, dbS, hNU, l, r, h0l, hlc, hcr, hrb, hmap, htime⟩ :=
    iid hU hzero hc.1 hc.2.le iJ
  have o02 : c < r := lv8 hc.1.le hc.2 htime
  have hlr : l < r := hlc.trans o02
  have hcC : c ∈ Icc l r := ⟨hlc.le, hcr⟩
  have vHk : Icc l r ∈ 𝓝 c := Icc_mem_nhds hlc o02
  have hC : nU 0 (b ^ 2) = Icc 0 b := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq (hc.1.trans hc.2).le]
  have hsub : Icc l r ⊆ nU 0 (b ^ 2) := by
    rw [hC]
    exact Icc_subset_Icc h0l.le hrb
  let β := lift ∘ γ
  have hβ : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
      (N ×ˢ Icc l r) :=
    hlift.comp (hγ.mono (prod_mono hNU (Icc_subset_Icc h0l.le hrb))) hmap
  let q := fun z : ℝ × ℝ => (β (z.2, z.1)).2.val
  have hq : ContDiffOn ℝ ∞ q (Icc l r ×ˢ N) := by
    have hval : ContMDiff (𝓡 n) (𝓡 n) ∞
        (Subtype.val : G.jN.wA j → EuclideanSpace ℝ (Fin n)) :=
      contMDiff_subtype_val
    have h := hval.comp_contMDiffOn (fun z hz => (hβ z hz).snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have hswap : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (z.2, z.1)) (Icc l r ×ˢ N) :=
      (contDiff_snd.prodMk contDiff_fst).contDiffOn
    have hmem : MapsTo (fun z : ℝ × ℝ => (z.2, z.1)) (Icc l r ×ˢ N) (N ×ˢ Icc l r) :=
      fun _ hz => ⟨hz.2, hz.1⟩
    have hcomp := h.contDiffOn.comp hswap hmem
    exact hcomp
  let Y := fun s => fderiv ℝ (fun v => q (s, v)) 0 (1 : ℝ)
  have hY0 : Y c = 0 := fderiv_apply_one_eq_deriv.trans apV
  have hYd : derivWithin Y (Icc l r) c = 0 := by
    have h := (o0g hlr hN q hq hcC dbS (1 : ℝ)).derivWithin
      (uniqueDiffOn_Icc hlr c hcC)
    have hv : (fun v => derivWithin (fun s => q (s, v)) (Icc l r) c) =
        (fun v => deriv (fun s => q (s, v)) c) :=
      funext (fun _ => derivWithin_of_mem_nhds vHk)
    rw [hv, fderiv_apply_one_eq_deriv] at h
    exact h.trans aev
  have hβ0 : ContMDiffOn (𝓘(ℝ, ℝ)) (gI n) ∞ (fun s => β (0, s)) (Icc l r) :=
    hβ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hs => ⟨dbS, hs⟩)
  have dCy (s : ℝ) (hs : s ∈ Icc l r) :
      (G.jN.cylinder j).tol9 (β (0, s)) = P.adZ.curve s := by
    have h := hright _ (hmap (show (0, s) ∈ N ×ˢ Icc l r from ⟨dbS, hs⟩))
    have hbase := cmx E Z hb (hc.1.trans hc.2) (hsub hs)
    have aYT : γ (0, s) = P.adZ.curve s := by
      change E.gamma (Z + (0 : ℝ) • W) s = (E.adZ Z b hb (hc.1.trans hc.2)).curve s
      rw [zero_smul, add_zero]
      exact hbase.symm
    exact h.trans aYT
  have lB (s : ℝ) (hs : s ∈ Icc l r) : (β (0, s)).1.val = T - s ^ 2 :=
    ((G.jN.cylinder j).asE (β (0, s))).symm.trans
      ((congrArg G.e9.rW (dCy s hs)).trans
        (P.adZ.ay6 s (hsub hs)))
  have aaL (s : ℝ) (hs : s ∈ Icc l r) : HEq (Q.field s)
      ((G.jN.metric j).abS (β (0, s)).1 (β (0, s)).2 (Y s)) := by
    have o03 : (Z, s) ∈ E.domain :=
      (E.bIZ Z).out (E.bkW Z) hb ⟨h0l.le.trans hs.1, hs.2.trans hrb⟩
    have hp : ContMDiffOn (𝓘(ℝ, ℝ)) (gI n) ∞ (fun v => β (v, s)) N :=
      hβ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hv => ⟨hv, hs⟩)
    have hrec : (fun v : ℝ => E.gamma (Z + v • W) s) =ᶠ[𝓝 0]
        (fun v => (G.jN.cylinder j).tol9 (β (v, s))) := by
      filter_upwards [hN.mem_nhds dbS] with v hv
      exact (hright _ (hmap (show (v, s) ∈ N ×ˢ Icc l r from ⟨hv, hs⟩))).symm
    exact (iju jo j5 E Z W hb (hc.1.trans hc.2)
      (hsub hs) o03).trans (vHh E Z W o03 j
        (fun v => β (v, s))
        ((hp.contMDiffAt (hN.mem_nhds dbS)).mdifferentiableAt (by simp)) hrec)
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  let F := Classical.choice (cmy j v8)
  have hR := P.adZ.smooth.mono P.adZ.adn
  have arT := cRV Q.extension hsub
    (uniqueDiffOn_Icc hlr c hcC) ((hR c (hsub hcC)).mdifferentiableWithinAt (by simp))
  have fO := (heq_of_eq arT).trans
    (dR7 j v8 F T (β (0, c)).2 hβ0 dCy lB
      (bXg Q.extension hsub) Y aaL hcC (uniqueDiffOn_Icc hlr c hcC))
  have hvalue := aaL c hcC
  rw [hY0, map_zero] at hvalue
  rw [hY0, hYd, map_zero, zero_add, map_zero] at fO
  exact ⟨o01 (dCy c hcC).symm hvalue,
    o01 (dCy c hcC).symm fO⟩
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
private theorem bys : T2Space (G.Horizontal x) :=
  FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
attribute [local instance] bys
noncomputable def vGS (E : acB G T x) : ltI G T x E := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qk (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let b := (fh7 G x).choose
  let D := range (fun z : aFx G E => E.gamma z.1.1 z.1.2)
  have hsm : Qj (gI n) (𝓘(ℝ, G.Horizontal x × ℝ)) ∞
      (cua E) D := luq E
  refine {
    image := D
    image_eq := rfl
    injective := (vGT E).injOn
    vwF := ⟨D, eQw E, rfl⟩
    map_continuous := vGU E
    map_open := vGV E
    inverse := cua E
    auh := fun _ hq => (fP3 E hq).1
    vwG := fun _ hq => (fP3 E hq).2
    inverse_left := lwS E
    b6b := o0W E
    oXD := b
    vwH := ?_
    vwI := ?_
    vwJ := ?_
    vwK := vGW E
    vwL := fun z => ihY E z.property }
  · let A : (G.Horizontal x × ℝ) →L[ℝ] Qa ℝ (Fin n) :=
      b.bTr.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ ℝ)
    exact A.contMDiff.comp_contMDiffOn hsm
  · exact (ContinuousLinearMap.snd ℝ (G.Horizontal x) ℝ).contMDiff.comp_contMDiffOn hsm
  · intro z
    obtain ⟨H, hZ⟩ := eQx E z.property
    exact ⟨H, hZ, H.ltw z.1.1 hZ⟩
theorem vGX (E : acB G T x) :
    Nonempty (ltI G T x E) := ⟨vGS E⟩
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
theorem vFq (j5 : aaM.{u} n)
    (hc : c ∈ Ioo 0 b) {x y : G.Point} (m : zH G T 0 (b ^ 2) x y)
    (hmin : ajV m)
    (heq : EqOn (fun t => f (Real.sqrt t, 0)) m.curve (Icc 0 (b ^ 2)))
    (hleft : ∀ r ∈ U, f (0, r) = x) (hright : f (b, 0) = y)
    (ξ : ℝ → Qa ℝ (Fin n))
    (g : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hξ : Qv ℝ ∞ ξ 0)
    (hg : Qv ℝ ∞ g (lift (f (c, 0))).2.val)
    (hpos : ∀ v : Qa ℝ (Fin n), v ≠ 0 →
      0 < g (lift (f (c, 0))).2.val v v)
    (ha0 : deriv (fun r => (lift (f (c, r))).2.val) 0 = 0)
    (hprefix : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w : ℝ × Qa ℝ (Fin n),
      fderiv ℝ D.cue (r, (lift (f (c, r))).2.val) w =
        g (lift (f (c, r))).2.val (ξ r) w.2) : deriv ξ 0 = 0 := by
  let a := fun r => (lift (f (c, r))).2.val
  have hS := D.fQy j5 hc D.aCc
  have hP : Qv ℝ ∞ (fun r => g (a r) (ξ r)) 0 :=
    (hg.comp 0 D.av5).clm_apply hξ
  have hR : DifferentiableAt ℝ (fun r => g (a r) (ξ r) + fderiv ℝ D.cmC (a r)) 0 :=
    (hP.add ((hS.fderiv_right (m := ∞) (by simp)).comp 0 D.av5)).differentiableAt
      (by simp)
  have cZ0 := D.lwn j5 hc (fun r => g (a r) (ξ r)) hprefix
  have hR0 := Proofs.M09.lwz D.cost a
    (fun r => g (a r) (ξ r) + fderiv ℝ D.cmC (a r))
    (D.lww j5 hc) (D.lwx j5 hc m hmin heq hleft hright)
    D.av5 ha0 hR (cZ0.mono fun _ h => h.1)
      (cZ0.mono fun _ h => h.2)
  exact Proofs.M09.lwA a ξ g D.cmC
    D.av5 hξ hg hS hpos ha0 hR0
end PoincareMT.k6.cbk
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
private theorem iiN {q r : G.Point} (h : q = r) :
    (h ▸ (0 : G.Horizontal q) : G.Horizontal r) = 0 := by
  cases h
  rfl
theorem o0E
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z) (s : ℝ) :
    (bTq jo j5 P 0).field s = 0 := by
  change fiA jo j5 P 0 s = 0
  unfold fiA
  split_ifs with hs
  · rw [map_zero]
    exact iiN _
  · rfl
theorem o0F
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z) {s : ℝ}
    (hs : s ∈ nU 0 τ) :
    bjg (bTq jo j5 P 0) s = 0 :=
  vDl
    (bTq jo j5 P 0).extension
    (fun r _ => o0E jo j5 P r) hs
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt P.path.akW P.path.ad4) s hs)
    (((P.adZ.smooth.mono P.adZ.adn) s hs).mdifferentiableWithinAt
      (by simp))
theorem vGk
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z) (W : G.Horizontal x) {c : ℝ}
    (hc : c ∈ nU 0 τ)
    (aaL : (bTq jo j5 P W).field c = 0)
    (hderiv : bjg (bTq jo j5 P W) c = 0) :
    W = 0 := by
  let Q := bTq jo j5 P W
  let Q₀ := bTq jo j5 P 0
  have hQ := jFJ Q
    (fun _ hs => jF5 jo j5 P W hs)
  have hQ₀ := jFJ Q₀
    (fun _ hs => jF5 jo j5 P 0 hs)
  have hzero : (0 : ℝ) ∈ nU 0 τ :=
    ⟨by simp, Real.sqrt_nonneg _⟩
  have zW := vDu P.adZ jo j5 hQ hQ₀ hc
    (Prod.ext (aaL.trans (o0E jo j5 P c).symm)
      (hderiv.trans (o0F jo j5 P hc).symm))
    0 hzero
  have hD : bjg Q 0 = 0 :=
    (congrArg Prod.snd zW).trans
      (o0F jo j5 P hzero)
  obtain ⟨hbase, hW⟩ := ijl jo j5 P W
  change hbase ▸ bjg Q 0 = (2 : ℝ) • W at hW
  rw [hD, iiN] at hW
  exact (smul_eq_zero.mp hW.symm).resolve_left (by norm_num)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vFp
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : acB G T x) (Z W : G.Horizontal x)
    {b c : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (akt : ∀ r ∈ U, (Z + r • W, b) ∈ E.domain) (hc : c ∈ Ioo 0 b)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j)
    (D : cbk (fun z : ℝ × ℝ => E.gamma (Z + z.2 • W) z.1)
      U T 0 b c 0 j lift)
    {V : Set G.Point} (hV : IsOpen V)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift V)
    (hright : ∀ q ∈ V, (G.jN.cylinder j).tol9 (lift q) = q)
    (hcenter : E.gamma Z c ∈ V) :
    let f := fun z : ℝ × ℝ => E.gamma (Z + z.2 • W) z.1
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ d : ℝ × EuclideanSpace ℝ (Fin n),
      fderiv ℝ D.cue (r, (lift (f (c, r))).2.val) d =
        ((G.jN.metric j).metric (lift (f (c, 0))).1.val).inner
          (lift (f (c, r))).2 (deriv (fun s => (lift (f (s, r))).2.val) c) d.2 := by
  let f := fun z : ℝ × ℝ => E.gamma (Z + z.2 • W) z.1
  have hzero : (0 : ℝ) ∈ U := D.gz7 _ D.aCc
  have hFc : ContMDiffAt (𝓘(ℝ, ℝ)) (gI n) ∞ (fun r => f (c, r)) 0 := by
    have h := (jF0 E Z W hU akt hc hzero).comp 0
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h
  have iJ : ∀ᶠ r in 𝓝 (0 : ℝ), f (c, r) ∈ V :=
    hFc.continuousAt.preimage_mem_nhds (hV.mem_nhds (by
      simpa only [f, zero_smul, add_zero] using hcenter))
  filter_upwards [D.o0r, iJ] with r hr hrV
  have hrU : r ∈ U := D.gz7 _ hr
  have jF1 : (Z + r • W, c) ∈ E.domain :=
    (E.bIZ _).out (E.bkW _) (akt r hrU) ⟨hc.1.le, hc.2.le⟩
  let R := E.adZ (Z + r • W) c jF1 hc.1
  have hC : nU 0 (c ^ 2) = Icc 0 c := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hc.1.le]
  have hbase : EqOn R.curve (fun s => f (s, r)) (nU 0 (c ^ 2)) :=
    fun _ hs => cmx E (Z + r • W) jF1 hc.1 hs
  have hsc : c ∈ nU 0 (c ^ 2) := hC.symm ▸ ⟨hc.1.le, le_rfl⟩
  have hF := jF0 E Z W hU akt hc hrU
  have hα : MDifferentiableAt (𝓘(ℝ, ℝ)) (gI n) (fun s => f (s, r)) c := by
    have h := hF.comp c (contMDiffAt_id.prodMk contMDiffAt_const)
    exact h.mdifferentiableAt (by simp)
  have hrec : (fun s => f (s, r)) =ᶠ[𝓝 c]
      (fun s => (G.jN.cylinder j).tol9 (lift (f (s, r)))) := by
    filter_upwards [hα.continuousAt.preimage_mem_nhds (hV.mem_nhds hrV)] with s hs
    exact (hright _ hs).symm
  have abx := vFs R (fun s => f (s, r)) hbase hsc hα j lift
    (((hlift _ hrV).contMDiffAt (hV.mem_nhds hrV)).mdifferentiableAt (by simp)) hrec
  obtain ⟨hy, hmark⟩ := D.marked _ hr
  have dlS := D.recovery _ hr c ⟨hc.1.le, hc.2.le⟩
  have htime : (lift (f (c, r))).1 = (lift (f (c, 0))).1 := by
    have hpoint : (G.jN.cylinder j).tol9 (lift (f (c, r))) =
        (G.jN.cylinder j).tol9
          ((lift (f (c, 0))).1, (lift (f (c, r))).2) :=
      (hright _ hrV).trans (dlS.symm.trans hmark)
    have hpair := (G.jN.cylinder j).embedding.injective hpoint
    have ht := congrArg Prod.fst hpair
    exact ht
  rw [htime] at abx
  intro d
  exact D.vFt v8 j5 hc R
    (E.c0O (Z + r • W) c jF1 hc.1)
    (E.da5 (Z + r • W) c jF1 hc.1) r hr
    (fun s hs => (hbase (hC.symm ▸ hs)).symm)
    (fun v _ => E.bfQ (Z + v • W)) _ abx d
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
  (R : agU G p)
private theorem vK5 {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} (hv : HEq (0 : G.Horizontal r) v) : v = 0 := by
  cases h
  exact (eq_of_heq hv).symm
theorem o2u
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (b : G.jN.index)
    (F : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    {d : ℝ} (hd : 0 < d) (hsub : Icc 0 d ⊆ nU 0 τ)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qj (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc 0 d))
    (hrec : ∀ r ∈ Icc 0 d, (G.jN.cylinder b).tol9 (β r) = R.curve r)
    (lB : ∀ r ∈ Icc 0 d, (β r).1.val = T - r ^ 2)
    (Q : cbg G R.curve (nU 0 τ))
    (hzero : Q.field 0 = 0) (f : ℝ → Qa ℝ (Fin n))
    (hf : Qi ℝ ∞ f (Icc 0 d))
    (aaL : ∀ r ∈ Icc 0 d, HEq (Q.field r)
      ((G.jN.metric b).abS (β r).1 (β r).2 (f r))) :
    ∃ v : Qa ℝ (Fin n),
      HEq (bjg Q 0)
        ((G.jN.metric b).abS (β 0).1 (β 0).2 v) ∧
      Tendsto (fun r : ℝ => r⁻¹ • f r) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have faP := aaL 0 h0
  rw [hzero] at faP
  have hf0 : f 0 = 0 := by
    apply ((G.jN.metric b).abS (β 0).1 (β 0).2).injective
    rw [map_zero]
    exact vK5 (hrec 0 h0) faP
  have hR := R.smooth.mono R.adn
  have arT := cRV Q.extension hsub
    (uniqueDiffOn_Icc hd 0 h0) ((hR 0 (hsub h0)).mdifferentiableWithinAt (by simp))
  have hderiv := (heq_of_eq arT).trans
    (dR7 b v8 F T (β 0).2
      hβ hrec lB (bXg Q.extension hsub) f aaL h0
      (uniqueDiffOn_Icc hd 0 h0))
  rw [hf0, map_zero, add_zero] at hderiv
  refine ⟨derivWithin f (Icc 0 d) 0, hderiv, ?_⟩
  have h := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hf 0 h0).differentiableWithinAt (by simp)).hasDerivWithinAt
  rw [Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT hd] at h
  change Tendsto (fun r : ℝ => slope f 0 r) (𝓝[>] (0 : ℝ))
    (𝓝 (derivWithin f (Icc 0 d) 0)) at h
  simpa only [slope_def_module, hf0, sub_zero] using h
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
  [Qc (Qa ℝ (Fin n)) C] [Qd (𝓡 n) ∞ C]
  [T3Space C] [Qe C] [SecondCountableTopology C]
  [Qh C] [Qn C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {iE : ℝ}
  (t₀ : (G.oZ.interval K).Point) (c₀ : C)
  (D : ctB G C K e g F t₀.val iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
  (bPC : d8V G)
include D v8 bPC
theorem vJ6
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    {τ : ℝ} (H : alT G t₀.val τ (e.tol9 (t₀, c₀)) E)
    (A : alj F t₀.val iE c₀)
    (q : (G.slices (t₀.val - τ)).Point) (hq : q.val ∈ range e.tol9)
    (hreg : (D.point_map q.val, τ) ∈ A.cBb) :
    q ∈ H.ahe '' H.carrier := by
  let W := (A.aJi.symm (D.point_map q.val, τ)).1
  have htime := A.fQO (D.point_map q.val, τ) hreg
  have hsource := A.aJi.map_target hreg
  have o2d : (W, τ) ∈ A.toapa.ahS := by
    rw [A.cuh] at hsource
    change ((A.aJi.symm (D.point_map q.val, τ)).1,
      (A.aJi.symm (D.point_map q.val, τ)).2) ∈
        A.toapa.ahS at hsource
    simpa only [W, htime] using hsource
  have ao4 : A.gamma W τ = D.point_map q.val := by
    have h := congrArg Prod.fst ((A.cgM
      (A.aJi.symm (D.point_map q.val, τ))).symm.trans
        (A.aJi.right_inv hreg))
    simpa only [W, htime] using h
  have aBd := vJN t₀ c₀ D v8 bPC E A W o2d
  have hZH := (H.bAB (g.abS t₀ c₀ W)).mpr aBd
  have aeF := o14 t₀ c₀ D v8 bPC E
    A.toapa W o2d.1
  refine ⟨g.abS t₀ c₀ W, hZH, ?_⟩
  apply Subtype.ext
  rw [H.bPn _ hZH, H.cgc _ hZH]
  apply o2b D aeF.2.1 hq
  · have lB : G.e9.rW
        (E.gamma (g.abS t₀ c₀ W) (Real.sqrt τ)) = t₀.val - τ := by
      simpa only [Real.sq_sqrt H.ai5.le] using E.clock _ _ aeF.1.1
    exact lB.trans q.property.symm
  · exact aeF.2.2.trans ao4
theorem vJ7
    (akk : aKl F t₀.val iE)
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    {τ : ℝ} (H : alT G t₀.val τ (e.tol9 (t₀, c₀)) E)
    (hmax : τ < iE) (Z : G.Horizontal (e.tol9 (t₀, c₀))) (hZ : Z ∈ H.carrier)
    (p : zH G t₀.val 0 τ (e.tol9 (t₀, c₀)) (H.av4 Z))
    (hp : ajV p)
    (hc : ∀ s ∈ Icc 0 τ, p.curve s ∈ range e.tol9) :
    ∃ r : aZQ F t₀.val iE c₀ (D.point_map (H.av4 Z)) τ,
      r.path.curve = (D.bqN 0 τ _ _ p hc).curve := by
  obtain ⟨A⟩ := akk.euq c₀
  have aBd := (H.bAB Z).mp hZ
  have hreg := vJO t₀ c₀ D v8 bPC E A
    H.ai5 hmax Z aBd
  let W := (g.abS t₀ c₀).symm Z
  have hsource : (W, τ) ∈ A.aJi.source := by rw [A.cuh]; exact hreg
  have htarget := A.aJi.map_source hsource
  have aeF := o16 t₀ c₀ D v8 bPC E A
    H.ai5 hmax Z (eQy E aBd)
  have hpoint : A.gamma W τ = D.point_map (H.av4 Z) := by
    rw [H.cgc Z hZ]
    exact aeF.2.2.symm
  rw [A.cgM, hpoint] at htarget
  let r := A.cBc (D.point_map (H.av4 Z), τ) htarget
  let q := D.bqN 0 τ _ _ p hc
  have aKC := (gAH D v8 hmax.le
    (mem_range_self _) p hc).mp hp
  have ijU : q.curve 0 = c₀ :=
    (D.esP 0 τ _ _ p hc).trans (D.cIc t₀ c₀)
  have eLv : q.curve τ = D.point_map (H.av4 Z) := D.dRb 0 τ _ _ p hc
  have heq := (r.ijV q ijU eLv aKC).symm
  exact ⟨vJ8 r q heq, rfl⟩
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set TopologicalSpace PoincareMT
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem wsl (g : RiemannianMetric n M)
    (D : aO g) (c : ℝ) (hc : 0 < c) (f : M → ℝ) (x : M) :
    (asA g D c hc).gradient (fun y => c * f y) x =
      D.gradient f x := by
  apply ((ac3 g c hc).akx x).injective
  ext v
  rw [(asA g D c hc).aha, bsq,
    a0l, D.aha]
theorem wsm (g : RiemannianMetric n M)
    (D : aO g) (c : ℝ) (hc : 0 < c) (f : M → ℝ) (x : M)
    (v w : Qm (𝓡 n) x) :
    (asA g D c hc).k8 f x v w = D.k8 f x v w := rfl
end PoincareMT
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} (mK : ap7 p)
def pjB (c : ℝ≥0) (hc : 0 < c) :
    AsymptoticCone p mK ≃ₜ AsymptoticCone p mK where
  toFun := aGL mK c
  invFun := aGL mK c⁻¹
  left_inv a := by rw [dTA, inv_mul_cancel₀ hc.ne', c2g]
  right_inv a := by rw [dTA, mul_inv_cancel₀ hc.ne', c2g]
  continuous_toFun := (gDQ mK).comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun := (gDQ mK).comp
    (continuous_const.prodMk continuous_id)
@[simp] theorem ae60 (c : ℝ≥0) (hc : 0 < c)
    (a : AsymptoticCone p mK) :
    pjB mK c hc a =
      aGL mK c a := rfl
namespace ar7
variable {mK} {n : ℕ}
def dilate (d : ar7 mK n) (c : ℝ≥0) (hc : 0 < c) :
    ar7 mK n where
  metric := ac3 d.metric ((c : ℝ) ^ 2) (by positivity)
  connection := asA d.metric d.connection ((c : ℝ) ^ 2) (by positivity)
  potential := fun x => (c : ℝ) ^ 2 * d.potential x
  smooth := contMDiff_const.mul d.smooth
  ajB := d.ajB.transHomeomorph (pjB mK c hc)
  positive x hx := mul_pos (by positivity) (d.positive x hx)
  k8 x hx v w := by
    rw [wsm, d.connection.ceg, d.k8 x hx,
      a0l]
  fTK x hx := by
    simp only [aO.aiZ, wsl, a0l]
    change (c : ℝ) ^ 2 * d.connection.aiZ d.potential x = _
    rw [d.fTK x hx]
    ring
  flat x hx := by
    have hzero (u v w z : avh n) : d.connection.jW x u v w z = 0 := by
      have h := d.connection.jf7 x u v w z
      rw [d.flat x hx] at h
      apply abs_eq_zero.mp
      exact le_antisymm (by simpa only [zero_mul] using h) (abs_nonneg _)
    simp only [aO.iQ, c7x, hzero,
      mul_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero]
  radial x hx := by
    change (alk mK
      (aGL mK c (d.ajB x)) : ℝ) ^ 2 / 2 = _
    rw [eaC, NNReal.coe_mul, mul_pow, ← d.radial x hx]
    ring
  distance x hx y hy := by
    change dist (aGL mK c (d.ajB x))
      (aGL mK c (d.ajB y)) = _
    rw [pjC, d.distance x hx y hy, beT,
      Real.sqrt_sq c.coe_nonneg, ENNReal.toReal_mul, ENNReal.toReal_ofReal c.coe_nonneg]
@[simp] theorem ae61 (d : ar7 mK n)
    (c : ℝ≥0) (hc : 0 < c) : (d.dilate c hc).ajB.source = d.ajB.source := rfl
theorem fTM (d : ar7 mK n)
    (c : ℝ≥0) (hc : 0 < c) (x : avh n) :
    (d.dilate c hc).ajB x = aGL mK c (d.ajB x) := rfl
theorem lH9 (d : ar7 mK n)
    (c : ℝ≥0) (hc : 0 < c) (x v w : avh n) :
    (d.dilate c hc).metric.inner x v w = (c : ℝ) ^ 2 * d.metric.inner x v w := rfl
theorem pjo
    (d e : ar7 mK n) (c : ℝ≥0) (hc : 0 < c) :
    let T := (d.dilate c hc).ajB.trans e.ajB.symm
    ContMDiffOn (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ T T.source ∧
      ContMDiffOn (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ T.symm T.target ∧
      ∀ x ∈ T.source, ∀ v w : avh n,
        e.metric.inner (T x)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x v)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x w) =
            (c : ℝ) ^ 2 * d.metric.inner x v w := by
  exact (d.dilate c hc).metric.ipd e.metric _
    ((d.dilate c hc).metric.gDS e.metric
      (d.dilate c hc).ajB e.ajB (d.dilate c hc).distance e.distance)
end ar7
theorem lIi {n : ℕ}
    (hcover : ∀ z : at4 p mK,
      ∃ (d : ar7 mK n) (x : d.Level),
        (d.aRo x).1 = z)
    (a : aLt p mK) :
    ∃ (d : ar7 mK n) (x : avh n),
      x ∈ d.ajB.source ∧
      (d.dilate (alk mK a.1) a.property).ajB x = a.1 ∧
      a.1 ∈ (d.dilate (alk mK a.1) a.property).ajB.target := by
  obtain ⟨d, z, hz⟩ := hcover (fkI mK a)
  let x : avh n := z.1.1
  have hx : x ∈ d.ajB.source := z.1.2
  have hunit : d.ajB x = (fkI mK a).1 :=
    congrArg Subtype.val hz
  have hvalue : (d.dilate (alk mK a.1) a.property).ajB x = a.1 := by
    rw [d.fTM, hunit]
    change aGL mK (alk mK a.1)
      (aGL mK (alk mK a.1)⁻¹ a.1) = a.1
    rw [dTA, mul_inv_cancel₀ a.property.ne', c2g]
  have htarget :=
    (d.dilate (alk mK a.1) a.property).ajB.map_source hx
  rw [hvalue] at htarget
  exact ⟨d, x, hx, hvalue, htarget⟩
end Poincare.air.alU
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter TopologicalSpace PoincareMT Manifold IsManifold
open scoped Manifold ContDiff Topology
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} (mK : ap7 p) (n : ℕ)
  (hcover : ∀ x : at4 p mK,
    ∃ (d : ar7 mK n) (z : d.Level),
      (d.aRo z).1 = x)
theorem a4t :
    letI := aZX mK n hcover
    IsManifold (𝓡 n) ∞ (at4 p mK) := by
  let := aZX mK n hcover
  apply isManifold_of_contDiffOn (𝓡 n) ∞ (at4 p mK)
  intro e e' he he'
  obtain ⟨d, z, rfl⟩ := he
  obtain ⟨d', z', rfl⟩ := he'
  simpa using d.wso d' z z'
theorem ar7.gDR
    (d : ar7 mK n) :
    letI := aZX mK n hcover
    letI := a4t mK n hcover
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fun z : d.Level => (d.aRo z).1) := by
  let := aZX mK n hcover
  let := a4t mK n hcover
  intro z
  let a := chartAt (EuclideanSpace ℝ (Fin n)) z
  let c := d.chart z
  have hc : c ∈ maximalAtlas (𝓡 n) ∞ (at4 p mK) :=
    subset_maximalAtlas ⟨d, z, rfl⟩
  let e := a.trans c.symm
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      (contMDiffOn_chart.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
  have hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target :=
    contMDiffOn_chart_symm.comp
      ((contMDiffOn_of_mem_maximalAtlas hc).mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
  let D : PartialDiffeomorph (𝓡 n) (𝓡 n) d.Level
      (at4 p mK) ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hei }
  have hz : z ∈ e.source := by
    refine ⟨_root_.mem_chart_source _ z, ?_⟩
    change a z ∈ ((a.symm.trans (d.cm3 z))).source
    refine ⟨mem_chart_target _ z, ?_⟩
    simp only [d.wsp, preimage_univ, mem_univ]
  refine ⟨D, hz, ?_⟩
  intro x hx
  change (d.aRo x).1 = (d.aRo (a.symm (a x))).1
  rw [a.left_inv hx.1]
end Poincare.air.alU
end
end
section
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wwL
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
    ∃ η : ℕ → awm p,
      DenseRange (fun j => byF hc (η j)) ∧
      DenseRange (fun j => evH hc (byF hc (η j))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ L : ℝ, L₀ ≤ L → ∀ x : M, ((F.metric t₀).edist p x).toReal = L →
          ∃ j ≤ N, ((F.metric t₀).edist x (ai6 (η j) L)).toReal / L < ε) ∧
      let q := fun j k : ℕ => ai6 (η j) ((k : ℝ) + 1)
      let Q := fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2
      let hQ : ∀ k, 0 < Q k := fun k => by dsimp [Q]; positivity
      (∀ j k, (((F.aCg (Q k) (hQ k) t₀ ht₀).metric 0).edist p (q j k)).toReal = 1) ∧
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ Φ : ℕ → ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
      (∀ k j, (Φ k j).source = Metric.ball 0 S ∧
        (Φ k j).target = ((G k).metric 0).ball (q j (σ k)) S ∧ Φ k j 0 = q j (σ k) ∧
        ∀ x ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q j (σ k)) (Φ k j x) = ENNReal.ofReal ‖x‖) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < S → ∃ N : ℕ, ∀ᶠ k in atTop,
        ∀ x : M, (((G k).metric 0).edist p x).toReal = 1 →
          ∃ j ≤ N, ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
            Φ k j y = x) ∧
      ∃ (g : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : ∀ j, aO (g j)) (r : ℝ), ∃ hr : 0 < r,
        2 * r < S / 4 ∧
        (∀ k j, ∀ x ∈ Metric.closedBall 0 (2 * r), ∀ v,
          (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ((G k).metric 0).c7 (Φ k j) x v v ∧
          ((G k).metric 0).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
        (∀ j v w, (g j).inner 0 v w = inner ℝ v w) ∧
        (∀ j (x v : EuclideanSpace ℝ (Fin n)), ‖v‖ / 2 ≤ (g j).cV x v ∧
          (g j).cV x v ≤ 3 * ‖v‖ / 2) ∧
        (∀ j x v, (g j).inner x x v = inner ℝ x v) ∧
        (∀ j m C, IsCompact C → C ⊆ Metric.closedBall 0 r → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k j)))
          (iteratedFDeriv ℝ m (g j).jd) atTop C) ∧
        (∀ j x, x ∈ Metric.closedBall 0 r → (D j).iQ x = 0) ∧
        (∀ j, TendstoUniformlyOn
          (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
            (((G k).metric 0).edist (Φ k j z.1) (Φ k j z.2)).toReal)
          (fun z => ((g j).edist z.1 z.2).toReal) atTop
          (Metric.closedBall 0 (r / 20) ×ˢ Metric.closedBall 0 (r / 20))) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ρ < S / 2 ∧ ∀ j m,
          TendstoUniformlyOn
            (fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) => iteratedFDeriv ℝ m
              (((G k).metric z.1).c7 (Φ k j)) z.2)
            (fun z => iteratedFDeriv ℝ m (g j).jd z.2) atTop
            (Icc (-1) 0 ×ˢ Metric.closedBall 0 ρ)) ∧
        let X := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 20)
        letI : Nonempty X := ⟨⟨0, Metric.mem_ball_self (by positivity)⟩⟩
        ∃ d : ℕ → ℕ → C(X × X, ℝ),
          (∀ i j, TendstoLocallyUniformly
            (fun k (z : X × X) => (((G k).metric 0).edist (Φ k i z.1) (Φ k j z.2)).toReal)
            (d i j) atTop) ∧
          (∀ i (x y : X), d i i (x, y) = ((g i).edist x y).toReal) ∧
          ∃ T : ℕ → ℕ → OpenPartialHomeomorph X X,
            (∀ i j (x y : X), x ∈ (T i j).source ∧ T i j x = y ↔ d i j (x, y) = 0) ∧
            (∀ i, (T i i).source = univ) ∧ (∀ i x, T i i x = x) ∧
            (∀ i j l x, x ∈ (T i j).source → T i j x ∈ (T j l).source →
              x ∈ (T i l).source ∧ T j l (T i j x) = T i l x) ∧
            (∀ i j, IsClosed {z : X × X | z.1 ∈ (T i j).source ∧ T i j z.1 = z.2}) ∧
            (∀ i j x, x ∈ (T i j).source →
              Tendsto (fun k => Function.invFun (fun z : X => Φ k j z) (Φ k i x))
                atTop (𝓝 (T i j x))) ∧
            (∀ i j (x y : X), x ∈ (T i j).source → y ∈ (T i j).source →
              ((g i).edist x y).toReal = ((g j).edist (T i j x) (T i j y)).toReal) ∧
            ∃ e : ∀ j, RiemannianMetric.aWB (g j) (r / 40) → AsymptoticCone p hc,
              (by exact
                (∀ j, Isometry (e j)) ∧
                (∀ i j x y, dist (e i x) (e j y) = d i j
                  (⟨x.val, Metric.closedBall_subset_ball (by linarith : r / 40 < r / 20) x.property⟩,
                   ⟨y.val, Metric.closedBall_subset_ball (by linarith : r / 40 < r / 20) y.property⟩)) ∧
                (∀ j, e j ⟨0, Metric.mem_closedBall_self (by positivity)⟩ =
                  aZY hc (1, η j)) ∧
                (∀ j, Metric.ball (aZY hc (1, η j)) (r / 40) ⊆ range (e j)) ∧
                (∀ j, TendstoUniformly
                  (fun k (x : RiemannianMetric.aWB (g j) (r / 40)) =>
                    (((G k).metric 0).edist p (Φ k j x.val)).toReal)
                  (fun x => (alk hc (e j x) : ℝ)) atTop)) := by
  classical
  let := (F.metric t₀).toMetricSpace
  let hsec : (F.connection t₀).ahW := fun x v w =>
    (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  obtain ⟨η, hdense, lIY, evJ⟩ :=
    (F.metric t₀).wui
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p
  refine ⟨η, hdense, lIY, evJ, ?_⟩
  let q := fun j k : ℕ => ai6 (η j) ((k : ℝ) + 1)
  let Q := fun k : ℕ => ((k : ℝ) + 1)⁻¹ ^ 2
  have hQ : ∀ k, 0 < Q k := fun k => by dsimp [Q]; positivity
  have hQzero : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q, one_div, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0)).pow 2
  have yT (k : ℕ) : Real.sqrt (Q k) = ((k : ℝ) + 1)⁻¹ :=
    Real.sqrt_sq (by positivity)
  have ads (j k : ℕ) : ((F.metric t₀).edist p (q j k)).toReal = (k : ℝ) + 1 := by
    change dist p (ai6 (η j) ((k : ℝ) + 1)) = (k : ℝ) + 1
    simpa only [b6D, zero_sub, abs_neg,
      abs_of_pos (by positivity : 0 < (k : ℝ) + 1)] using
        cm4           (η j) (s := 0) (t := (k : ℝ) + 1) (by norm_num) (by positivity)
  have hcenter (j k : ℕ) :
      (((F.aCg (Q k) (hQ k) t₀ ht₀).metric 0).edist p (q j k)).toReal = 1 := by
    rw [evB, yT, ads,
      inv_mul_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)]
  refine ⟨hcenter, ?_⟩
  obtain ⟨S, hS, cAS, σ, hσ, Φ, abp, hrest⟩ :=
    F.wuQ hC hcomplete yZ
      hK hbound hκ ark hn t₀ ht₀ p hzero Q hQ hQzero q
      (fun j k => by rw [hcenter]; norm_num)
      (fun j => ⟨1, fun k => (hcenter j k).le⟩)
  have g6u : ∀ ρ : ℝ, 0 < ρ → ρ < S → ∃ N : ℕ, ∀ᶠ k in atTop,
      ∀ x : M,
        (((F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀).metric 0).edist p x).toReal = 1 →
        ∃ j ≤ N, ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, Φ k j y = x := by
    intro ρ hρ hρS
    obtain ⟨N, L₀, _, d6k⟩ := evJ ρ hρ
    have jg (k : ℕ) (x y : M) :
      (((F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀).metric 0).edist x y).toReal =
        ((F.metric t₀).edist x y).toReal / ((σ k : ℝ) + 1) := by
      rw [evB, yT, div_eq_mul_inv, mul_comm]
    have hL : Tendsto (fun k : ℕ => (σ k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => by dsimp only [Function.comp_def]; linarith)
        (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop)
    refine ⟨N, ?_⟩
    filter_upwards [hL.eventually_ge_atTop L₀] with k hk x hx
    have hxL : ((F.metric t₀).edist p x).toReal = (σ k : ℝ) + 1 := by
      rw [jg] at hx
      exact (div_eq_one_iff_eq (by positivity : (σ k : ℝ) + 1 ≠ 0)).mp hx
    obtain ⟨j, hj, iJ⟩ := d6k ((σ k : ℝ) + 1) hk x hxL
    have bpW : ((F.metric t₀).edist (q j (σ k)) x).toReal / ((σ k : ℝ) + 1) < ρ := by
      change dist (q j (σ k)) x / ((σ k : ℝ) + 1) < ρ
      rw [dist_comm]
      exact iJ
    have apn : x ∈ ((F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀).metric 0).ball
        (q j (σ k)) ρ := by
      apply (ENNReal.lt_ofReal_iff_toReal_lt
        (((F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀).metric 0).edist_ne_top _ _)).mpr
      rw [jg]
      exact bpW
    obtain ⟨y, hy, hxy⟩ :=
      ((F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀).metric 0).pkL
        (Φ k j) (q j (σ k)) hρ hρS (abp k j).1 (abp k j).2.1
        (abp k j).2.2.2 apn
    exact ⟨j, hj, y, hy, hxy⟩
  obtain ⟨g, D, r, hr, hrS, aBS, lIJ, ahv, afr, qO, hflat,
    hdist, aEm, d, hd, hdiag, T, c9z, lIG, hself, lIH, hclosed,
    aNA, d7⟩ := hrest
  let X := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 20)
  let repr : EuclideanSpace ℝ (Fin n) → X := fun x =>
    if hx : x ∈ X then ⟨x, hx⟩ else ⟨0, Metric.mem_ball_self (by positivity)⟩
  let δ := fun i j x y => d i j (repr x, repr y)
  have azW (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall 0 (r / 40)) :
      repr x = ⟨x, Metric.closedBall_subset_ball (by linarith : r / 40 < r / 20) hx⟩ := by
    dsimp only [repr]
    rw [dif_pos (Metric.closedBall_subset_ball (by linarith : r / 40 < r / 20) hx)]
  have hL (k : ℕ) : 1 / Real.sqrt (Q (σ k)) = (σ k : ℝ) + 1 := by
    rw [yT, one_div, inv_inv]
  obtain ⟨τ, hτ, e, he, lIZ, bEB, eS0, wwR⟩ :=
    (F.metric t₀).wwS
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p (fun k => Q (σ k)) (fun k => hQ (σ k))
      (hQzero.comp hσ.tendsto_atTop) g (by positivity : 0 < r / 40)
      (by linarith : r / 40 < 1 / 8) (by linarith : r / 40 < S) η Φ δ
      (by simpa only [cm0, zero_div, add_zero, hL] using abp)
      (fun j => by
        simpa only [cm0, zero_div, add_zero] using
          (hdist j).mono (Set.prod_mono
            (Metric.closedBall_subset_closedBall (by linarith : r / 40 ≤ r / 20))
            (Metric.closedBall_subset_closedBall (by linarith : r / 40 ≤ r / 20))))
      (by
        intro i j x hx y hy
        have h := (hd i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (repr x, repr y))
        simpa only [δ, azW x hx, azW y hy, cm0, zero_div, add_zero] using h)
  have evM := hτ.tendsto_atTop
  refine ⟨S, hS, cAS, σ ∘ τ, hσ.comp hτ, (fun k => Φ (τ k)),
    (fun k => abp (τ k)), ?_, g, D, r, hr, hrS,
    (fun k => aBS (τ k)), lIJ, ahv, afr, ?_, hflat, ?_, ?_,
    d, ?_, hdiag, T, c9z, lIG, hself, lIH, hclosed,
    (fun i j x hx => (aNA i j x hx).comp evM), d7,
    e, he, ?_, bEB, eS0, ?_⟩
  · intro ρ hρ hρS
    obtain ⟨N, hN⟩ := g6u ρ hρ hρS
    exact ⟨N, evM.eventually hN⟩
  · intro j m C hC hCr V hV
    exact evM.eventually (qO j m C hC hCr V hV)
  · intro j V hV
    exact evM.eventually (hdist j V hV)
  · obtain ⟨ρ, hρ, hρr, hρS, aEm⟩ := aEm
    exact ⟨ρ, hρ, hρr, hρS, fun j m V hV => evM.eventually (aEm j m V hV)⟩
  · intro i j V hV x
    obtain ⟨E, hE, hlim⟩ := hd i j V hV x
    exact ⟨E, hE, evM.eventually hlim⟩
  · intro i j x y
    simpa only [δ, azW x.val x.property, azW y.val y.property] using lIZ i j x y
  · intro j
    simpa only [cm0, zero_div, add_zero, Function.comp_def] using wwR j
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.Gluing Poincare.air.alU
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
theorem wwq
    {n : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X] {p : X}
    (hc : ap7 p)
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, T3Space (M k)]
    [∀ k, PreconnectedSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)] [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (q : ∀ k, ℕ → M k)
    (Φ : ∀ k, ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) (M k) ∞)
    (h : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {S r : ℝ} (hr : 0 < r) (hrS : 3 * (r / 4) ≤ S)
    (hsource : ∀ k j, (Φ k j).source = Metric.ball 0 S)
    (htarget : ∀ k j, (Φ k j).target = (g k).ball (q k j) S)
    (ads : ∀ k j x, x ∈ Metric.ball 0 S →
      (g k).edist (q k j) (Φ k j x) = ENNReal.ofReal ‖x‖)
    (aBS : ∀ k j, ∀ x ∈ Metric.ball 0 (3 * (r / 4)), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (g k).c7 (Φ k j) x v v ∧
      (g k).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2)
    (qO : ∀ j m C, IsCompact C → C ⊆ Metric.ball 0 (r / 4) → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (Φ k j)))
      (iteratedFDeriv ℝ m (h j).jd) atTop C)
    (hbound : ∀ j (x v : EuclideanSpace ℝ (Fin n)),
      ‖v‖ / 2 ≤ (h j).cV x v ∧ (h j).cV x v ≤ 3 * ‖v‖ / 2)
    (η : ℕ → awm p)
    (hdense : DenseRange (fun j => evH hc (byF hc (η j))))
    (e : ∀ j, aWB (h j) r → AsymptoticCone p hc)
    (he : ∀ j, Isometry (e j))
    (bEB : ∀ j, e j ⟨0, Metric.mem_closedBall_self hr.le⟩ = aZY hc (1, η j))
    (eS0 : ∀ j, Metric.ball (e j ⟨0, Metric.mem_closedBall_self hr.le⟩) r ⊆ range (e j)) :
    letI : ∀ k, MetricSpace (M k) := fun k => (g k).toMetricSpace
    let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 4)
    let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
    letI : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self (by positivity)⟩⟩
    let source : ∀ k i, Piece U i → M k := fun k i x => Φ k i x
    let ad5 := ipt g q Φ (by positivity : 0 < r / 4)
      hrS hsource htarget ads aBS
    ∀ (d : ∀ i j, C(Piece U i × Piece U j, ℝ))
      (hd : ∀ i j, TendstoLocallyUniformly
        (fun k (z : Piece U i × Piece U j) => dist (source k i z.1) (source k j z.2)) (d i j) atTop),
      (∀ i j x y, dist ((h i).cBD hr (e i) x)
        ((h j).cBD hr (e j) y) = d i j (x, y)) →
    letI : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
    let O := adN.a7W
      (fun i j x y => (hd i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
      (fun _ => 3 / 2) ad5.1 (fun _ => 1 / 2) (fun _ => by norm_num)
      ad5.2.1 ad5.2.2.1 ad5.2.2.2.1
    letI := atE U hU O
    (by exact IsManifold (𝓡 n) ∞ (Quotient O.setoid) ∧
    ∃ f : Quotient O.setoid → AsymptoticCone p hc,
      Topology.IsOpenEmbedding f ∧
      (∀ j x, f (O.include j x) = (h j).cBD hr (e j) x) ∧
      {a : AsymptoticCone p hc | alk hc a = 1} ⊆ range f ∧
      IsCompact (f ⁻¹' {a : AsymptoticCone p hc | alk hc a = 1}) ∧
      ∃ V : Set (Quotient O.setoid), IsOpen V ∧ IsCompact (closure V) ∧
        f ⁻¹' {a : AsymptoticCone p hc | alk hc a = 1} ⊆ V ∧
      ∃ F : ∀ k, Quotient O.setoid → M k,
        adN.bv5 U hU O source F V ∧
        (∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun x : V => F k x) ∧
          IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F k) V) ∧
        ∀ z ∈ V, ∃ i, ∃ W : Set (Piece U i), IsOpen W ∧
          z ∈ O.include i '' W ∧ O.include i '' W ⊆ V ∧
          ∀ m C, IsCompact C → C ⊆ Subtype.val '' W → TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m ((g k).c7
              (adN.aeT U hU (F k ∘ O.include i))))
            (iteratedFDeriv ℝ m (h i).jd) atTop C) := by
  let : ∀ k, MetricSpace (M k) := fun k => (g k).toMetricSpace
  let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 4)
  let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self (by positivity)⟩⟩
  let source : ∀ k i, Piece U i → M k := fun k i x => Φ k i x
  have ad5 := ipt g q Φ (by positivity : 0 < r / 4)
    hrS hsource htarget ads aBS
  dsimp only
  intro d hd mD
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let hp := fun i j x y => (hd i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := adN.a7W hp (fun _ => 3 / 2) ad5.1
    (fun _ => 1 / 2) (fun _ => by norm_num) ad5.2.1 ad5.2.2.1 ad5.2.2.2.1
  let := atE U hU O
  have adx := pk8 g q Φ h
    (by positivity : 0 < r / 4) hrS hsource htarget ads aBS qO d hp
  have hsmooth := adN.cIh U hU hp (fun _ => 3 / 2) ad5.1
    (fun _ => 1 / 2) (fun _ => by norm_num) ad5.2.1 ad5.2.2.1 ad5.2.2.2.1
    ad5.2.2.2.2 adx
  refine ⟨aQU U hU O hsmooth, ?_⟩
  have hrel := adN.lIX hp (fun _ => 3 / 2) ad5.1
    (fun _ => 1 / 2) (fun _ => by norm_num) ad5.2.1 ad5.2.2.1 ad5.2.2.2.1
  obtain ⟨f, hfopen, eaH, _, ckq, dwX⟩ :=
    wwr hc h hr hbound η hdense e he
      bEB eS0 d O hrel mD
  obtain ⟨V, hV, cze, hKV, F, ayf, hF⟩ :=
    wws g q Φ h (by positivity : 0 < r / 4)
      hrS hsource htarget ads aBS qO d hd 0 ∅ isCompact_empty
      (f ⁻¹' {a : AsymptoticCone p hc | alk hc a = 1}) dwX
  refine ⟨f, hfopen, eaH, ckq, dwX, V, hV, cze,
    fun x hx => hKV (Or.inl hx), F, ayf, hF.mono (fun _ hk => ⟨hk.1, hk.2.1⟩), ?_⟩
  exact wwp U hU O g Φ
    (fun k i => by rw [hsource]; exact Metric.ball_subset_ball (by linarith)) h qO ayf
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Poincare.Gluing Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {X : Type*} [MetricSpace X] {p : X}
theorem wwi
    (hc : ap7 p) (g : RiemannianMetric n (Qa ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r)
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ g.cV x v ∧ g.cV x v ≤ 3 * ‖v‖ / 2)
    (η : awm p) (e : aWB g r → AsymptoticCone p hc)
    (he : Isometry e)
    (hcenter : e ⟨0, Metric.mem_closedBall_self hr.le⟩ = aZY hc (1, η))
    (x : aWB g r) :
    1 - 3 * r / 2 ≤ (alk hc (e x) : ℝ) ∧
      (alk hc (e x) : ℝ) ≤ 1 + 3 * r / 2 := by
  let o : aWB g r := ⟨0, Metric.mem_closedBall_self hr.le⟩
  have hx : ‖x.val‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  have hdist : dist (e x) (e o) ≤ 3 * r / 2 := by
    rw [he.dist_eq, dist_comm, aWB.dist_eq]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (g.eKC hbound 0 x.val).2
    simp only [sub_zero, ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * ‖x.val‖ / 2)] at h
    exact h.trans (by linarith)
  have hrad : alk hc (e o) = 1 := by
    rw [show e o = aZY hc (1, η) from hcenter]
    rfl
  have habs := (fkJ hc).dist_le_mul (e x) (e o)
  rw [hrad, NNReal.dist_eq] at habs
  simp only [NNReal.coe_one, one_mul] at habs
  have hh := abs_le.mp (habs.trans hdist)
  constructor <;> linarith [hh.1, hh.2]
theorem wwj
    (hc : ap7 p) (g : RiemannianMetric n (Qa ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) (azm : r < 1 / 8)
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ g.cV x v ∧ g.cV x v ≤ 3 * ‖v‖ / 2)
    (η : awm p) (e : aWB g r → AsymptoticCone p hc)
    (he : Isometry e)
    (hcenter : e ⟨0, Metric.mem_closedBall_self hr.le⟩ = aZY hc (1, η))
    (x : aWB g r) : 0 < alk hc (e x) := by
  have h := (wwi hc g hr hbound η e he hcenter x).1
  change (0 : ℝ) < (alk hc (e x) : ℝ)
  linarith
theorem wwk
    (hc : ap7 p) (g : RiemannianMetric n (Qa ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) (azm : r < 1 / 8)
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ g.cV x v ∧ g.cV x v ≤ 3 * ‖v‖ / 2)
    (η : awm p) (e : aWB g r → AsymptoticCone p hc)
    (he : Isometry e)
    (hcenter : e ⟨0, Metric.mem_closedBall_self hr.le⟩ = aZY hc (1, η))
    (x : Metric.ball (0 : Qa ℝ (Fin n)) (r / 4)) :
    0 < alk hc (g.cBD hr e x) :=
  wwj hc g hr azm hbound η e he hcenter _
theorem wwl
    (hc : ap7 p) (g : ℕ → RiemannianMetric n (Qa ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) (azm : r < 1 / 8)
    (hbound : ∀ j (x v : Qa ℝ (Fin n)),
      ‖v‖ / 2 ≤ (g j).cV x v ∧ (g j).cV x v ≤ 3 * ‖v‖ / 2)
    (η : ℕ → awm p)
    (e : ∀ j, aWB (g j) r → AsymptoticCone p hc)
    (he : ∀ j, Isometry (e j))
    (hcenter : ∀ j, e j ⟨0, Metric.mem_closedBall_self hr.le⟩ =
      aZY hc (1, η j))
    (O : avO (fun _ : ℕ => Metric.ball (0 : Qa ℝ (Fin n)) (r / 4)))
    (f : Quotient O.setoid → AsymptoticCone p hc)
    (wwm : ∀ j x, f (O.include j x) = (g j).cBD hr (e j) x) :
    ∀ q, 0 < alk hc (f q) := by
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨j, x⟩
    change 0 < alk hc (f (O.include j x))
    rw [wwm]
    exact wwk hc (g j) hr azm (hbound j)
      (η j) (e j) (he j) (hcenter j) x
end PoincareMT.RiemannianMetric
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} (hc : ap7 p)
  {Q : Type*} (f : Q → AsymptoticCone p hc)
  (hpos : ∀ q, 0 < alk hc (f q))
def gDZ : Q → aLt p hc :=
  fun q => ⟨f q, hpos q⟩
@[simp] theorem ae7h (q : Q) :
    (gDZ hc f hpos q).val = f q := rfl
theorem pk6 :
    range (gDZ hc f hpos) = Subtype.val ⁻¹' range f := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, Subtype.ext hq⟩
theorem wvx [Qb Q]
    (hf : Topology.IsOpenEmbedding f) :
    Topology.IsOpenEmbedding (gDZ hc f hpos) := by
  refine ⟨(Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp hf.isEmbedding, ?_⟩
  rw [pk6]
  exact hf.isOpen_range.preimage continuous_subtype_val
theorem wvy
    (hunit : {z : AsymptoticCone p hc | alk hc z = 1} ⊆ range f) :
    {z : aLt p hc | alk hc z.val = 1} ⊆
      range (gDZ hc f hpos) := by
  rw [pk6]
  exact fun _ hz => hunit hz
@[simp] theorem ae7i :
    gDZ hc f hpos ⁻¹'
      {z : aLt p hc | alk hc z.val = 1} =
      f ⁻¹' {z : AsymptoticCone p hc | alk hc z = 1} := rfl
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
end PoincareMT.RiemannianMetric
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  bY.aK7 bY.aK8 bY.aK9
  cbE ezf
local instance aftx {n : ℕ} (C : d5 n) :
    Qe C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {K : oz 3 M} {S : afq K}
set_option maxHeartbeats 1000000 in
theorem zg4
    (P : byO.{u})
    (L : awI S)
    (d : L.convergence.limit.carrier.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Qa ℝ (Fin 3))
    {t₀ : ℝ} (ht₀ : t₀ < 0)
    (aFo : ¬ BddAbove
      (range (L.convergence.limit.flow.connection t₀).aF))
    {ε : ℝ} (hε : 0 < ε) (aHu : ε < 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : d9
        ((L.convergence.limit.flow.ulift :
          bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).metric t₀),
      N.epsilon = ε ∧ N.scale < ρ := by
  obtain ⟨η, hη, yP⟩ :=
    al3.wjY
      P.curvature hε aHu
  obtain ⟨q, r, hQ, adh, _, hQt, hRt, _, _, aC5,
    _, _, _, δ, hδ, _, hδη, G, hcomplete, _, _, _, oq⟩ :=
    L.zg5
      P ht₀ L.convergence.limit.base aFo hη
  let F := L.convergence.limit.flow
  let V : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  let Q := fun i => (F.connection t₀).aF (q i)
  let R := fun i => r i * Real.sqrt (Q i)
  let H := fun i => V.cCS (Q i) (hQ i) t₀
  obtain ⟨C, A, _, ⟨aeV⟩, e, he, _⟩ := oq
  letI : CompactSpace C.carrier := aeV.compact
  have fCt : ∀ᶠ i : ℕ in atTop, Nonempty
      ((d5.btL 3
        (ULift.{u} L.convergence.limit.carrier.carrier)).shrink.carrier
          ≃ₘ⟮𝓡 3, 𝓡 3⟯ Qa ℝ (Fin 3)) :=
    Eventually.of_forall fun _ => ⟨
      (Poincare.Manifold.buK (𝓡 3)
        (ULift.{u} L.convergence.limit.carrier.carrier)).symm.trans
        ((Poincare.Manifold.bdh (𝓡 3)
          L.convergence.limit.carrier.carrier).trans d)⟩
  obtain ⟨_, Φ, x, hx, aiA⟩ :=
    G.zg6
      fCt (A.flow.metric 0) (A.flow.connection 0)
      (aeV.cSs 0 le_rfl) e (he 0 le_rfl)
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
      (y : ULift.{u} L.convergence.limit.carrier.carrier) :
      ((H i).connection s).aaO y := by
    apply V.cJk
    exact (F.cAl _ y).mpr
      (L.convergence.limit.au2 _ (htime i s hs) y.down)
  have hball (i : ℕ) : ((H i).metric 0).ball (ULift.up (q i)) (R i) =
      (V.metric t₀).ball (ULift.up (q i)) (r i) := by
    change (ac3 (V.metric (t₀ + 0 / Q i)) (Q i) (hQ i)).ball _ _ = _
    rw [cJj, zero_div, add_zero]
    dsimp only [R]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hQ i)).ne']
  have dpr (i : ℕ) (s : ℝ) (hs : s ≤ 0)
      (y : ULift.{u} L.convergence.limit.carrier.carrier)
      (hy : y ∈ ((H i).metric 0).ball (ULift.up (q i)) (R i)) :
      ((H i).connection s).aF y ≤ 4 := by
    have hst : t₀ + s / Q i ≤ t₀ :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
    have hy' : y.down ∈ (F.metric t₀).ball (q i) (r i) := by
      have := (hball i) ▸ hy
      simpa only [RiemannianMetric.ball, Set.mem_ofPred_eq, V, F.cHT] using this
    have hscalar := (L.convergence.limit.eXR
      L.dFX y.down (hst.trans_lt ht₀) ht₀ hst).trans
        ((adh i).2.1 y.down hy')
    dsimp only [H, bY.cCS]
    rw [bY.dDK, F.bWR]
    exact (mul_le_mul_of_nonneg_left hscalar (inv_nonneg.mpr (hQ i).le)).trans_eq
      (by dsimp only [Q]; field_simp [(hQ i).ne'])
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
  let times : ℕ → ℝ := fun i => (i : ℝ) + 1
  have avE : Tendsto times atTop atTop := tendsto_atTop_mono
    (fun i => show (i : ℝ) ≤ times i by dsimp [times]; linarith) tendsto_natCast_atTop_atTop
  have aHH := yP
    (fun _ => d5.btL 3 (ULift.{u} L.convergence.limit.carrier.carrier))
    (fun i => Iio (-t₀ * Q i)) H (fun i => ULift.up (q i)) times R avE hRt
    (fun _ => isOpen_Iio) (fun i => ko i (-times i))
    (fun i s hs => cBz i s (interior_subset (ko i (-times i) hs)))
    (fun i s hs => cuG i s (interior_subset (ko i (-times i) hs)))
    (fun i s hs => dpr i s hs.2) aC5
    (fun i s hs => bfD i s hs.2) hδ hδη.le G (hcomplete 0 hδ)
    Φ x hx aiA
  have abo : ∀ᶠ i in atTop, (ρ⁻¹) ^ 2 < Q (G.subsequence i) :=
    (hQt.comp G.ahP.tendsto_atTop).eventually
      (eventually_gt_atTop ((ρ⁻¹) ^ 2))
  obtain ⟨i, ⟨N, oQ, jg, _⟩, hi⟩ := (aHH.and abo).exists
  have d7 : ((H (G.subsequence i)).metric 0) =
      ac3 (V.metric t₀) (Q (G.subsequence i)) (hQ (G.subsequence i)) := by
    simp only [H, bY.cCS, bY.p7m,
      zero_div, add_zero]
  obtain ⟨N₀, jVl, if3, _⟩ := d9.gCW d7 N
  obtain ⟨N', faF, bvy, _⟩ := d9.pe0
    (Q (G.subsequence i)) (hQ (G.subsequence i)) N₀
  refine ⟨N', faF.trans (jVl.trans oQ), ?_⟩
  rw [bvy, if3, jg]
  have yT : ρ⁻¹ < Real.sqrt (Q (G.subsequence i)) :=
    (Real.lt_sqrt (inv_nonneg.mpr hρ.le)).mpr hi
  exact (div_lt_iff₀ (Real.sqrt_pos.mpr (hQ (G.subsequence i)))).mpr
    (by have := mul_lt_mul_of_pos_left yT hρ; simpa only [mul_inv_cancel₀ hρ.ne'] using this)
theorem zgW
    (P : byO.{u})
    (L : awI S)
    {t₀ : ℝ} (ht₀ : t₀ < 0)
    (aFo : ¬ BddAbove
      (range (L.convergence.limit.flow.connection t₀).aF))
    {ε : ℝ} (hε : 0 < ε) (aHu : ε < 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : d9
        ((L.convergence.limit.flow.ulift :
          bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).metric t₀),
      N.epsilon = ε ∧ N.scale < ρ := by
  have amp : ¬ CompactSpace L.convergence.limit.carrier.carrier := by
    intro hcompact
    let := hcompact
    apply aFo
    simpa only [image_univ] using isCompact_univ.bddAbove_image
      (L.convergence.limit.ayr P.curvature t₀).continuousOn
  let : NoncompactSpace L.convergence.limit.carrier.carrier :=
    not_compactSpace_iff.mp amp
  have hpos := L.qiZ
    P.curvature t₀ ht₀ aFo
  let g := L.convergence.limit.flow.metric t₀
  obtain ⟨p, o, c, oW, _⟩ :=
    g.nQk
      (L.convergence.limit.flow.connection t₀) (L.convergence.limit.complete t₀ ht₀) hpos
  obtain ⟨e, _⟩ := g.nQl
      (L.convergence.limit.flow.connection t₀) (L.convergence.limit.complete t₀ ht₀)
      (hpos.nonnegative _) oW
  exact L.zg4 P e.symm
    ht₀ aFo hε aHu hρ
end PoincareMT.awI
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
noncomputable section
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {S : akq 3 M} (G : apL S)
  {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
theorem ze0
    (hcomplete : L.f9.aio (L.m4.metric 0))
    (t : ℝ) (ht : t < 1) :
    a9p (L.m4.metric t) (L.m4.connection t) S.kappa := by
  refine ⟨S.aqS, ?_⟩
  have hvol := L.zeH
    (C := fun _ => afq.a4G (n := 3) (M := M))
    (fun _ => G.aED.shrink) t ht
    (G.mmH L hcomplete t ht) S.kappa (by
      intro k x r hr hbound
      have hκ := G.aED.qic t
        (G.qh9 t ht)
      simpa only [afq.a4G,
        auP] using hκ.2 x r hr hbound)
  simpa only [auP] using hvol
def f2h : d5.{u} 3 := by
  let C := L.f9
  let : Qe C.carrier := connectedSpace_iff_univ.mpr C.connected
  let : Qc (Qa ℝ (Fin 3)) (ULift.{u} C.carrier) :=
    Poincare.Manifold.aMS _ C.carrier
  let : Qd (𝓡 3) ∞ (ULift.{u} C.carrier) :=
    Poincare.Manifold.aTa (𝓡 3) C.carrier
  let : Qe (ULift.{u} C.carrier) :=
    (Homeomorph.ulift.connectedSpace_iff).mpr inferInstance
  let : SecondCountableTopology (ULift.{u} C.carrier) :=
    Homeomorph.ulift.secondCountableTopology
  exact d5.btL 3 (ULift.{u} C.carrier)
def dV1 : bY 3 (G.f2h L).carrier (Iio 1) :=
  L.m4.ulift
theorem ze1
    (hcomplete : L.f9.aio (L.m4.metric 0)) (t : ℝ) (ht : t < 1) :
    mC ((G.dV1 L).metric t) :=
  (L.m4.daL t).mpr (G.mmH L hcomplete t ht)
theorem ze2 (t : ℝ) (ht : t < 1)
    (x : (G.f2h L).carrier) :
    ((G.dV1 L).connection t).aaO x :=
  (L.m4.cAl t x).mpr
    (G.ze3 L t ht x.down)
theorem ze4 (T : ℝ) (hT : T < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ T, ∀ x : (G.f2h L).carrier,
      ((G.dV1 L).connection t).iQ x ≤ B := by
  obtain ⟨B, hB, hbound⟩ := G.qil L
  refine ⟨B / (1 - T), div_nonneg hB (sub_pos.mpr hT).le, fun t ht x => ?_⟩
  have h := (hbound t (ht.trans_lt hT) x.down).trans
    (div_le_div_of_nonneg_left hB (sub_pos.mpr hT) (by linarith))
  simpa only [dV1, L.m4.b0V] using h
theorem ze5
    (hcomplete : L.f9.aio (L.m4.metric 0)) (t : ℝ) (ht : t < 1) :
    a9p ((G.dV1 L).metric t)
      ((G.dV1 L).connection t) S.kappa := by
  let : Qe L.f9.carrier := connectedSpace_iff_univ.mpr L.f9.connected
  exact L.m4.iFX t
    (G.ze0 L hcomplete t ht)
theorem ze6 (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hcomplete : L.f9.aio (L.m4.metric 0)) (t : ℝ) (ht : t < 1) :
    ∃ γ : ℝ → (G.f2h L).carrier, ∀ s r : ℝ,
      ((G.dV1 L).metric t).edist (γ s) (γ r) = ENNReal.ofReal |s - r| := by
  let := L.f9.aTE (L.m4.metric t)
  obtain ⟨γ, hγ, _⟩ := G.zeX p q alQ L hcomplete t ht
  refine ⟨fun s => ULift.up.{u} (γ s), fun s r => ?_⟩
  rw [show ((G.dV1 L).metric t).edist
      (ULift.up.{u} (γ s)) (ULift.up.{u} (γ r)) =
      (L.m4.metric t).edist (γ s) (γ r) from L.m4.cHT t _ _]
  change edist (γ s) (γ r) = _
  rw [hγ.edist_eq, edist_dist, Real.dist_eq]
theorem ze7 (hC : kD.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ∀ x : (G.f2h L).carrier,
      c / (1 - t) ≤ ((G.dV1 L).connection t).aF x := by
  obtain ⟨c, hc, hbound⟩ := G.ze8 hC q L
  refine ⟨c, hc, fun t ht x => ?_⟩
  simpa only [dV1, L.m4.bWR] using hbound t ht x.down
theorem qim
    (hP : byO.{u}) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hcomplete : L.f9.aio (L.m4.metric 0)) :
    ∀ t < 1, ∀ x : L.f9.carrier,
      (L.m4.connection t).aF x = 1 / (1 - t) := by
  let : Qe (G.f2h L).carrier :=
    connectedSpace_iff_univ.mpr (G.f2h L).connected
  obtain ⟨c, hc, jG⟩ := G.ze7 L hP.curvature
  have h := (G.dV1 L).zeM
    hP (G.ze1 L hcomplete)
    (G.ze2 L)
    (G.ze4 L)
    (G.ze5 L hcomplete)
    (G.ze6 L p alQ hcomplete) hc jG
  intro t ht x
  simpa only [dV1, L.m4.bWR] using h t ht (ULift.up.{u} x)
theorem ze9 (x : M) :
    (G.aED.connection 0).aF x = S.connection.aF x := by
  exact (G.aED.connection 0).av9
    S.connection (f := id) isOpen_univ contMDiff_id.contMDiffOn
    (by
      intro y _ v w
      simp only [G.iFV, mfderiv_id, ContinuousLinearMap.id_apply, id_eq])
    (mem_univ x)
include G in
omit L in
theorem mmI
    (hP : byO.{u}) (p : M) (q : ℕ → M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k => S.connection.aF (q (σ k))) atTop (𝓝 1) := by
  obtain ⟨L, hcomplete⟩ := G.qif hP.curvature q
  have aiA : (L.m4.connection 0).aF L.base = 1 := by
    simpa only [sub_zero, div_one] using
      G.qim L hP p alQ hcomplete
        0 (by norm_num) L.base
  have hscalar := L.cRr
    (C := fun _ => afq.a4G (n := 3) (M := M))
    (fun _ => G.aED.shrink) (by norm_num : (0 : ℝ) < 1)
    0 (by norm_num) L.base
  rw [aiA] at hscalar
  refine ⟨L.subsequence, L.ahP, ?_⟩
  simpa only [L.ay7, G.aED.dw6, Equiv.symm_apply_apply,
    G.ze9] using hscalar
end PoincareMT.apL
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
theorem akq.mmI
    (S : akq 3 M)
    (hP : byO.{u}) (p : M) (q : ℕ → M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k => S.connection.aF (q (σ k))) atTop (𝓝 1) := by
  obtain ⟨G⟩ := gMT S
  exact G.mmI hP p q alQ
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
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
theorem zfM
    (S : akq 3 M) (hD : S.connection.adt)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : M, 1 ≤ S.bjD q →
      ∀ x : M, (S.metric.edist q x).toReal ≤ r →
        |S.bYa q x| ≤ B ∧
          S.metric.cV x (S.connection.gradient (S.bYa q) x) ≤ B := by
  obtain ⟨C, hC, hvalue⟩ := S.zfG
  obtain ⟨K, hK, kq⟩ := S.a72
  obtain ⟨H, hH⟩ := S.qh7 hD
  let A := r + C * r ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B := Real.sqrt (1 + A + 6 * K)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have b9g : B ^ 2 = 1 + A + 6 * K := Real.sq_sqrt (by positivity)
  refine ⟨max A B, le_max_of_le_right hB, fun q hq x hx => ?_⟩
  have hval : |S.bYa q x| ≤ A := hvalue q hq r hr x hx
  refine ⟨hval.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have ha : 0 < S.bjD q := lt_of_lt_of_le zero_lt_one hq
  have hscalar (y : M) : |S.connection.aF y| ≤ 3 * K :=
    (S.connection.glG y).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (kq y)) (by norm_num))
  have hdiff : S.potential x - S.potential q ≤ A * S.bjD q := by
    have h := (le_abs_self (S.bYa q x)).trans hval
    exact (div_le_iff₀ ha).mp h
  have zQ : S.bjD x ^ 2 ≤
      S.bjD q ^ 2 + A * S.bjD q + 6 * K := by
    have hxH := hH x
    have hqH := hH q
    rw [← S.mmN] at hxH hqH
    linarith [(abs_le.mp (hscalar q)).2, (abs_le.mp (hscalar x)).1]
  have ha2 : 1 ≤ S.bjD q ^ 2 := by nlinarith
  have hAa : A * S.bjD q ≤ A * S.bjD q ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hA
  have hKa : 6 * K ≤ 6 * K * S.bjD q ^ 2 :=
    le_mul_of_one_le_right (by positivity) ha2
  have hsq : S.bjD x ^ 2 ≤
      (B * S.bjD q) ^ 2 := by
    nlinarith [b9g]
  have hg : S.bjD x ≤ B * S.bjD q := by
    nlinarith [S.qiD x, mul_nonneg hB ha.le]
  let : Bundle.RiemannianBundle (Qm (𝓡 3) : M → Type _) :=
    ⟨S.metric.toRiemannianMetric⟩
  rw [S.qiE]
  change ‖(S.bjD q)⁻¹ • S.connection.gradient S.potential x‖ ≤ B
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  change (S.bjD q)⁻¹ * S.bjD x ≤ B
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ ha).mpr hg
end PoincareMT.akq
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
theorem j3X
    (K : Set L.f9.carrier) (hK : Qf K) :
    ∀ᶠ k in atTop, K ⊆ L.exhaustion k ∧
      ∀ x ∈ K, ∀ v : Qm (𝓡 3) x,
        S.metric.cV (G.bwy L k x)
          (mfderiv (𝓡 3) (𝓡 3) (G.bwy L k) x v) ≤
            2 * (L.m4.metric 0).cV x v := by
  let W := L.window (C := fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink)
    (J := fun _ => Iio 1) (T := 1)
    (a := -1) (b := 1 / 2) (by norm_num) (by norm_num) 0
    (fun _ _ ht => lt_trans ht.2 (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨j, hj⟩ := W.aoZ hK
  filter_upwards [W.dF3 hK
    (t := 0) (by constructor <;> norm_num) (C := 2) (by norm_num),
    eventually_ge_atTop j] with k hk hjk
  have hinc : K ⊆ L.exhaustion k := hj.trans (W.auQ hjk)
  refine ⟨hinc, fun x hx v => ?_⟩
  change Real.sqrt (S.metric.inner _ _ _) ≤ _
  rw [G.qiF L k x (hinc hx) v v]
  exact (hk x hx v).1
theorem zfN
    (hcomplete : L.f9.aio (L.m4.metric 0))
    (K : Set L.f9.carrier) (hK : Qf K) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      (S.metric.edist (q (L.subsequence k)) (G.bwy L k x)).toReal ≤ R := by
  let g := L.m4.metric 0
  let : PreconnectedSpace L.f9.carrier := ⟨L.f9.connected.isPreconnected⟩
  let : Bundle.RiemannianBundle (Qm (𝓡 3) : L.f9.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn
    (g.aSv L.base).continuousOn
  let r := |b| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hKr : K ⊆ g.ball L.base r := by
    intro x hx
    have hdist : (g.edist L.base x).toReal < r := by
      have hh := hb x hx
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hh
      exact hh.trans_lt (by dsimp [r]; linarith [le_abs_self b])
    change g.edist L.base x < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top L.base x)]
    exact ENNReal.ofReal_lt_ofReal_iff hr |>.2 hdist
  have hcompact : Qf (closure (g.ball L.base r)) :=
    g.aLd hcomplete L.base r
  refine ⟨2 * r, by positivity, ?_⟩
  filter_upwards [G.j3X L
    (closure (g.ball L.base r)) hcompact] with k hk x hx
  let f := G.bwy L k
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (hKr hx) zero_lt_one
  have hmap : MapsTo γ (Icc (0 : ℝ) 1) (g.ball L.base r) := by
    intro t ht
    exact ((Manifold.riemannianEDist_le_pathELength
      (hγ.contMDiffOn.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl ht.1).trans
        (Manifold.pathELength_mono le_rfl ht.2)).trans_lt hlen
  have hf (y : L.f9.carrier) (hy : y ∈ g.ball L.base r) :
      ContMDiffAt (𝓡 3) (𝓡 3) 1 f y :=
    ((G.gM0 L k).contMDiffAt
      ((L.ae9 k).mem_nhds (hk.1 (subset_closure hy)))).of_le (by simp)
  have hreg : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 (f ∘ γ) (Icc 0 1) := by
    intro t ht
    exact ((hf (γ t) (hmap ht)).comp t (hγ t)).contMDiffWithinAt
  have hdist : S.metric.edist (f L.base) (f x) ≤
      S.metric.pathELength (f ∘ γ) 0 1 := by
    let : Bundle.RiemannianBundle (Qm (𝓡 3) : M → Type _) :=
      ⟨S.metric.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength hreg
      (congrArg f hγ0) (congrArg f hγ1) zero_le_one
  have uj := g.gIz S.metric
    (C := 2) (by norm_num) hγ (fun t ht => hf (γ t) (hmap ht))
    (fun t ht => hk.2 (γ t) (subset_closure (hmap ht)))
  have hbound : S.metric.edist (f L.base) (f x) < ENNReal.ofReal (2 * r) := by
    apply (hdist.trans uj).trans_lt
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.mul_lt_mul_right (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0)
      ENNReal.ofReal_ne_top hlen
  dsimp only [f] at hbound
  rw [G.j3S] at hbound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound.le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
theorem zfO
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hcomplete : L.f9.aio (L.m4.metric 0))
    (K : Set L.f9.carrier) (hK : Qf K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      |G.bDD L k x| ≤ B ∧
        ∀ v : Qm (𝓡 3) x,
          |mvfderiv (𝓡 3) (G.bDD L k) x v| ≤
            B * (L.m4.metric 0).cV x v := by
  obtain ⟨R, hR, hdist⟩ :=
    G.zfN L hcomplete K hK
  obtain ⟨B, hB, hsource⟩ := S.zfM hD R hR.le
  have jg := G.iFZ L hD p alQ
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [hdist, jg.eventually_ge_atTop 1,
    G.j3X L K hK] with k hk hks hkn x hx
  have hbounds := hsource (q (L.subsequence k)) hks
    (G.bwy L k x) (hk x hx)
  refine ⟨hbounds.1.trans (by linarith), fun v => ?_⟩
  have hchain : mvfderiv (𝓡 3) (G.bDD L k) x v =
      mvfderiv (𝓡 3) (S.bYa (q (L.subsequence k)))
        (G.bwy L k x)
        (mfderiv (𝓡 3) (𝓡 3) (G.bwy L k) x v) :=
    mvfderiv_comp_apply x
      (((S.j3R _).mdifferentiable (by simp)) _)
      (((G.gM0 L k).contMDiffAt
        ((L.ae9 k).mem_nhds (hkn.1 hx))).mdifferentiableAt (by simp)) v
  rw [hchain]
  exact (S.connection.b4x _ _ _).trans
    ((mul_le_mul hbounds.2 (hkn.2 x hx v) (Real.sqrt_nonneg _) hB).trans_eq (by ring))
theorem qiG
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hcomplete : L.f9.aio (L.m4.metric 0))
    (z : L.f9.carrier) (K : Set (Qa ℝ (Fin 3)))
    (hK : Qf K) (hKt : K ⊆ (extChartAt (𝓡 3) z).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      ‖(G.bDD L k ∘ (extChartAt (𝓡 3) z).symm) x‖ ≤ B ∧
        ‖fderiv ℝ (G.bDD L k ∘ (extChartAt (𝓡 3) z).symm) x‖ ≤ B := by
  let c := extChartAt (𝓡 3) z
  let g := L.m4.metric 0
  let : Qk (Qa ℝ (Fin 3) →L[ℝ]
      Qa ℝ (Fin 3) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have hc (x : Qa ℝ (Fin 3)) (hx : x ∈ c.target) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) z hx).contMDiffAt
      (extChartAt_target_mem_nhds' hx)
  have hcompact : Qf (c.symm '' K) :=
    hK.image_of_continuousOn ((contMDiffOn_extChartAt_symm (n := ∞) z).continuousOn.mono hKt)
  obtain ⟨A, hA, hbound⟩ := G.zfO
    L hD p alQ hcomplete (c.symm '' K) hcompact
  have hcoeff : Qr (g.c7 c.symm) K := by
    intro x hx
    exact (g.aii (hc x (hKt hx))).continuousAt.continuousWithinAt
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hcoeff
  let C := |b| + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have lC (x : Qa ℝ (Fin 3)) (hx : x ∈ K) (v : Qa ℝ (Fin 3)) :
      g.cV (c.symm x) (mfderiv (𝓡 3) (𝓡 3) c.symm x v) ≤ Real.sqrt C * ‖v‖ := by
    have j4 : g.c7 c.symm x v v ≤ C * ‖v‖ ^ 2 := by
      calc
        _ ≤ |g.c7 c.symm x v v| := le_abs_self _
        _ ≤ ‖g.c7 c.symm x‖ * ‖v‖ * ‖v‖ := by
          simpa only [Real.norm_eq_abs] using (g.c7 c.symm x).le_opNorm₂ v v
        _ ≤ C * ‖v‖ ^ 2 := by
          have hcb : ‖g.c7 c.symm x‖ ≤ C :=
            (hb x hx).trans (by dsimp [C]; linarith [le_abs_self b])
          simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hcb
            (mul_nonneg (norm_nonneg v) (norm_nonneg v))
    change Real.sqrt (g.c7 c.symm x v v) ≤ _
    calc
      _ ≤ Real.sqrt (C * ‖v‖ ^ 2) := Real.sqrt_le_sqrt j4
      _ = Real.sqrt C * ‖v‖ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg v)]
  refine ⟨max A (A * Real.sqrt C), le_max_of_le_left hA, ?_⟩
  filter_upwards [hbound,
    G.j3X L (c.symm '' K) hcompact]
    with k hk cRP x hx
  have aIa : c.symm x ∈ c.symm '' K := mem_image_of_mem _ hx
  refine ⟨?_, le_trans ?_ (le_max_right _ _)⟩
  · simpa only [Real.norm_eq_abs, Function.comp_apply] using
      ((hk _ aIa).1.trans (le_max_left A (A * Real.sqrt C)))
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hA (Real.sqrt_nonneg _))
  intro v
  have hchain := mvfderiv_comp_apply x
    (((G.iF0 L k).contMDiffAt
      ((L.ae9 k).mem_nhds (cRP.1 aIa))).mdifferentiableAt (by simp))
    ((hc x (hKt hx)).mdifferentiableAt (by simp)) v
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at hchain
  change fderiv ℝ (G.bDD L k ∘ c.symm) x v = _ at hchain
  rw [Real.norm_eq_abs, hchain]
  exact ((hk _ aIa).2 _).trans
    ((mul_le_mul_of_nonneg_left (lC x hx v) hA).trans_eq (by ring))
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
  [Qh M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
def ccv (z : L.f9.carrier) (k : ℕ) :
    ℝ × Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  fun p => (G.aED.shrink.metric p.1).c7
    (L.embedding k ∘ (extChartAt (𝓡 3) z).symm) p.2
private def j3T := al3.window
  (C := fun _ => afq.a4G (M := M))
  (J := fun _ => Iio (1 : ℝ)) (T := 1)
  (fun _ => G.aED.shrink) L
  (a := -1) (b := 1 / 2) (by norm_num) (by norm_num) 0
  (by intro k t ht; exact ht.2.trans (by norm_num : (1 / 2 : ℝ) < 1))
private theorem qiy
    (z : L.f9.carrier) (k : ℕ) :
    G.ccv L z k =
      (G.j3T L).fpv z k := by
  unfold ccv j3T
    adL.fpv
  simp only [al3.window,
    eyR, Nat.add_zero]
  rfl
theorem qiz
    (z : L.f9.carrier) :
    ∀ p ∈ Ioo (-1 : ℝ) (1 / 2) ×ˢ (extChartAt (𝓡 3) z).target,
      ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ᶠ k in atTop,
        Qi ℝ ∞ (G.ccv L z k) U := by
  simp_rw [G.qiy L z]
  exact (G.j3T L).p5n
    (by norm_num) z
theorem mmM
    (z : L.f9.carrier) (r : ℕ)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qf K)
    (hKt : K ⊆ Ioo (-1 : ℝ) (1 / 2) ×ˢ (extChartAt (𝓡 3) z).target) :
    TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ r (G.ccv L z k))
      (iteratedFDeriv ℝ r (fun p : ℝ × Qa ℝ (Fin 3) =>
        (L.m4.metric p.1).c7 (extChartAt (𝓡 3) z).symm p.2))
      atTop K := by
  simp_rw [G.qiy L z]
  exact (G.j3T L).p5o
    (by norm_num) z r hK hKt
theorem j3P
    (z : L.f9.carrier) :
    Poincare.Analysis.Calculus.a2s
      (extChartAt (𝓡 3) z).target
      (fun k x => G.ccv L z k (0, x)) ∧
    ∀ r K, Qf K → K ⊆ (extChartAt (𝓡 3) z).target →
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r
          (fun x => G.ccv L z k (0, x)))
        (iteratedFDeriv ℝ r
          ((L.m4.metric 0).c7 (extChartAt (𝓡 3) z).symm)) atTop K := by
  have hs : Qi ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin 3) =>
        (L.m4.metric p.1).c7 (extChartAt (𝓡 3) z).symm p.2)
      (Ioo (-1 : ℝ) (1 / 2) ×ˢ (extChartAt (𝓡 3) z).target) := by
    intro p hp
    exact (L.m4.smooth.cbK isOpen_Iio
      ((contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
        ((isOpen_extChartAt_target z).mem_nhds hp.2))
      (hp.1.2.trans (by norm_num))).contDiffWithinAt
  obtain ⟨hlocal, nQ⟩ :=
    Poincare.Analysis.Calculus.j3U
      (ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3)))
      (isOpen_Ioo.prod (isOpen_extChartAt_target z)) hs
      (G.qiz L z)
      (fun r K hK hKt => G.mmM L z r hK hKt)
  have hpre : (ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3))) ⁻¹'
      (Ioo (-1 : ℝ) (1 / 2) ×ˢ (extChartAt (𝓡 3) z).target) =
      (extChartAt (𝓡 3) z).target := by ext x; simp
  rw [hpre] at hlocal nQ
  exact ⟨Poincare.Analysis.Calculus.j0K hlocal, nQ⟩
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.apL
open bY.Splitting RiemannianMetric
variable {M : Type u} [Qb M] [T3Space M] [Qe M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qn M] [SecondCountableTopology M]
  {S : akq 3 M} (G : apL S)
def dV3
    (hc : IsCoveringMap (am7 (G.amX.connection 0))) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    bY 3 (auR (G.amX.connection 0)) (Iio 0) := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  exact G.flow.caM
    (am7 (G.amX.connection 0))
    (bAQ (G.amX.connection 0) hc)
    (fun t => ((G.flow.metric t).atF
      (am7 (G.amX.connection 0))
      (bAQ
        (G.amX.connection 0) hc)).abj)
theorem zhy
    (hc : IsCoveringMap (am7 (G.amX.connection 0)))
    (p : auR (G.amX.connection 0)) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin 3)) p
    let proj : C → M := fun q => am7 (G.amX.connection 0) q.1
    ∀ (t : ℝ) (q : C) (v w : TangentSpace (𝓡 3) q),
      (((G.dV3 hc).baq p).metric t).inner q v w =
        (G.flow.metric t).inner (proj q)
          (mfderiv (𝓡 3) (𝓡 3) proj q v) (mfderiv (𝓡 3) (𝓡 3) proj q w) := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  intro C proj t q v w
  change _ = (G.flow.metric t).inner (proj q)
    (mfderiv (𝓡 3) (𝓡 3)
      (am7 (G.amX.connection 0) ∘ (Subtype.val : C → _)) q v)
    (mfderiv (𝓡 3) (𝓡 3)
      (am7 (G.amX.connection 0) ∘ (Subtype.val : C → _)) q w)
  rw [mfderiv_comp q
    ((bAQ
      (G.amX.connection 0) hc).mdifferentiable (by simp) q.1)
    ((Poincare.auM (𝓡 3) C).mdifferentiable (by simp) q)]
  rfl
theorem zhz
    (hc : IsCoveringMap (am7 (G.amX.connection 0))) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    (G.dV3 hc).metric (-1) =
      b6W (G.amX.connection 0) hc := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  exact congrArg (fun g : RiemannianMetric 3 M => g.atF
    (am7 (G.amX.connection 0))
    (bAQ (G.amX.connection 0) hc))
      (G.drH.trans G.eze.symm)
theorem qjc
    (hc : IsCoveringMap (am7 (G.amX.connection 0)))
    (t : ℝ) (p : auR (G.amX.connection 0)) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    ∀ v w : TangentSpace (𝓡 3) p,
      ((G.dV3 hc).connection t).e4 p v w =
        (G.flow.connection t).e4
          (am7 (G.amX.connection 0) p)
          (mfderiv (𝓡 3) (𝓡 3)
            (am7 (G.amX.connection 0)) p v)
          (mfderiv (𝓡 3) (𝓡 3)
            (am7 (G.amX.connection 0)) p w) := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  intro v w
  exact ((G.dV3 hc).connection t).bgB
    (G.flow.connection t) isOpen_univ
    (bAQ
      (G.amX.connection 0) hc).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ p) v w
theorem zhA
    (hc : IsCoveringMap (am7 (G.amX.connection 0)))
    (t : ℝ) (p : auR (G.amX.connection 0)) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    at3 ((G.dV3 hc).connection t) p =
      at3 (G.flow.connection t)
        (am7 (G.amX.connection 0) p) := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  let proj := am7 (G.amX.connection 0)
  let L := ((bAQ
    (G.amX.connection 0) hc).mfderivToContinuousLinearEquiv
      (by simp) p).toLinearEquiv
  have hker : bcv (G.flow.connection t) (proj p) =
      (bcv ((G.dV3 hc).connection t) p).map L.toLinearMap := by
    ext v
    rw [Submodule.mem_map_equiv, a9b, a9b]
    constructor
    · intro hv w
      rw [G.qjc]
      change (G.flow.connection t).e4 (proj p) (L (L.symm v)) (L w) = 0
      rw [L.apply_symm_apply]
      exact hv _
    · intro hv w
      obtain ⟨z, rfl⟩ := L.surjective w
      have hz := hv z
      rw [G.qjc] at hz
      change (G.flow.connection t).e4 (proj p) (L (L.symm v)) (L z) = 0 at hz
      simpa only [L.apply_symm_apply] using hz
  unfold at3
  rw [hker, LinearEquiv.finrank_map_eq]
theorem zhB
    (hc : IsCoveringMap (am7 (G.amX.connection 0)))
    (t : ℝ) (p : auR (G.amX.connection 0)) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    ((G.dV3 hc).connection t).aF p =
      (G.flow.connection t).aF
        (am7 (G.amX.connection 0) p) := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  exact ((G.dV3 hc).connection t).av9
    (G.flow.connection t) isOpen_univ
    (bAQ
      (G.amX.connection 0) hc).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ p)
theorem zhC
    (hc : IsCoveringMap (am7 (G.amX.connection 0)))
    (t : ℝ) (p : auR (G.amX.connection 0)) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    ((G.dV3 hc).connection t).aaO p ↔
      (G.flow.connection t).aaO
        (am7 (G.amX.connection 0) p) := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  exact ((G.dV3 hc).connection t).bOd
    (G.flow.connection t) isOpen_univ
    (bAQ
      (G.amX.connection 0) hc).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ p)
theorem zhD
    (hC : kD.{u})
    (hc : IsCoveringMap (am7 (G.amX.connection 0)))
    (x : M) (v w : TangentSpace (𝓡 3) x)
    (hv : S.metric.inner x v v = 1) (hw : S.metric.inner x w w = 1)
    (hvw : S.metric.inner x v w = 0)
    (hzero : S.connection.jW x v w v w = 0)
    (hscalar : ∀ y : M, S.connection.aF y = 1) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    letI := cuA (G.amX.connection 0) hc
    let g := b6W (G.amX.connection 0) hc
    let r := bYc (G.amX.connection 0) S.potential
    mC g → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r →
      aJ6 g.abj r → aIC g.abj r →
    ∀ p : auR (G.amX.connection 0),
      let C := Poincare.atD (EuclideanSpace ℝ (Fin 3)) p
      let rC : C → ℝ := r ∘ Subtype.val
      let F := (G.dV3 hc).baq p
      let A := (bDb G.amX hc).baq p
      ∀ t < 0, ∀ (q : C) (a b : TangentSpace (𝓡 3) q),
        (F.metric t).inner q a b =
          (-t) * ((A.metric 0).inner q a b -
            mvfderiv (𝓡 3) rC q a * mvfderiv (𝓡 3) rC q b) +
              mvfderiv (𝓡 3) rC q a * mvfderiv (𝓡 3) rC q b := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  let : T2Space (auR (G.amX.connection 0)) :=
    gM2 hc
  let := cuA (G.amX.connection 0) hc
  intro g r hcomplete hr hu hz p C rC F A
  obtain ⟨hconn, _, hrC, huC, hzC⟩ :=
    j35 g.abj hr hu hz hcomplete p
  let : ConnectedSpace C := hconn
  let L := G.dV3 hc
  have zhE := G.zhF hC x v w hv hw hvw hzero
  have hdim (t : ℝ) (ht : t < 0) (q : C) : at3 (F.connection t) q = 1 := by
    rw [zhG, G.zhA]
    exact zhE t ht _
  have hR (t : ℝ) (ht : t < 0) (q : C) :
      (F.connection t).aF q = -(t⁻¹) := by
    rw [bY.c0u, G.zhB]
    exact G.zhH hscalar t ht _
  have hsec (t : ℝ) (ht : t < 0) : (F.connection t).ahW := by
    intro q a b
    apply (F.connection t).aLF q
    apply (L.er4 p t q).mpr
    apply (G.zhC hc t q.1).mpr
    obtain ⟨E⟩ := G.ccu t ht
    exact E.if0 (abs_pos.mpr ht.ne) S.connection
      (G.flow.connection t) S.cUe _
  have hm : F.metric (-1) = A.metric 0 :=
    congrArg (fun g' => g'.aFF p) (G.zhz hc)
  have hu' : aJ6 (F.connection (-1)) rC := by
    change aJ6 (F.metric (-1)).abj rC
    rw [hm]
    exact huC
  have hz' : aIC (F.connection (-1)) rC := by
    change aIC (F.metric (-1)).abj rC
    rw [hm]
    exact hzC
  intro t ht q a b
  simpa only [hm] using
    zhI hC F hsec
      (fun s hs y => (hdim s hs y).trans (hdim (-1) (by norm_num) y).symm)
      hR hrC hu' hz' t ht q a b
theorem zhJ
    (hC : kD.{u})
    (hc : IsCoveringMap (am7 (G.amX.connection 0)))
    (x : M) (v w : TangentSpace (𝓡 3) x)
    (hv : S.metric.inner x v v = 1) (hw : S.metric.inner x w w = 1)
    (hvw : S.metric.inner x v w = 0)
    (hzero : S.connection.jW x v w v w = 0)
    (hscalar : ∀ y : M, S.connection.aF y = 1) :
    letI := azN (G.amX.connection 0) hc
    letI := aEW (G.amX.connection 0) hc
    letI := cuA (G.amX.connection 0) hc
    let g := b6W (G.amX.connection 0) hc
    let r := bYc (G.amX.connection 0) S.potential
    mC g → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r →
      aJ6 g.abj r → aIC g.abj r →
    ∀ p : auR (G.amX.connection 0),
      let C := Poincare.atD (EuclideanSpace ℝ (Fin 3)) p
      let rC : C → ℝ := r ∘ Subtype.val
      let proj : C → M := fun q =>
        am7 (G.amX.connection 0) q.1
      let A := (bDb G.amX hc).baq p
      ∀ t < 0, ∀ (q : C) (a b : TangentSpace (𝓡 3) q),
        (G.flow.metric t).inner (proj q)
          (mfderiv (𝓡 3) (𝓡 3) proj q a) (mfderiv (𝓡 3) (𝓡 3) proj q b) =
          (-t) * ((A.metric 0).inner q a b -
            mvfderiv (𝓡 3) rC q a * mvfderiv (𝓡 3) rC q b) +
              mvfderiv (𝓡 3) rC q a * mvfderiv (𝓡 3) rC q b := by
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  let := cuA (G.amX.connection 0) hc
  intro g r hcomplete hr hu hz p C rC proj A t ht q a b
  exact (G.zhy hc p t q a b).symm.trans
    (G.zhD hC hc
      x v w hv hw hvw hzero hscalar hcomplete hr hu hz p t ht q a b)
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xux (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 1200) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (bIr : epsilon ≤ 1 / 200)
    (aHs : 6 * N.epsilon ≤ epsilon) (q : aZ) :
    ∃ b : ℝ, ∃ E B : d9 g,
      -N.epsilon⁻¹ < b ∧ b + 8 < N.epsilon⁻¹ ∧
      E.epsilon = epsilon ∧ B.epsilon = epsilon ∧
      E.connection = N.connection ∧ B.connection = N.connection ∧
      E.carrier = N.region b N.epsilon⁻¹ ∧ B.carrier ⊆ N.carrier ∧
      B.lK = N.cO '' (univ ×ˢ ({b} : Set ℝ)) ∧
      N.cO '' (univ ×ˢ ({b} : Set ℝ)) ⊆
        closure (E.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
  obtain ⟨c, lambda, b, hc, aq3, lYo, hright, hleft, hb, hb'⟩ :=
    xzs N cQ hepsilon aHs q
  have dqH : epsilon < 1 / 2 := by linarith
  have aqp : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have he : epsilon⁻¹ ≤ N.epsilon⁻¹ / 6 := by
    have hge : N.epsilon * 6 ≤ epsilon := by linarith
    calc
      epsilon⁻¹ = 1 / epsilon := by rw [one_div]
      _ ≤ 1 / (N.epsilon * 6) := one_div_le_one_div_of_le
        (mul_pos N.epsilon_pos (by norm_num)) hge
      _ = N.epsilon⁻¹ / 6 := by field_simp
  have jTZ := fXI cQ
    (fnb N cQ q hc)
  have xzt :
      (N.scale ^ 2 * N.connection.aF (N.cO (q, c))) *
        lambda ^ 2 = 1 := by
    rw [lYo]
    exact jTZ.2.2.2.2
  have lYp : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro s hs
    constructor
    · nlinarith [hs.1]
    · nlinarith [hs.2]
  have pIT := pIU N cQ hepsilon
    aHs q hc aq3.le xzt lYp
  have pIV : 0 < N.connection.aF (N.cO (q, c)) := by
    have aek : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
    nlinarith [jTZ.1]
  let E := fXM N hepsilon dqH aq3 lYp q pIV pIT
  have hE := lYq N hepsilon dqH aq3 lYp q
    pIV pIT
  have bXv : E.carrier = N.region b N.epsilon⁻¹ := by
    rw [hE.2.2.1, ← hleft, hright]
  have pIW : b = N.epsilon⁻¹ - 2 * lambda * epsilon⁻¹ := by
    nlinarith [hright, hleft]
  have jT0 := fXI cQ
    (fnb N cQ q ⟨hb, hb'⟩)
  let cCs :=
    (N.scale ^ 2 * N.connection.aF (N.cO (q, b))) ^
      (-1 / 2 : ℝ)
  have iwn : 0 < cCs := jT0.2.1
  have xzu : (99 / 100 : ℝ) ≤ lambda := by
    rw [lYo]
    exact jTZ.2.2.1
  have afes : lambda ≤ (101 / 100 : ℝ) := by
    rw [lYo]
    exact jTZ.2.2.2.1
  have afet : cCs ≤ (101 / 100 : ℝ) := jT0.2.2.2.1
  have lYr : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      cCs * s + b ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro s hs
    have hsl : -cCs * epsilon⁻¹ < cCs * s := by
      have h := mul_lt_mul_of_pos_left hs.1 iwn
      nlinarith only [h]
    have hsu : cCs * s < cCs * epsilon⁻¹ :=
      mul_lt_mul_of_pos_left hs.2 iwn
    have hsum : cCs + 2 * lambda ≤ (303 / 100 : ℝ) := by
      linarith
    have hprod : (cCs + 2 * lambda) * epsilon⁻¹ ≤ N.epsilon⁻¹ := by
      calc
        (cCs + 2 * lambda) * epsilon⁻¹ ≤ (303 / 100 : ℝ) * epsilon⁻¹ :=
          mul_le_mul_of_nonneg_right hsum aqp.le
        _ ≤ (303 / 100 : ℝ) * (N.epsilon⁻¹ / 6) :=
          mul_le_mul_of_nonneg_left he (by norm_num)
        _ ≤ N.epsilon⁻¹ := by linarith only [hL]
    have hdiff : (97 / 100 : ℝ) ≤ 2 * lambda - cCs := by linarith
    have xzv : 0 < (2 * lambda - cCs) * epsilon⁻¹ :=
      mul_pos (by linarith only [hdiff]) aqp
    constructor
    · calc
        -N.epsilon⁻¹ < N.epsilon⁻¹ - (cCs + 2 * lambda) * epsilon⁻¹ := by
          linarith only [hprod, hL]
        _ = -cCs * epsilon⁻¹ + b := by rw [pIW]; ring
        _ < cCs * s + b := by linarith only [hsl]
    · calc
        cCs * s + b < cCs * epsilon⁻¹ + b := by linarith only [hsu]
        _ = N.epsilon⁻¹ - (2 * lambda - cCs) * epsilon⁻¹ := by
          rw [pIW]
          ring
        _ < N.epsilon⁻¹ := by linarith only [xzv]
  have xzw :
      (N.scale ^ 2 * N.connection.aF (N.cO (q, b))) *
        cCs ^ 2 = 1 := jT0.2.2.2.2
  have pIX := pIU N cQ hepsilon
    aHs q ⟨hb, hb'⟩ iwn.le xzw lYr
  have pIY : 0 < N.connection.aF (N.cO (q, b)) := by
    have aek : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
    nlinarith [jT0.1]
  let B := fXM N hepsilon dqH iwn lYr q pIY pIX
  have hB := lYq N hepsilon dqH iwn lYr q
    pIY pIX
  have aby : b + 8 < N.epsilon⁻¹ := by
    have xzx : (200 : ℝ) ≤ epsilon⁻¹ := by
      have h := inv_anti₀ hepsilon bIr
      norm_num at h
      exact h
    have gt9 := mul_le_mul_of_nonneg_right xzu aqp.le
    have xzy := mul_le_mul_of_nonneg_left xzx (by norm_num : (0 : ℝ) ≤ 99 / 100)
    nlinarith only [hright, hleft, gt9, xzy]
  refine ⟨b, E, B, hb, aby, hE.1, hB.1, hE.2.1, hB.2.1,
    bXv, ?_, hB.2.2.2.2.2, ?_⟩
  · rw [hB.2.2.1]
    exact fun _ hx => hx.1
  · exact xzz N E hepsilon aq3
      ⟨hb, hb'⟩ hright hleft bXv hE.2.2.2.2.1
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qh M] [Qn M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {g : RiemannianMetric 3 M}
theorem xuy (N : nJ g)
    (hcomplete : mC g) (cQ : N.epsilon ≤ 1 / 1200)
    {b : ℝ} (hb : -N.epsilon⁻¹ < b) (aby : b + 8 < N.epsilon⁻¹) :
    ∃ radius : M → ℝ, ∃ bound : ℝ, N.aan⁻¹ < bound ∧
      (∀ y ∈ N.core, radius y = N.ajj y) ∧
      ∀ y ∈ N.awn b,
        0 < radius y ∧
        aem g N.connection (g.ball y (radius y)) = (radius y)⁻¹ ^ 2 ∧
        Qf (closure (g.ball y (radius y))) ∧
        closure (g.ball y (radius y)) ⊆ N.carrier ∧
        ENNReal.ofReal (bound * radius y ^ 3) ≤ m7 g (g.ball y (radius y)) := by
  classical
  obtain ⟨pKW, xFF, xFG⟩ := N.bkV
  let bound := min pKW (1 / 432 : ℝ)
  have hC := xFv N cQ
  have hInv : N.aan⁻¹ < (1 / 432 : ℝ) := by
    simpa only [one_div] using
      one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 432)
        (show (432 : ℝ) < N.aan by linarith)
  have hbound : N.aan⁻¹ < bound := lt_min xFF hInv
  have lXb : N.j9.epsilon ≤ 1 / 1200 := by rwa [N.afa]
  have pKX : N.tZ.epsilon ≤ 1 / 1200 := by
    rwa [N.aA0]
  have hnew (y : M) (hy : y ∈ N.awn b) (aZ5 : y ∉ N.core) :
      ∃ r : ℝ, 0 < r ∧ aem g N.connection (g.ball y r) = r⁻¹ ^ 2 ∧
        Qf (closure (g.ball y r)) ∧ closure (g.ball y r) ⊆ N.carrier ∧
        ENNReal.ofReal (bound * r ^ 3) ≤ m7 g (g.ball y r) := by
    obtain ⟨r, hr, _, hnormal, hcompact⟩ := g.wPP N.connection
      hcomplete y (N.ahx y (N.dpX b hy))
    have hbounded : BddAbove (N.connection.aF '' g.ball y r) :=
      (hcompact.image (nD.atH N.connection).continuous).bddAbove.mono
        (image_mono subset_closure)
    have aB6 : bound * r ^ 3 ≤ r ^ 3 / 432 := by
      have h := mul_le_mul_of_nonneg_right (min_le_right pKW (1 / 432 : ℝ))
        (pow_nonneg hr.le 3)
      dsimp [bound]
      nlinarith only [h]
    rcases hy with lP | j6
    · have agO : y ∈ N.tZ.lK := by
        rw [← N.ar5, ← N.aFw, frontier,
          N.aCB.isClosed.closure_eq, ← N.ar6]
        exact ⟨lP, aZ5⟩
      have bn5 := pID N.tZ pKX
        (N.tZ.abQ agO) hr
        (by simpa only [N.bq1] using hbounded)
        (by simpa only [N.bq1] using hnormal)
      have w7 := Proofs.je.pHi N N.j9
        N.connection N.baK rfl rfl lP hr hbounded hnormal
      have z9 := xyC N.tZ pKX
        agO hr bn5
      exact ⟨r, hr, hnormal, hcompact, w7.2,
        (ENNReal.ofReal_le_ofReal aB6).trans z9⟩
    · have bn5 := pID N.j9 lXb j6.1 hr
        (by simpa only [N.baK] using hbounded)
        (by simpa only [N.baK] using hnormal)
      have w7 := xFp N hb aby (Or.inr j6) hr bn5
      have hz : -N.j9.epsilon⁻¹ < (N.j9.dD y).2 := by
        simpa only [N.afa] using j6.2.1
      have hright : (N.j9.dD y).2 + 1 < N.j9.epsilon⁻¹ := by
        rw [N.afa]
        linarith [j6.2.2]
      have z9 := pIE N.j9
        (N.j9.dD y).1 hz hright hr bn5
      rw [show N.j9.cO
          ((N.j9.dD y).1, (N.j9.dD y).2) = y
        from M36.bk7 N.j9 j6.1] at z9
      exact ⟨r, hr, hnormal, hcompact, w7.2,
        (ENNReal.ofReal_le_ofReal aB6).trans z9⟩
  have atG : ∀ y : M, ∃ r : ℝ, (y ∈ N.core → r = N.ajj y) ∧
      (y ∈ N.awn b → 0 < r ∧
        aem g N.connection (g.ball y r) = r⁻¹ ^ 2 ∧
        Qf (closure (g.ball y r)) ∧ closure (g.ball y r) ⊆ N.carrier ∧
        ENNReal.ofReal (bound * r ^ 3) ≤ m7 g (g.ball y r)) := by
    intro y
    by_cases aZ5 : y ∈ N.core
    · refine ⟨N.ajj y, fun _ => rfl, fun _ =>
        ⟨N.aOC y aZ5, N.a28 y aZ5,
          N.boL y aZ5, N.aZP y aZ5, ?_⟩⟩
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (pow_nonneg (N.aOC y aZ5).le 3))).trans (xFG y aZ5)
    · by_cases hy : y ∈ N.awn b
      · obtain ⟨r, z4⟩ := hnew y hy aZ5
        exact ⟨r, fun h => (aZ5 h).elim, fun _ => z4⟩
      · exact ⟨1, fun h => (aZ5 h).elim, fun h => (hy h).elim⟩
  choose radius aao using atG
  exact ⟨radius, bound, hbound, fun y hy => (aao y).1 hy,
    fun y hy => (aao y).2 hy⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xCP
    (P : aBn.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {aXv : ℝ} (cnI : 0 ≤ aXv) :
    ∃ Q0 tau azj aIQ aI8 : ℝ,
      0 < Q0 ∧ 0 < tau ∧ tau ≤ 1 ∧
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
          ∀ (W : al9 F) (H : apc W)
            {base Q a : ℝ} (ht : base ∈ H.generalized.interval),
            base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
            apl F (abg O ∩ Iio base) nO →
            ∀ ha : a ∈ Ico (-tau) 0, ∀ x : (H.generalized.slice base).carrier,
            H.generalized.scalar ⟨base, x⟩ = Q →
          ∀ E : rJ F (F.slice base) base Q (Icc a 0)
              ((F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q)),
            (∀ hs y,
              y ∈ (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) →
                HEq (E.forward 0 hs y) y) →
            let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
            let t := base + a / Q
            let d := (base - t) / (F.parameters.h t) ^ 2
            ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
            ∀ (i : Fin (F.event t hT).w6) (contact : (F.slice base).carrier),
              contact ∈ (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) →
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
                    (∀ y ∈ (F.metric base).ball (H.history.forward base ht x)
                        (aXv / Real.sqrt Q),
                      E.forward a bottom y ∈ (F.metric t).ball
                        ((F.event t hT).caps i).tip (aI8 * F.parameters.h t)) ∧
                    (∀ y ∈ (F.metric base).ball (H.history.forward base ht x)
                        (aXv / Real.sqrt Q),
                      E.forward a bottom y ∈ (F.metric t).ball
                        ((F.event t hT).caps i).tip (A * F.parameters.h t)) ∧
                    ∀ htop y,
                      y ∈ (F.metric base).ball (H.history.forward base ht x)
                        (aXv / Real.sqrt Q) →
                        HEq (closed.forward d htop (E.forward a bottom y)) y := by
  obtain ⟨gH9, tau, K, flV, kB, cnl, hK, geometry⟩ :=
    pKZ P S B cnI
  obtain ⟨c, hc, dE0⟩ := ivX S.apM
  let P44 : aqZ.{u} := ⟨P.m04, P.m13.a4h⟩
  obtain ⟨azj, aIQ, aI8, ht1, bA2, ht2, b0t, radii⟩ :=
    pKy P44 S.apM.agW cnI hK hc
  refine ⟨max gH9 128, tau, azj, aIQ, aI8, flV.trans_le (le_max_left _ _),
    kB, cnl, ht1, bA2, ht2, b0t, fun cnJ => ?_⟩
  obtain ⟨A, cTo, cCh, hRA, eVh, hA, cSW, a5R, dE1, included⟩ :=
    radii cnJ
  have agt : 0 < A := by linarith [S.n5.s9.radius_pos]
  obtain ⟨fm1, d8w, _hetaRHalf, cIr⟩ := dE0 A agt aIQ ht2
  let adu := min cTo fm1
  refine ⟨A, adu, hRA, eVh, hA, lt_min cSW d8w,
    (min_le_left _ _).trans a5R, ?_⟩
  intro eta jh auU nO aqL akr
  obtain ⟨cTp, eco, cCo, eUX⟩ :=
    ivY S p hp nO aqL akr A eta aIQ agt jh
      (by linarith only [ht1, bA2]) ht2
  let dmX := B.delta S.setup.n5 S.constants
  let cutoff := min cTp (min cCh (min (1 / 2) dmX))
  have aix : 0 < cutoff :=
    lt_min eco (lt_min dE1 (lt_min (by norm_num) (B.avI _ _)))
  have cCr : cutoff ≤ cTp := min_le_left _ _
  have fXy : cutoff ≤ cCh := (min_le_right _ _).trans (min_le_left _ _)
  have fXz : cutoff ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have bkA : cutoff ≤ dmX :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨cutoff, aix, cCr.trans cCo, ?_⟩
  intro F O hH old aGd ab5 next overlap W H base Q a ht hBase aAE aCi
    aXo ha x jg E agZ
  dsimp only
  intro hT hn i contact kS hcap
  have cJU : a < 0 := ha.2
  have hQ := E.iO
  have cJ1 : 128 ≤ Q := (le_max_right _ _).trans aAE
  have dbp : 0 < base :=
    (show 0 < wO p.i by unfold wO; positivity).trans_le hBase.1
  have awR : F.n5 = S.setup.n5 := by
    rw [old.alW, hp.ayk]
  have z5 : F.n5 = S.n5 :=
    awR.trans S.brb
  have oQ : F.parameters.epsilon = S.setup.epsilon := by rw [old.aaX, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [old.C_eq, hp.ayk]
  have lZY : ∀ t ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ B.delta S.setup.n5 S.constants := by
    intro t ht'
    exact (overlap t ⟨ht'.1, ⟨ht'.2.1, ht'.2.2.trans_le hH⟩⟩).trans bkA
  have apj := geometry p F O awR old.aZ0 oQ hC W H ht hBase
    ((le_max_left _ _).trans aAE) aCi ab5 aXo lZY ha x jg E agZ
  have gH0 : a ∈ Ico (-1 : ℝ) 0 := ⟨by linarith only [ha.1, cnl], ha.2⟩
  let raw := O.ecp base dbp hBase.2.le
  let dqA : apF p F raw := old.cnD hBase.2.le
  let short := raw.aUS dqA.alW
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq short.anT S.apM.agW.flow :=
    (Proofs.wI.b2q raw dqA.alW).trans bjw
  let t := base + a / Q
  have ecD : t < base := add_lt_of_neg_right _ (div_neg_of_neg_of_pos cJU hQ)
  have iw1 : t ∈ Ico (base - 1 / Q) base := by
    refine ⟨?_, ecD⟩
    have hdiv := div_le_div_of_nonneg_right gH0.1 hQ.le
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
    gH0 (H.history.forward base ht x) E agZ
    (fun s hs y hy => (apj s hs y hy).1)
    (fun y hy v => ((apj a ⟨le_rfl, cJU.le⟩ y hy).2.2 v).2)
    hT i contact kS hcap ju eta jh (auU.trans (min_le_left _ _)) ?_ aSc
  intro J V f initial comparison s hs hst z hz
  exact cIr F z5 short oq t hT hn i J V f initial
    (Proofs.je.ivQ jh
      (auU.trans (min_le_right _ _)) comparison) hh s hs hst z hz
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem xDV
    {g0 : k5} (standard : agj g0)
    {theta A v gamma : ℝ} (lX : theta < 1) (hA : 0 < A)
    (hv : v ∈ Icc 0 theta) {z : cZ}
    (N : a6W standard.atlas standard.flow v gamma z
      (Ioc (-(1 + gamma)) 0))
    (E : d9 (standard.flow.metric v)) (hge : gamma ≤ E.epsilon)
    (hmap : E.cO = N.patch.coordinate)
    (aeS : E.connection = standard.flow.connection v) (hcenter : E.center = z)
    (hsource : E.carrier ⊆ g0.metric.ball 0 A) :
    ∃ adu delta : ℝ, ∃ V : Set cZ,
      0 < adu ∧ 0 < delta ∧ IsOpen V ∧ z ∈ V ∧ V ⊆ g0.metric.ball 0 A ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (_comparison : atT F S A eta e initial.chart)
        (_hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J),
      s ≤ theta → Icc 0 s ⊆ J → |s - v| < delta → ∀ z' ∈ V,
      ∃ N' : bfY F (t + s / ((F.parameters.h t)⁻¹ ^ 2)) E.epsilon,
        N'.b9.center = e.forward s hs (initial.chart z') := by
  obtain ⟨lambda, gHK, exi, aaY, ivZ, eVd, oq, aar⟩ :=
    xFX standard lX hA hv.2 N E hge hmap hsource
  have hzE : z ∈ E.carrier := hcenter ▸ E.abQ E.aay
  obtain ⟨exf, dqn, V0, exg, cOy, hV0, eOY, xFY, lZT⟩ :=
    xEl standard lX hA hv N (hsource hzE) eVd
  let V := V0 ∩ E.region (-exi) exi
  have hV : IsOpen V := hV0.inter (E.cuS _ _)
  have hzV : z ∈ V := by
    refine ⟨eOY, hzE, ?_⟩
    have hzero : (E.dD z).2 = 0 :=
      (E.ewd hzE).mp (hcenter ▸ E.aay)
    rw [hzero]
    exact ⟨neg_neg_of_pos eVd, eVd⟩
  refine ⟨min gHK exf, min exi dqn, V, lt_min ivZ exg,
    lt_min eVd cOy, hV, hzV, fun x hx => xFY hx.1, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh auU comparison hh
    s hs hst hJ iJ z' hz'
  obtain ⟨hQ, jD, lZy, xFZ, _htimes⟩ :=
    lZT F z5 S hS t hT hn i J U e initial eta jh
      (auU.trans (min_le_right _ _)) comparison hh s hs hst
      (iJ.trans_le (min_le_right _ _)) z' hz'.1
  let q' := (E.dD z').1
  let c := (E.dD z').2
  let jUr := (standard.flow.connection v).aF z'
  let Q := (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
    (aXu e initial comparison s hs z')
  let rho := (F.parameters.h t) ^ 2 * Q
  have hc : |c| < exi := abs_lt.mpr hz'.2.2
  have hpoint : E.cO (q', c) = z' :=
    (PoincareMT.d9.brh.aif E) hz'.2.1
  obtain ⟨_, hshift, jUs⟩ := oq v jUr c
    (by simpa only [sub_self, abs_zero] using eVd) xFZ hc
  have hdomain : ∀ r ∈ Ioo (-E.epsilon⁻¹) E.epsilon⁻¹,
      lambda * r + c ∈ Ioo (-E.epsilon⁻¹) E.epsilon⁻¹ := by
    intro r hr
    exact dE2 E.epsilon_pos aaY hshift
      ⟨hr.1.le, hr.2.le⟩
  have hscalar : 0 < E.connection.aF (E.cO (q', c)) := by
    rw [aeS, hpoint]
    exact lZy
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by constructor <;> norm_num
  have xF0 : acF E.epsilon 0 (fun p a b =>
      jUr * awJ lambda c
        (oP (standard.flow.metric v) E.cO) p a b) := by
    simpa only [zero_div, add_zero] using
      (show acF E.epsilon 0 (fun p a b =>
        jUr * awJ lambda c
          (oP (standard.flow.metric (v + 0 / jUr))
            E.cO) p a b) from
        ⟨jUs.1 0 hzero, jUs.2.choose,
          jUs.2.choose_spec.1, jUs.2.choose_spec.2 0 hzero⟩)
  have lZ : acF E.epsilon 0 (fun p a b =>
      E.connection.aF (E.cO (q', c)) *
        oP (standard.flow.metric v)
          (E.cO ∘ ayO lambda c) p a b) := by
    apply xF0.congr_cylinder
    intro p hp a b
    rw [lY7 E lambda c (hdomain p.2 hp), aeS, hpoint]
  let E' := fXM E E.epsilon_pos E.aiJ aaY.1
    hdomain q' hscalar lZ
  have hepsilon : E'.epsilon = E.epsilon := rfl
  have bdS : E'.center = z' := by
    change E.cO (q', c) = z'
    exact hpoint
  have apV : E'.cO = E.cO ∘ ayO lambda c := rfl
  have pK5 : E.carrier ⊆ F.n5.metric.ball 0 A := by
    rw [z5]
    exact hsource
  have aUu : E'.carrier ⊆ F.n5.metric.ball 0 A := by
    intro x hx
    exact pK5 hx.1
  obtain ⟨lB, acg⟩ := aar F z5 S hS t hT hn i J U e initial
    eta jh (auU.trans (min_le_left _ _)) comparison hh s rho c hst hJ
    (iJ.trans_le (min_le_left _ _)) jD hc
  have cej : aiP E'.epsilon (Icc (-1 : ℝ) 0)
      (cJ2 e initial comparison hh E'
        (fun u : ℝ => s + u / rho) lB rho 1 0) := by
    rw [hepsilon]
    apply acg.congr_cylinder
    intro u hu p hp a b
    exact (xCL e initial comparison hh E E' pK5
      (fun u : ℝ => s + u / rho) lB rho lambda c aaY hshift
      apV u hu hp a b).symm
  have hQ' : 0 < (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
      (aXu e initial comparison s hs E'.center) := by
    rw [bdS]
    exact hQ
  have cui : MapsTo
      (fun u : ℝ => s + u / ((F.parameters.h t) ^ 2 *
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (aXu e initial comparison s hs E'.center)))
      (Icc (-1 : ℝ) 0) J := by
    rw [bdS]
    exact lB
  have xF1 : aiP E'.epsilon (Icc (-1 : ℝ) 0)
      (cJ2 e initial comparison hh E'
        (fun u : ℝ => s + u / ((F.parameters.h t) ^ 2 *
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (aXu e initial comparison s hs E'.center))) cui
        ((F.parameters.h t) ^ 2 *
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (aXu e initial comparison s hs E'.center)) 1 0) := by
    have aC5 : (F.parameters.h t) ^ 2 *
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (aXu e initial comparison s hs E'.center) = rho := by
      rw [bdS]
    have aap (gIb : ℝ) (heq : gIb = rho)
        (xF2 : MapsTo (fun u : ℝ => s + u / gIb) (Icc (-1 : ℝ) 0) J) :
        aiP E'.epsilon (Icc (-1 : ℝ) 0)
          (cJ2 e initial comparison hh E'
            (fun u : ℝ => s + u / gIb) xF2 gIb 1 0) := by
      subst gIb
      exact cej
    exact aap _ aC5 cui
  obtain ⟨N', hN'⟩ := xFN e initial comparison hh
    E' aUu s hs hQ' cui xF1
  refine ⟨N', ?_⟩
  simpa only [bdS, iwp] using hN'
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
private theorem xHA {F : kW.{u}} {s t : ℝ}
    {x : (F.slice s).carrier} {y : (F.slice t).carrier}
    (hst : s = t) (hxy : HEq x y) :
    (F.connection s).aF x = (F.connection t).aF y := by
  cases hst
  cases hxy
  rfl
theorem xCe
    {F : kW.{u}} {T : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    (old : bPS F T hT i)
    (cQ : F.parameters.delta T ≤ 1 / 200)
    {base Q u B : ℝ} (hQ : 0 < Q) (hu : u ∈ Ioo (-1 : ℝ) (-1 / 2)) (hB : 0 < B) :
    let N := ((F.event T hT).vP i).b9
    let q := N.scale⁻¹ ^ 2
    let H := Q / q
    let c := H * (u + 1 / 2)
    let shift := -(Q * (base - T)) - H / 2
    let phi := fun s : ℝ => -1 / 2 + s / H
    let V := N.region (-B) B
    c < 0 ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ s ∈ Icc c 0, phi s ∈ Ioo (-1 : ℝ) 0) ∧
      ∃ e0 : rJ F (F.event T hT).terminal
          (base + shift / Q) Q (Icc c 0) V,
        (∀ s (hs : s ∈ Icc c 0) (z8 : phi s ∈ Ioo (-1 : ℝ) 0),
          (⟨(base + shift / Q) + s / Q, e0.forward s hs⟩ :
            (t : ℝ) × ((F.event T hT).terminal.carrier → (F.slice t).carrier)) =
            ⟨T + phi s / q, old.cylinder.forward (phi s) z8⟩) ∧
        ∀ hs x, x ∈ V → (F.connection ((base + shift / Q) + c / Q)).aF
          (e0.forward c hs x) ≤ 2 * q := by
  let N := ((F.event T hT).vP i).b9
  let q := N.scale⁻¹ ^ 2
  let H := Q / q
  let c := H * (u + 1 / 2)
  let shift := -(Q * (base - T)) - H / 2
  let phi := fun s : ℝ => -1 / 2 + s / H
  let V := N.region (-B) B
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr N.iO)
  have hH : 0 < H := div_pos hQ hq
  have hc : c < 0 := mul_neg_of_pos_of_neg hH (by linarith only [hu.2])
  have bKZ : phi c = u := by
    dsimp only [phi, c]
    rw [mul_div_cancel_left₀ _ hH.ne']
    ring
  have aW0 : phi 0 = -1 / 2 := by simp only [phi, zero_div, add_zero]
  have hmono : StrictMono phi := by
    intro s t hst
    have h := (div_lt_div_iff_of_pos_right hH).mpr hst
    dsimp only [phi]
    linarith only [h]
  have hmem : MapsTo phi (Icc c 0) (Ioo (-1 : ℝ) 0) := by
    intro s hs
    have hlo := hmono.monotone hs.1
    have hhi := hmono.monotone hs.2
    rw [bKZ] at hlo
    rw [aW0] at hhi
    exact ⟨hu.1.trans_le hlo, by linarith only [hhi]⟩
  have lB : ∀ s ∈ Icc c 0,
      (base + shift / Q) + s / Q = T + phi s / q := by
    intro s _hs
    dsimp only [shift, phi, H]
    field_simp [hQ.ne', hq.ne']
    ring
  have hsub : V ⊆ N.carrier := fun _ hx => hx.1
  let e := old.cylinder.restrict (Subset.refl (Ioo (-1 : ℝ) 0)) ordConnected_Ioo hsub
  let e0 := Proofs.je.bm9 e hQ ordConnected_Icc phi hmem
    (hmono.strictMonoOn _) lB
  have hcenter : N.center ∈ N.carrier := N.abQ N.aay
  have ju : (N.dD N.center).2 = 0 :=
    (N.ewd hcenter).mp N.aay
  have d8z : N.center ∈ V :=
    ⟨hcenter, by rw [ju]; exact ⟨neg_neg_of_pos hB, hB⟩⟩
  have yA (s : ℝ) (hs : s ∈ Icc c 0) (x : (F.event T hT).terminal.carrier) :
      HEq (e0.forward s hs x) (old.cylinder.forward (phi s) (hmem hs) x) :=
    Proofs.je.bo7 e hQ ordConnected_Icc phi hmem
      (hmono.strictMonoOn _) lB s hs x
  refine ⟨hc, N.cuS _ _, ⟨N.center, d8z⟩, hmem, e0, ?_, ?_⟩
  · intro s hs z8
    apply Sigma.ext (lB s hs)
    apply Function.hfunext rfl
    intro x y hxy
    cases hxy
    exact yA s hs x
  · intro hs x hx
    have htime : (base + shift / Q) + c / Q = T + u / q := by
      rw [lB c ⟨le_rfl, hc.le⟩, bKZ]
    have huI : u ∈ Ioo (-1 : ℝ) 0 := ⟨hu.1, by linarith only [hu.2]⟩
    have z8 : ∀ s (hs : s ∈ Ioo (-1 : ℝ) 0), s = u →
        HEq (old.cylinder.forward s hs x) (old.cylinder.forward u huI x) := by
      intro s hs hsu
      subst s
      rfl
    have heq := (yA c ⟨le_rfl, hc.le⟩ x).trans (z8 _ _ bKZ)
    rw [xHA htime heq]
    exact (xAI hT i old cQ u huI hx.1).2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {g : RiemannianMetric 3 C.carrier} (N : d9 g)
  {origin scale : ℝ} {I : Set ℝ}
  (e : rJ F C origin scale I N.carrier)
theorem pJe (q : aZ) (c : ℝ) :
    aku N q 0 (lN.wP.symm (0, c)) =
      N.cO (q, c) := by
  have lC : aw9 q 0 (lN.wP.symm (0, c)) =
      (q, c) := by
    change ((chartAt E2 q).symm (lN.wP
      (lN.wP.symm (0, c))).1,
      (lN.wP (lN.wP.symm (0, c))).2 + 0) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, add_zero]
    apply Prod.ext
    · rw [← aVm q]
      exact (chartAt E2 q).left_inv (mem_chart_source E2 q)
    · rfl
  exact congrArg N.cO lC
theorem pJn (s : ℝ) (hs : s ∈ I)
    {x : (F.slice (origin + s / scale)).carrier}
    (hx : x ∈ e.forward s hs '' N.carrier) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun y => (N.dD (e.inverse s hs y)).2) x := by
  let chart := aWD e N.rO s hs
  have hi := (e.yF s hs).contMDiffAt (chart.open_target.mem_nhds hx)
  have hmem : e.inverse s hs x ∈ N.carrier := chart.map_target hx
  exact (dEf N hmem).snd.comp x hi
theorem xAi (s : ℝ) (hs : s ∈ I)
    (q : aZ) {p : E} (hp : p ∈ aL0 N 0) :
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ aku N q 0) p).IsInvertible := by
  let chart := aWD e N.rO s hs
  have hmem := chI N q 0 hp
  have yI := (e.aa6 s hs).contMDiffAt (N.rO.mem_nhds hmem)
  have baO := a9g N q 0 hp
  have hi : (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (aku N q 0 p)).IsInvertible :=
    ⟨(chart.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hmem).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  rw [mfderiv_comp p (yI.mdifferentiableAt (by simp))
    (baO.mdifferentiableAt (by simp))]
  exact hi.comp (chv N q 0 hp)
theorem xAj (s : ℝ) (hs : s ∈ I)
    (q : aZ) {p : E} (hp : p ∈ aL0 N 0) (v : E) :
    let f := e.forward s hs ∘ aku N q 0
    mvfderiv (𝓡 3) (fun y => (N.dD (e.inverse s hs y)).2) (f p)
      (mfderiv (𝓡 3) (𝓡 3) f p v) = ahr v := by
  let f := e.forward s hs ∘ aku N q 0
  let height := fun y => (N.dD (e.inverse s hs y)).2
  have hmem := chI N q 0 hp
  have htarget : f p ∈ e.forward s hs '' N.carrier := mem_image_of_mem _ hmem
  have ju := pJn N e s hs htarget
  have yI := (e.aa6 s hs).contMDiffAt (N.rO.mem_nhds hmem)
  have hf := yI.comp p (a9g N q 0 hp)
  have heq : height ∘ f =ᶠ[𝓝 p] ahr := by
    filter_upwards [(bjo N 0).mem_nhds hp] with y hy
    change (N.dD (e.inverse s hs
      (e.forward s hs (aku N q 0 y)))).2 = ahr y
    rw [e.tA s hs (chI N q 0 hy)]
    change (N.dD (N.cO (aw9 q 0 y))).2 = _
    rw [bPV N (aw9 q 0 y) ⟨mem_univ _, hy⟩]
    exact add_zero _
  have hderiv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (height ∘ f) p =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ahr p := heq.mfderiv_eq
  have hL : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ahr p = ahr := by
    rw [mfderiv_eq_fderiv, ahr.hasFDerivAt.fderiv]
  rw [mfderiv_comp p (ju.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)), hL] at hderiv
  exact congrArg (fun A => A v) hderiv
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xFK
    (P : aBn.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C) {A : ℝ} (hA : 0 < A) :
    ∃ Q0 fnu K : ℝ, 0 < Q0 ∧ 0 < fnu ∧ fnu ≤ 1 ∧ 0 < K ∧
      ∀ tau : ℝ, 0 < tau → tau ≤ fnu →
      ∀ (p : afC S.constants) (F : kW.{u})
        (O : adG F),
      F.n5 = S.setup.n5 → F.aj5 = S.constants →
      F.parameters.epsilon = S.setup.epsilon → F.parameters.C = S.setup.C →
      ∀ (W : al9 F) (H : apc W)
        {base Q r : ℝ} (ht : base ∈ H.generalized.interval),
      base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → r⁻¹ ^ 2 ≤ Q →
      ai7 F →
      apl F (abg O ∩ Iio base) r →
      (∀ t ∈ abg O ∩ Ico (wO (p.i - 1)) O.H,
        F.parameters.delta t ≤ B.delta S.setup.n5 S.constants) →
      ∀ x : (H.generalized.slice base).carrier,
      H.generalized.scalar ⟨base, x⟩ = Q →
        (∃ e : rJ F (F.slice base) base Q (Icc (-tau) 0)
            ((F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)),
          (∀ hs y,
            y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
              HEq (e.forward 0 hs y) y) ∧
          ∀ s hs y,
            y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
              (F.connection (base + s / Q)).iQ
                (e.forward s hs y) ≤ K * Q) ∨
        ∃ (a : ℝ) (ha : a ∈ Icc (-tau) 0),
          ∃ e : rJ F (F.slice base) base Q (Icc a 0)
              ((F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)),
            (∀ hs y,
              y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
                HEq (e.forward 0 hs y) y) ∧
            ∃ hT : base + a / Q ∈ F.lG,
              ∀ [Nonempty (F.slice (base + a / Q)).carrier],
                ∃ i : Fin (F.event (base + a / Q) hT).w6,
                  (e.forward a ⟨le_rfl, ha.2⟩ ''
                      (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) ∩
                    ((F.event (base + a / Q) hT).caps i).carrier).Nonempty := by
  obtain ⟨gH9, fnu, K, flV, fX4, jUo, hK, geometry⟩ :=
    pKZ P S B hA.le
  refine ⟨max gH9 192, fnu, K, flV.trans_le (le_max_left _ _),
    fX4, jUo, hK, ?_⟩
  intro tau kB tO p F O awR aPY bm6 hC W H base Q r ht
    hBase aAE aCi awX auz aGp x jg
  have pK0 : gH9 ≤ Q := (le_max_left _ _).trans aAE
  have xFL : 192 ≤ Q := (le_max_right _ _).trans aAE
  have hQ : 0 < Q := flV.trans_le pK0
  have cnl : tau ≤ 1 := tO.trans jUo
  have hJ : Icc (base - 2 * tau / Q) base ⊆ F.vO :=
    lW4 p O hBase (by positivity)
      (by linarith only [cnl, xFL])
  obtain ⟨U, hU, p0, _hp0, ecA⟩ :=
    xDz H ht hQ kB
      (by positivity : 0 < A / 6) hJ (H.history.forward base ht x)
  have bCl : (U : Set (F.slice base).carrier) =
      (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) := by
    simpa only [show 6 * (A / 6) = A by ring] using hU
  have oD : (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) ⊆ U :=
    bCl.symm.subset
  rcases ecA with ⟨htime, d, hid, _hcover⟩ | ⟨a, ha, e, agZ, hT, hcap⟩
  · let e := cu4 H U htime d
    let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
    have agZ := xCV U p0 e h0 hid
    let iw0 := e.restrict (Subset.refl (Icc (-tau) 0)) ordConnected_Icc oD
    have pK1 : ∀ hs y,
        y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
          HEq (iw0.forward 0 hs y) y :=
      fun hs y hy => agZ hs y (oD hy)
    refine Or.inl ⟨iw0, pK1, ?_⟩
    have apj := geometry p F O awR aPY bm6 hC W H ht hBase
      pK0 aCi awX auz aGp
      (show -tau ∈ Ico (-fnu) 0 from ⟨neg_le_neg tO, neg_lt_zero.mpr kB⟩)
      x jg iw0 pK1
    intro s hs y hy
    exact (abs_le.mp (apj s hs y hy).2.1).2
  · let iw0 := e.restrict (Subset.refl (Icc a 0)) ordConnected_Icc oD
    refine Or.inr ⟨a, ha, iw0, fun hs y hy => agZ hs y (oD hy), hT, ?_⟩
    intro hn
    obtain ⟨i, hi⟩ := hcap
    refine ⟨i, ?_⟩
    change (e.forward a ⟨le_rfl, ha.2⟩ ''
      (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) ∩
        ((F.event (base + a / Q) hT).caps i).carrier).Nonempty
    rwa [← bCl]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xwm
    {F : kW.{u}}
    (standard : agj F.n5)
    {t : ℝ} {hT : t ∈ F.lG} [Nonempty (F.slice t).carrier]
    {i : Fin (F.event t hT).w6} {A eta : ℝ} {J : Set ℝ}
    {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F standard.flow A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J)
    (hbase : ∀ y ∈ U, HEq (e.forward 0 hzero y) y)
    (hratio : ∀ z ∈ F.n5.metric.ball 0 A,
      (F.parameters.h t) ^ 2 *
        (F.connection (t + 0 / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (e.forward 0 hzero (initial.chart z)) ≤
        (101 / 100 : ℝ) * (standard.flow.connection 0).aF z)
    {y : (F.slice t).carrier} (hy : y ∈ U) :
    (F.parameters.h t) ^ 2 * (F.connection t).aF y ≤
      (101 / 100 : ℝ) * standard.bf0.bDf := by
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  obtain ⟨z, hz, rfl⟩ := himage.symm ▸ hy
  have hpoint : (⟨t + 0 / ((F.parameters.h t)⁻¹ ^ 2),
      e.forward 0 hzero (initial.chart z)⟩ : Σ s, (F.slice s).carrier) =
      ⟨t, initial.chart z⟩ := Sigma.ext (by simp) (hbase _ hy)
  have hscalar := congrArg
    (fun p : Σ s, (F.slice s).carrier => (F.connection p.1).aF p.2) hpoint
  have h := hratio z hz
  change (F.connection (t + 0 / ((F.parameters.h t)⁻¹ ^ 2))).aF
      (e.forward 0 hzero (initial.chart z)) =
        (F.connection t).aF (initial.chart z) at hscalar
  rw [hscalar] at h
  have z5 : (⟨standard.flow.metric 0, standard.flow.connection 0⟩ :
      Σ g : RiemannianMetric 3 cZ, aO g) =
      ⟨F.n5.metric, F.n5.connection⟩ :=
    Sigma.ext standard.flow.base.aPW standard.flow.base.b6J
  have pHL := congrArg
    (fun p : Σ g : RiemannianMetric 3 cZ, aO g =>
      p.2.aF z) z5
  change (standard.flow.connection 0).aF z =
    F.n5.connection.aF z at pHL
  rw [pHL] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (standard.bf0.fUs z).2 (by norm_num))
theorem xwn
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
        HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x))
    {D h : ℝ} (hD : 0 < D)
    (j4 :
      let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
      let ha : a ∈ Icc a 0 :=
        ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
      h ^ 2 * (F.connection (T + a / 1)).aF
        (E.forward a ha N.b9.center) ≤ (101 / 100 : ℝ) * D) :
    (N.b9.scale⁻¹ ^ 2) * h ^ 2 ≤ 8 * D := by
  let Q := N.b9.scale⁻¹ ^ 2
  have hQ : 0 < Q := N.cylinder.iO
  have ha : -Q⁻¹ ∈ Icc (-Q⁻¹) 0 :=
    ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr hQ).le⟩
  have hcenter : N.b9.center ∈ (U : Set (F.slice T).carrier) := by
    rw [hU]
    exact N.b9.abQ N.b9.aay
  have yJ := xwo P N cQ U hU E agZ hagree
    (-Q⁻¹) ha ⟨N.b9.center, hcenter⟩
  have hcancel : Q * (-Q⁻¹) = -1 := by field_simp
  change |(F.connection (T + -Q⁻¹ / 1)).aF
    (E.forward (-Q⁻¹) ha N.b9.center) / Q - 1 / (1 - Q * (-Q⁻¹))| ≤
      (16 / 5 : ℝ) * epsilon at yJ
  rw [hcancel] at yJ
  norm_num only [sub_neg_eq_add, one_add_one_eq_two] at yJ
  have jG := (xwp hQ cQ yJ).1
  have abK := mul_le_mul_of_nonneg_left jG (sq_nonneg h)
  dsimp only at j4
  change Q * h ^ 2 ≤ 8 * D
  nlinarith only [abK, j4, hD]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
theorem xRb
    {X : Type v} [Nonempty X] (f g : X → ℝ)
    (j4 : BddAbove (range f)) (jG : BddBelow (range f))
    {eta : ℝ} (yJ : ∀ x, |g x - f x| ≤ eta) :
    BddAbove (range g) ∧ BddBelow (range g) ∧
      |sSup (range g) - sSup (range f)| ≤ eta ∧
      |sInf (range g) - sInf (range f)| ≤ eta := by
  obtain ⟨U, hU⟩ := j4
  obtain ⟨L, hL⟩ := jG
  have l2x : BddAbove (range f) := ⟨U, hU⟩
  have eHk : BddBelow (range f) := ⟨L, hL⟩
  have jVu : BddAbove (range g) := by
    refine ⟨U + eta, ?_⟩
    rintro z ⟨x, rfl⟩
    linarith [(abs_le.mp (yJ x)).2, hU (mem_range_self x)]
  have iyk : BddBelow (range g) := by
    refine ⟨L - eta, ?_⟩
    rintro z ⟨x, rfl⟩
    linarith [(abs_le.mp (yJ x)).1, hL (mem_range_self x)]
  have hsu : sSup (range g) ≤ sSup (range f) + eta := by
    apply csSup_le (range_nonempty g)
    rintro z ⟨x, rfl⟩
    linarith [(abs_le.mp (yJ x)).2, le_csSup l2x (mem_range_self x)]
  have fIf : sSup (range f) ≤ sSup (range g) + eta := by
    apply csSup_le (range_nonempty f)
    rintro z ⟨x, rfl⟩
    linarith [(abs_le.mp (yJ x)).1, le_csSup jVu (mem_range_self x)]
  have hin : sInf (range f) - eta ≤ sInf (range g) := by
    apply le_csInf (range_nonempty g)
    rintro z ⟨x, rfl⟩
    linarith [(abs_le.mp (yJ x)).1, csInf_le eHk (mem_range_self x)]
  have hin' : sInf (range g) - eta ≤ sInf (range f) := by
    apply le_csInf (range_nonempty f)
    rintro z ⟨x, rfl⟩
    linarith [(abs_le.mp (yJ x)).2, csInf_le iyk (mem_range_self x)]
  exact ⟨jVu, iyk, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQd
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (hcompact : IsCompact (univ : Set G.limit.rS.carrier))
    {a : ℝ} (ha : 0 < a) (hsec : ∀ x : G.limit.rS.carrier,
      ∀ u v : TangentSpace (𝓡 3) x,
        aO.afl (G.limit.flow.metric 0) x u v →
          a < (G.limit.flow.connection 0).oH x u v)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop,
      let f := bll G F R k
      let D := M13.aol
        ((F (G.subsequence k)).connection
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      let old := range (fun x : G.limit.rS.carrier =>
        (G.limit.flow.connection 0).aF x ^ (-1 / 2 : ℝ))
      let new := range (fun y : f.target => D.aF y.val ^ (-1 / 2 : ℝ))
      G.exhaustion.space k = univ ∧
        f.target = connectedComponent (f G.limit.base) ∧
        BddAbove new ∧ BddBelow new ∧
        |sSup new - sSup old| ≤ eta ∧ |sInf new - sInf old| ≤ eta := by
  let : CompactSpace G.limit.carrier.carrier := isCompact_univ_iff.mp hcompact
  let : CompactSpace G.limit.rS.carrier := isCompact_univ_iff.mp hcompact
  let : Nonempty G.limit.rS.carrier := ⟨G.limit.base⟩
  let r0 := fun x : G.limit.rS.carrier =>
    (G.limit.flow.connection 0).aF x ^ (-1 / 2 : ℝ)
  have hpos (x : G.limit.carrier.carrier) :
      0 < (G.limit.flow.connection 0).aF x :=
    (mul_pos (by norm_num : (0 : ℝ) < 6) ha).trans
      (gG8 (G.limit.flow.connection 0) x a (hsec x))
  have afe : Continuous r0 :=
    (nD.atH (G.limit.flow.connection 0)).continuous.rpow_const
      (fun x => Or.inl (hpos x).ne')
  have hbounded : BddAbove (range r0) ∧ BddBelow (range r0) :=
    ⟨(isCompact_range afe).bddAbove, (isCompact_range afe).bddBelow⟩
  have hconv := xQV G P F R hcompact ha hsec
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv eta jh,
    l2y G F R hcompact] with k hk kL
  let f := bll G F R k
  let D := M13.aol
    ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let r := fun x : G.limit.rS.carrier => D.aF (f x) ^ (-1 / 2 : ℝ)
  have yJ (x : G.limit.rS.carrier) : |r x - r0 x| ≤ eta := by
    have he : |r0 x - r x| < eta := by
      simpa only [Real.dist_eq] using hk x (mem_univ x)
    rw [abs_sub_comm] at he
    exact he.le
  have hext := xRb r0 r
    hbounded.1 hbounded.2 yJ
  have hsource : f.source = univ :=
    (ddH _ _ _ _ _ _).trans kL.1
  have hrange : range r = range (fun y : f.target => D.aF y.val ^ (-1 / 2 : ℝ)) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨f x, f.map_source (hsource ▸ mem_univ x)⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨f.toPartialEquiv.symm y.val, ?_⟩
      exact congrArg (fun z => D.aF z ^ (-1 / 2 : ℝ))
        (f.toPartialEquiv.right_inv y.property)
  rw [hrange] at hext
  exact ⟨kL.1, kL.2 0
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
    (dU0 G k), hext⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
private theorem xQ5
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {D : l5.{u}}
    {g : RiemannianMetric 3 D.carrier} (N : d9 g) (hNs : N.scale = 1)
    {origin Q C : ℝ}
    (raw : abI H.generalized D origin Q (Ioc (-1 : ℝ) 0) N.carrier)
    (q : H.generalized.point) (hq : q.1 ∈ H.generalized.interval)
    (hbase : raw.aaF 0 (by constructor <;> norm_num) N.center = q)
    (hQ : Q = H.generalized.scalar q)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (avJ raw N.cO)) :
    ajR F q.1 (H.history.forward q.1 hq q.2) N.epsilon C := by
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have hc : N.center ∈ N.carrier := N.abQ N.aay
  have htime (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
      origin + s / Q ∈ H.generalized.interval :=
    (H.generalized.aXf _).mp ⟨raw.forward s hs N.center⟩
  obtain ⟨e, hmap, d7⟩ := H.ecm D origin Q
    (Ioc (-1 : ℝ) 0) N.carrier ordConnected_Ioc N.rO htime raw
  have aar : (F.connection (origin + 0 / Q)).aF
      (e.forward 0 hzero N.center) = Q := by
    rw [hmap 0 hzero N.center hc, H.aBH]
    exact (congrArg H.generalized.scalar hbase).trans hQ.symm
  have xQ6 : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (azP e N.cO) := by
    apply acg.congr_cylinder
    intro s hs z hz v w
    simp only [avJ, azP, dif_pos hs]
    exact (d7 s hs (N.cO z)
      (N.a4z hz)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w)).symm
  obtain ⟨S, hSc⟩ := xQ7 N hNs e aar xQ6
  have c2S : ajR F (origin + 0 / Q)
      (e.forward 0 hzero N.center) N.epsilon C := ajR.b9 S hSc
  have hpoint := gIG raw N.rO H.history
    0 hzero (htime 0 hzero) N.center q hq hbase
  have lC : cCx raw N.rO H.history
      0 hzero (htime 0 hzero) N.center = e.forward 0 hzero N.center :=
    (hmap 0 hzero N.center hc).symm
  rw [lC] at hpoint
  exact (congrArg (fun p : (t : ℝ) × (F.slice t).carrier =>
    ajR F p.1 p.2 N.epsilon C) hpoint).mp c2S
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
variable (G : ab9
  (aDa F W history zG ajo
    ajD al4 alf) (acV ⊤))
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qc (Qa ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance : Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance : Qh G.limit.carrier.carrier := G.limit.carrier.measurableSpace
private local instance : Qn G.limit.carrier.carrier := G.limit.carrier.borelSpace
private local instance : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
private local instance : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
private local instance : SecondCountableTopology G.limit.carrier.carrier :=
  G.limit.carrier.abd
private local instance : Qe G.limit.carrier.carrier := G.limit.connectedSpace
theorem xQS
    (P : alX.{u}) {kappa epsilon C : ℝ}
    (A : cS4 G.limit kappa)
    (N : amh A.certificate.solution 0 epsilon)
    (hcenter : N.center = G.limit.base) :
    ∀ᶠ k in atTop,
      ajR (F (G.subsequence k)) (zG (G.subsequence k))
        ((history (G.subsequence k)).history.forward (zG (G.subsequence k))
          (ajo (G.subsequence k)) (ajD (G.subsequence k))) epsilon C := by
  obtain ⟨N0, hNe, hNc, _hND, hNs, K, hK, hNK, acg⟩ :=
    xQn G.limit A N hcenter
  have hJI : Icc (-1 : ℝ) 0 ⊆ acV ⊤ := by
    rw [A.domain_eq]
    exact fun _ hs => hs.2
  filter_upwards [xQ8 G P hJI
    N0 hK hNK acg] with k hk
  have hunit : Ioc (-1 : ℝ) 0 ⊆ Icc (-G.exhaustion.time k) 0 :=
    Ioc_subset_Icc_self.trans hk.1
  have oD : N0.carrier ⊆ G.exhaustion.space k := hNK.trans hk.2.1
  let raw : abI (history (G.subsequence k)).generalized
      G.limit.rS (zG (G.subsequence k)) ((V).scale (G.subsequence k))
      (Ioc (-1 : ℝ) 0) N0.carrier := (G.embedding k).restrict hunit oD
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have hbase : raw.aaF 0 hzero N0.center = (V).base (G.subsequence k) := by
    change (G.embedding k).aaF 0 (hunit hzero) N0.center = (V).base (G.subsequence k)
    rw [hNc]
    exact G.ay7 k (hunit hzero)
  have xQ9 : aiP N0.epsilon (Ioc (-1 : ℝ) 0)
      (avJ raw N0.cO) := by
    apply hk.2.2.congr_cylinder
    intro s hs z _hz v w
    simp only [avJ,
      dif_pos hs, dif_pos (hunit hs)]
    rfl
  rw [← hNe]
  exact xQ5 (history (G.subsequence k))
    (D := G.limit.rS) (g := G.limit.flow.metric 0) N0 hNs
    (origin := zG (G.subsequence k)) (Q := (V).scale (G.subsequence k)) raw
    ((V).base (G.subsequence k)) (ajo (G.subsequence k)) hbase rfl xQ9
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xRo
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {T K D : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hD : 0 ≤ D) :
    ∃ azj aIQ aI8 : ℝ,
      1 / 2 < azj ∧ azj < aIQ ∧ aIQ < 1 ∧
      S.n5.s9.radius + 5 < aI8 ∧
      ∀ cnJ : ℝ, ∃ A adu : ℝ,
        cnJ < A ∧ aI8 < A ∧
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
          ∀ {base Q : ℝ}, base ∈ Ico (wO p.i) O.H →
            64 * (T + 1) ≤ Q →
            apl F (abg O ∩ Iio base) nO →
          ∀ (C : l5.{u}) {U : Set C.carrier} (_hU : IsOpen U)
            {a : ℝ} (ha : a ∈ Ico (-T) 0),
          ∀ E : rJ F C base Q (Icc a 0) U,
            (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
              (F.connection (base + s / Q)).aF (E.forward s hs x) ≤ K * Q) →
            let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
            let t := base + a / Q
            let d := (base - t) / (F.parameters.h t) ^ 2
            ∀ (aAm : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
            ∀ (i : Fin (F.event t aAm).w6) (contact : C.carrier),
              contact ∈ U → E.forward a bottom contact ∈ ((F.event t aAm).caps i).carrier →
              (∀ x ∈ U, (F.metric t).edist (E.forward a bottom contact)
                (E.forward a bottom x) ≤ ENNReal.ofReal (D / Real.sqrt Q)) →
              0 < d ∧ d < azj ∧
                ∃ closed : rJ F (F.slice t) t
                    ((F.parameters.h t)⁻¹ ^ 2) (Icc 0 d)
                    ((F.metric t).ball ((F.event t aAm).caps i).tip
                      (A * F.parameters.h t)),
                  ∃ initial : asT F t aAm i A,
                    atT F
                      (O.aUS old.alW).anT
                      A eta closed initial.chart ∧
                    (∀ hs z, z ∈ (F.metric t).ball ((F.event t aAm).caps i).tip
                      (A * F.parameters.h t) → HEq (closed.forward 0 hs z) z) ∧
                    (∀ x ∈ U, E.forward a bottom x ∈
                      (F.metric t).ball ((F.event t aAm).caps i).tip
                        (aI8 * F.parameters.h t)) ∧
                    (∀ x ∈ U, E.forward a bottom x ∈
                      (F.metric t).ball ((F.event t aAm).caps i).tip
                        (A * F.parameters.h t)) ∧
                    ∀ htop hzero x, x ∈ U →
                      HEq (closed.forward d htop (E.forward a bottom x))
                        (E.forward 0 hzero x) := by
  obtain ⟨c, hc, dE0⟩ := ivX S.apM
  let P44 : aqZ.{u} := ⟨P.m04, P.m13.a4h⟩
  obtain ⟨azj, aIQ, aI8, ht1, bA2, ht2, b0t, radii⟩ :=
    xRj P44
      S.apM.agW hT hK hD hc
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
  intro F O hH old aGd ab5 next overlap base Q hBase aN1 aXo
    C U hU a ha E hscalar
  dsimp only
  intro aAm hn i contact kS hcap azo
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
  have iw1 : t ∈ Ico (base - T / Q) base := by
    refine ⟨?_, ecD⟩
    have hdiv := div_le_div_of_nonneg_right ha.1 hQ.le
    simp only [neg_div] at hdiv
    dsimp only [t]
    linarith only [hdiv]
  have bDs := iwL p hBase hT aN1
    (le_refl Q) (by norm_num : (0 : ℝ) ≤ 1) iw1
    (show t ∈ Icc (t - 0 / Q) t by simp)
  have caps := eUX F O hH old aGd ab5 (next.bwg cCr)
    (fun t ht => (overlap t ht).trans cCr) base dbp hBase.2.le aXo
  have fm2 : t ∈ abg raw := ⟨bDs.1.1, ecD⟩
  have aSc : bJn F short t aAm i A eta aIQ :=
    caps t aAm fm2 bDs.2.1 i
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
    C hU ha E hscalar aAm i contact kS hcap azo ju eta jh
    (auU.trans (min_le_left _ _)) ?_ aSc
  intro J V f initial comparison s hs hst z hz
  exact cIr F z5 short oq t aAm hn i J V f initial
    (Proofs.je.ivQ jh
      (auU.trans (min_le_right _ _)) comparison) hh s hs hst z hz
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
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
private local instance afgU : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afgV : Qc
    (Qa ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afgW : Qd (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xOn
    (P : alX.{u}) (hH : 0 < H) (hfinite : H ≠ ⊤) {epsilon C : ℝ}
    (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (eUN : epsilon ≤ 1 / 200) (hC : 0 < C)
    (bli : ∀ k, (F k).parameters.epsilon = epsilon ∧ (F k).parameters.C = C)
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    {B0 : ℝ} (yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0)
    (amp : ¬Qf (univ : Set G.limit.carrier.carrier)) :
    ∃ (y : G.limit.carrier.carrier) (K : ℝ), 0 < K ∧
      ∀ t ∈ acV H, (G.limit.flow.connection t).aF y ≤ K := by
  classical
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  let : Qe G.limit.carrier.carrier := G.limit.connectedSpace
  let : Qh G.limit.carrier.carrier := G.limit.carrier.measurableSpace
  let : Qn G.limit.carrier.carrier := G.limit.carrier.borelSpace
  let D := 80 * H.toReal * Real.sqrt (max 1 (3 * B0))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨y, z, d, hd, hoy, hyz, hoz⟩ := xOo
    (G.limit.flow.metric 0) (G.limit.complete 0 G.limit.zero_mem) amp G.limit.base hD
  suffices ∃ K : ℝ, 0 < K ∧ ∀ t ∈ acV H,
      (G.limit.flow.connection t).aF y ≤ K from
    by obtain ⟨K, hK, hbound⟩ := this; exact ⟨y, K, hK, hbound⟩
  by_contra! hnot
  have hbad (n : ℕ) : ∃ t ∈ acV H,
      max ((n : ℝ) + 1) (3 * B0 + 1) <
        (G.limit.flow.connection t).aF y :=
    hnot _ (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  choose t ht abo using hbad
  have tW (n : ℕ) : 1 < (G.limit.flow.connection (t n)).aF y := by
    have hn := (le_max_left ((n : ℝ) + 1) (3 * B0 + 1)).trans_lt (abo n)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hzero : (G.limit.flow.connection 0).aF y ≤ 3 * B0 :=
    ((G.limit.flow.connection 0).b82 y).trans
      (mul_le_mul_of_nonneg_left (yP y) (by norm_num))
  have abH (n : ℕ) : t n < 0 := by
    apply lt_of_le_of_ne (ht n).1
    intro fWr
    have hn := (le_max_right ((n : ℝ) + 1) (3 * B0 + 1)).trans_lt (abo n)
    rw [fWr] at hn
    linarith
  have ach (n : ℕ) : ∃ N : d9 (G.limit.flow.metric (t n)),
      N.connection = G.limit.flow.connection (t n) ∧ N.epsilon = 2 * epsilon ∧
      (G.limit.flow.connection (t n)).aF y ≤
        (4 * max 1 C) * (G.limit.flow.connection (t n)).aF N.center ∧
      (G.limit.flow.metric (t n)).edist y N.center < ENNReal.ofReal
        (4 * C * (G.limit.flow.connection (t n)).aF y ^ (-1 / 2 : ℝ)) := by
    rcases xOp F W history zG ajo
      ajD al4 alf G P hfinite hepsilon cQ eUN hC
      bli nO aCi auz (t n) (ht n) (abH n) y (tW n)
      with h | h
    · exact h
    · exact False.elim (amp h)
  choose N aeS oQ hscalar iJ using ach
  have pN9 : Tendsto
      (fun n => (G.limit.flow.connection (t n)).aF y) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun n => ?_) tendsto_natCast_atTop_atTop
    have hn := (le_max_left ((n : ℝ) + 1) (3 * B0 + 1)).trans_lt (abo n)
    linarith
  have hA : 0 < 4 * max 1 C := mul_pos (by norm_num)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have xOq : Tendsto
      (fun n => (G.limit.flow.connection (t n)).aF (N n).center)
      atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [pN9.eventually_ge_atTop ((4 * max 1 C) * b)] with n hn
    exact le_of_mul_le_mul_left (hn.trans (hscalar n)) hA
  have ckh : Tendsto (fun s : ℝ => s ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have jg : Tendsto (fun n => (N n).scale) atTop (𝓝 0) := by
    apply (ckh.comp xOq).congr'
    filter_upwards [] with n
    dsimp only [Function.comp_apply]
    rw [← aeS n]
    exact (N n).aye.symm
  have xOr (n : ℕ) :
      ((G.limit.flow.metric (t n)).edist y (N n).center).toReal ≤
        4 * C * (G.limit.flow.connection (t n)).aF y ^ (-1 / 2 : ℝ) := by
    have hpos := lt_trans zero_lt_one (tW n)
    simpa only [ENNReal.toReal_ofReal (by positivity :
      0 ≤ 4 * C * (G.limit.flow.connection (t n)).aF y ^ (-1 / 2 : ℝ))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (iJ n).le
  have xOs : Tendsto
      (fun n => ((G.limit.flow.metric (t n)).edist y (N n).center).toReal)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) xOr
    simpa only [mul_zero, Function.comp_apply] using
      (ckh.comp pN9).const_mul (4 * C)
  have hsec (n : ℕ) : (N n).connection.ahW := by
    rw [aeS n]
    intro x
    exact aO.aLF
      (G.limit.flow.connection (t n)) x (G.limit.au2 (t n) (ht n) x)
  exact xOa (G.limit.flow.metric 0)
    (fun n => G.limit.flow.metric (t n)) N (fun n => G.limit.complete (t n) (ht n))
    hsec (by linarith : 2 * epsilon ≤ 1 / 100) oQ G.limit.base y z hD hd hoy hyz hoz
    (fun n x w => pNV P.m04 hH hfinite G.limit yP
      (t n) (ht n) x w) xOs jg
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem l1D
    {A alpha B lambda : ℝ} (hA : 1 ≤ A) (aal : 0 < alpha)
    (hB : 1 ≤ B) (aaY : 0 < lambda) :
    ∃ M : ℝ, 0 < M ∧ 1 ≤ M ∧ 2 * B ≤ M ∧
      ∀ d nO : ℝ, 0 < d → 0 < nO → d ≤ nO ^ 2 / (32 * A) →
        let H := M / d
        let r := lambda / Real.sqrt H
        0 < H ∧ nO⁻¹ ^ 2 ≤ H ∧ 0 < r ∧
          r ≤ (Real.sqrt (alpha * d) / (4 * A)) / 2 ∧
          4 * B / d ≤ 2 * H ∧
          r = lambda * Real.sqrt d / Real.sqrt M := by
  let M := max (2 * B) (max 1 (64 * A ^ 2 * lambda ^ 2 / alpha))
  have ixX : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM : 0 < M := (by linarith only [hB] : 0 < 2 * B).trans_le (le_max_left _ _)
  have hMB : 2 * B ≤ M := le_max_left _ _
  have xLr : 64 * A ^ 2 * lambda ^ 2 ≤ alpha * M := by
    have h := (div_le_iff₀ aal).mp
      ((le_max_right _ _).trans (le_max_right _ _) :
        64 * A ^ 2 * lambda ^ 2 / alpha ≤ M)
    nlinarith only [h]
  have agt : 0 < A := zero_lt_one.trans_le hA
  refine ⟨M, hM, ixX, hMB, ?_⟩
  intro d nO hd aqL aRM
  dsimp only
  have hH : 0 < M / d := div_pos hM hd
  have xLs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have xLt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hr : 0 < lambda / Real.sqrt (M / d) := div_pos aaY (Real.sqrt_pos.mpr hH)
  have ddh : d ≤ nO ^ 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32 * A)).mp aRM
    nlinarith only [h, hA, hd]
  have oW : nO⁻¹ ^ 2 ≤ M / d := by
    calc
      nO⁻¹ ^ 2 = 1 / (nO ^ 2) := by rw [inv_pow, inv_eq_one_div]
      _ ≤ 1 / d := one_div_le_one_div_of_le hd ddh
      _ ≤ M / d := div_le_div_of_nonneg_right ixX hd.le
  have heq : lambda / Real.sqrt (M / d) = lambda * Real.sqrt d / Real.sqrt M := by
    rw [Real.sqrt_div hM.le]
    field_simp
  have aB6 : 8 * A * lambda ≤ Real.sqrt alpha * Real.sqrt M := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt aal.le, Real.sq_sqrt hM.le]
    nlinarith only [xLr]
  have aao : lambda / Real.sqrt (M / d) ≤
      (Real.sqrt (alpha * d) / (4 * A)) / 2 := by
    rw [heq, Real.sqrt_mul aal.le]
    have hid : Real.sqrt alpha * Real.sqrt d / (4 * A) / 2 =
        Real.sqrt alpha * Real.sqrt d / (8 * A) := by ring
    rw [hid]
    apply (div_le_div_iff₀ xLs (by positivity : 0 < 8 * A)).mpr
    have h := mul_le_mul_of_nonneg_right aB6 xLt.le
    nlinarith only [h]
  have hscalar : 4 * B / d ≤ 2 * (M / d) := by
    calc
      4 * B / d = 2 * (2 * B / d) := by ring
      _ ≤ 2 * (M / d) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hMB hd.le) (by norm_num)
  exact ⟨hH, oW, hr, aao, hscalar, heq⟩
theorem pM8
    {K : agd} (p : afC K)
    {F : kW.{u}} {O : adG F}
    {nO T d a : ℝ} (aqL : 0 < nO)
    (akr : nO ≤ p.r (Fin.last p.i))
    (hT : T ∈ Ico (wO p.i) O.H)
    (hd : 0 ≤ d) (aRM : d ≤ nO ^ 2 / 32)
    (ha : a ≤ nO ^ 2 / 624) :
    Icc (T - d - a) (T - d) ⊆
      abg O ∩ Ici (wO (p.i - 1)) := by
  have acR := lVA p aqL akr hT.1
    (le_rfl (a := nO⁻¹ ^ 2))
  simp only [← inv_pow, inv_inv] at acR
  have hsum : d + a ≤ nO ^ 2 := by
    nlinarith only [aRM, ha, sq_nonneg nO]
  have b4o : 0 ≤ wO (p.i - 1) := by
    unfold wO
    positivity
  intro s hs
  have jG : wO (p.i - 1) ≤ s := by
    linarith only [hs.1, hsum, acR]
  exact ⟨⟨b4o.trans jG, by linarith only [hs.2, hd, hT.2]⟩, jG⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
def dUI (j k : ℕ) : {m : ℕ // j ≤ m} :=
  ⟨max k j, le_max_right k j⟩
theorem xsY {j k : ℕ} (hjk : j ≤ k) :
    dUI j k = ⟨k, hjk⟩ := by
  apply Subtype.ext
  exact max_eq_left hjk
variable (j : ℕ) (M : {k : ℕ // j ≤ k} → Type u)
  [∀ a, Qb (M a)] [∀ a, Qc E (M a)]
  [∀ a, Qd (𝓡 3) ∞ (M a)]
  {tau R : ℝ} (kB : 0 < tau)
  (F : ∀ a, bY 3 (M a) (Icc (-tau) 0))
noncomputable def jTo (k : ℕ) :
    bY 3 (M (dUI j k)) (Icc (-(tau / 4)) 0) where
  metric := (F (dUI j k)).metric
  connection := (F (dUI j k)).connection
  interval := ordConnected_Icc
  nontrivial := ⟨-(tau / 4), ⟨le_rfl, by linarith⟩, 0,
    ⟨by linarith, le_rfl⟩, by linarith⟩
  smooth := (F (dUI j k)).smooth.mono
    (prod_mono (fun _ hs => ⟨by linarith [hs.1], hs.2⟩) (Subset.refl _))
  equation := fun t ht x v w =>
    ((F (dUI j k)).equation t
      ⟨by linarith [ht.1], ht.2⟩ x v w).mono
        (fun _ hs => ⟨by linarith [hs.1], hs.2⟩)
variable (C : ∀ a, bm7 ((F a).metric 0) R)
theorem xsZ
    (f0 : ℕ → E → V) {k : ℕ} (hjk : j ≤ k) :
    (fun z : ℝ × E =>
      ((jTo j M kB F k).metric z.1).c7
        (C (dUI j k)).chart z.2) =
      brn j M F C f0 k := by
  rw [ew3 j M F C f0 hjk]
  change (fun z : ℝ × E =>
    ((F (dUI j k)).metric z.1).c7
      (C (dUI j k)).chart z.2) = _
  rw [xsY hjk]
theorem pGw
    (f0 : ℕ → E → V) {sigma : ℕ → ℕ} (oO : StrictMono sigma) :
    ∀ᶠ k in atTop,
      (fun z : ℝ × E =>
        ((jTo j M kB F (sigma k)).metric z.1).c7
          (C (dUI j (sigma k))).chart z.2) =
        brn j M F C f0 (sigma k) := by
  filter_upwards [oO.tendsto_atTop.eventually (eventually_ge_atTop j)] with k hk
  exact xsZ j M kB F C f0 hk
end PoincareMT.je
end
