/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PoincareCore.Part108
import PoincareCore.Part109
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => OpenPartialHomeomorph
local notation:max "Qg" => IsManifold
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => MeasurableSet
local notation:max "Qo" => BorelSpace
local notation:max "Qp" => ContDiff
local notation:max "Qq" => IsCompact
local notation:max "Qr" => ContinuousOn
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => ConnectedSpace
local notation:max "Qu" => LipschitzOnWith
local notation:max "Qv" => HasCompactSupport
local notation:max "Qw" => InnerProductSpace
local notation:max "Qx" => DifferentiableAt
local notation:max "Qy" => HasDerivWithinAt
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
theorem aeRY
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat)
    (a : aRE
      ((aMQ U V hU) '' (A : Set U)) q)
    (b : aRE
      ((aMb U V hV) '' (B : Set V)) q) :
    ∃ y : (a6e U q ⊞
        a6e V q : ModuleCat.{u} Int),
      b4c U V hU hV q y =
        aJr
          (bim U V hU hV A B) q
          (arR subset_union_left q a +
            arR subset_union_right q b) := by
  let fU := aMQ U V hU
  let fV := aMb U V hV
  let hfU := djl U V hU hV
  let hfV := dwM U V hU hV
  let xA := aJr A q
    ((a45 fU hfU A q).hom a)
  let xB := aJr B q
    ((a45 fV hfV B q).hom b)
  let HU := a6e U q
  let HV := a6e V q
  refine ⟨(biprod.inl : HU ⟶ HU ⊞ HV).hom xA +
    (biprod.inr : HV ⟶ HU ⊞ HV).hom xB, ?_⟩
  have hU0 := congrArg (fun k => k.hom a)
    (g5h fU hfU A q)
  have hV0 := congrArg (fun k => k.hom b)
    (g5h fV hfV B q)
  have hsum : b4c U V hU hV q
      ((biprod.inl : HU ⟶ HU ⊞ HV).hom xA +
        (biprod.inr : HV ⟶ HU ⊞ HV).hom xB) =
      aJr (A.map fU fU.continuous) q a +
        aJr (B.map fV fV.continuous) q b := by
    rw [map_add]
    change ((biprod.inl : HU ⟶ HU ⊞ HV) ≫
        b4c U V hU hV q).hom xA +
      ((biprod.inr : HV ⟶ HU ⊞ HV) ≫
        b4c U V hU hV q).hom xB = _
    rw [b4c, biprod.inl_desc, biprod.inr_desc]
    exact congrArg₂ (fun x y => x + y) hU0 hV0
  let P := bim U V hU hV A B
  have hA := congrArg (fun k => k.hom a)
    (emg
      (show A.map fU fU.continuous ≤ P from subset_union_left) q)
  have hB := congrArg (fun k => k.hom b)
    (emg
      (show B.map fV fV.continuous ≤ P from subset_union_right) q)
  exact hsum.trans ((congrArg₂ (fun x y => x + y) hA.symm hB.symm).trans
    ((aJr P q).hom.map_add _ _).symm)
set_option backward.isDefEq.respectTransparency false in
theorem aeRZ
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (A : Compacts U) (B : Compacts V) (q : Nat)
    (a : aRE
      (bim U V hU hV A B : Set ↥(U ∪ V)) q)
    (ha : cd1 U V hU hV A B q a = 0) :
    ∃ y : (a6e U q ⊞
        a6e V q : ModuleCat.{u} Int),
      b4c U V hU hV q y =
        aJr
          (bim U V hU hV A B) q a := by
  obtain ⟨A', B', hA, hB, hzero⟩ :=
    aeR0 U V hU hV A B q a ha
  let K := A'.map (aMQ U V hU)
    (aMQ U V hU).continuous
  let L := B'.map (aMb U V hV)
    (aMb U V hV).continuous
  obtain ⟨aK, bL, hab⟩ := aeRv
    (K : Set ↥(U ∪ V)) (L : Set ↥(U ∪ V)) K.isCompact.isClosed L.isCompact.isClosed q
    (arR
      (g5j U V hU hV hA hB) q a) hzero
  obtain ⟨y, hy⟩ := aeRY U V hU hV A' B' q aK bL
  have hab' := congrArg (aJr
    (bim U V hU hV A' B') q).hom hab
  have alR := congrArg (fun k => k.hom a)
    (emg
      (g5j U V hU hV hA hB) q)
  exact ⟨y, hy.trans (hab'.trans alR)⟩
def aeR1
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    ShortComplex (ModuleCat.{u} Int) :=
  ShortComplex.mk (b4c U V hU hV q)
    (cFQ U V hU hV q)
    (aeR2 U V hU hV q)
theorem nJH
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (q : Nat) :
    (aeR1 U V hU hV q).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  obtain ⟨P, a, ha⟩ := kEw q x
  obtain ⟨AB, hAB⟩ := g5k U V hU hV P
  have hc := congrArg (fun k => k.hom a)
    (gj6 U V hU hV q P AB.1 AB.2 hAB)
  have hx' : cFQ U V hU hV q
      (aJr P q a) = 0 :=
    (congrArg (cFQ U V hU hV q).hom ha).trans hx
  have hz : cd1 U V hU hV AB.1 AB.2 q
      (arR hAB q a) = 0 := hc.symm.trans hx'
  obtain ⟨y, hy⟩ := aeRZ
    U V hU hV AB.1 AB.2 q (arR hAB q a) hz
  have alR := congrArg (fun k => k.hom a)
    (emg hAB q)
  exact ⟨y, hy.trans (alR.trans ha)⟩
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
theorem yBl
    {O : Set E} (hO : IsOpen O) [IsFiniteMeasure (volume.restrict O)]
    {u : E → ℝ} {L : ℝ≥0} (hu : Qu L u O)
    {A : E → Fin d → Fin d → ℝ} {χ : Fin d → E → ℝ}
    (hA : ∀ i j, MemLp (fun x => A x i j) ∞ (volume.restrict O))
    (hχ : ∀ i, MemLp (χ i) ∞ (volume.restrict O)) :
    IntegrableOn (fun x => ∑ i, ∑ j,
      A x i j * fderiv ℝ u x (EuclideanSpace.single j 1) * χ i x) O := by
  have hd (j : Fin d) : MemLp (fun x => fderiv ℝ u x (EuclideanSpace.single j 1))
      ∞ (volume.restrict O) :=
    Poincare.Analysis.Sobolev.Weak.b0L hO hu _
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact ((hχ i).mul' (r := ∞) ((hd j).mul' (r := ∞) (hA i j))).integrable le_top
theorem yBk
    {O U : Set E} (hO : IsOpen O) (hU : IsOpen U) (hUO : U ⊆ O)
    [IsFiniteMeasure (volume.restrict U)]
    {u : ℕ → E → ℝ} {v : E → ℝ} {L : ℝ≥0}
    (hu : ∀ᶠ k in atTop, Qu L (u k) O) (hv : Qu L v O)
    {A : ℕ → E → Fin d → Fin d → ℝ} {B : E → Fin d → Fin d → ℝ}
    {C D : ℝ} {χ : Fin d → E → ℝ}
    (hA : ∀ᶠ k in atTop, ∀ i j, AEStronglyMeasurable (fun x => A k x i j) (volume.restrict U))
    (hB : ∀ i j, AEStronglyMeasurable (fun x => B x i j) (volume.restrict U))
    (hAb : ∀ᶠ k in atTop, ∀ i j, ∀ᵐ x ∂volume.restrict U, |A k x i j| ≤ C)
    (hBb : ∀ i j, ∀ᵐ x ∂volume.restrict U, |B x i j| ≤ C)
    (a0q : ∀ i j, ∀ᵐ x ∂volume.restrict U,
      Tendsto (fun k => A k x i j) atTop (𝓝 (B x i j)))
    (hχ : ∀ i, AEStronglyMeasurable (χ i) (volume.restrict U))
    (hχb : ∀ i, ∀ᵐ x ∂volume.restrict U, |χ i x| ≤ D)
    (hdu : ∀ j, Tendsto (fun k => ∫ x in U,
      (fderiv ℝ (u k) x (EuclideanSpace.single j 1) -
        fderiv ℝ v x (EuclideanSpace.single j 1)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in U,
      |(∑ i, ∑ j, A k x i j * fderiv ℝ (u k) x (EuclideanSpace.single j 1) * χ i x) -
        ∑ i, ∑ j, B x i j * fderiv ℝ v x (EuclideanSpace.single j 1) * χ i x|)
      atTop (𝓝 0) := by
  let du := fun k j x => fderiv ℝ (u k) x (EuclideanSpace.single j 1)
  let dv := fun j x => fderiv ℝ v x (EuclideanSpace.single j 1)
  have nEy : ∀ᶠ k in atTop, ∀ j, MemLp (du k j) 2 (volume.restrict U) := by
    filter_upwards [hu] with k hk j
    exact (Poincare.Analysis.Sobolev.Weak.b0L
      hU (hk.mono hUO) (EuclideanSpace.single j 1)).mono_exponent le_top
  have nEz (j) : MemLp (dv j) 2 (volume.restrict U) :=
    (Poincare.Analysis.Sobolev.Weak.b0L
      hU (hv.mono hUO) (EuclideanSpace.single j 1)).mono_exponent le_top
  have hf : ∀ᶠ k in atTop, ∀ i j, Integrable
      (fun x => A k x i j * du k j x) (volume.restrict U) := by
    filter_upwards [nEy, hA, hAb] with k hk hkA hkb i j
    exact ((hk j).integrable (by norm_num)).bdd_mul (hkA i j) (hkb i j)
  have hg (i j) : Integrable (fun x => B x i j * dv j x) (volume.restrict U) :=
    ((nEz j).integrable (by norm_num)).bdd_mul (hB i j) (hBb i j)
  have hpair (i j) : Tendsto (fun k => ∫ x in U,
      |A k x i j * du k j x - B x i j * dv j x|) atTop (𝓝 0) := by
    apply kCH
      (hA.mono fun k hk => hk i j) (hB i j)
      (hAb.mono fun k hk => hk i j) (hBb i j) (a0q i j)
      (nEy.mono fun k hk => (hk j).integrable (by norm_num))
      ((nEz j).integrable (by norm_num))
    exact nEA
      (nEy.mono fun k hk => (hk j).sub (nEz j)) (hdu j)
  have ht (i j) : Tendsto (fun k => ∫ x in U,
      |A k x i j * du k j x * χ i x - B x i j * dv j x * χ i x|) atTop (𝓝 0) := by
    simpa only [mul_comm (χ i _)] using kCH
      (Eventually.of_forall fun _ => hχ i) (hχ i)
      (Eventually.of_forall fun _ => hχb i) (hχb i)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
      (hf.mono fun k hk => hk i j) (hg i j) (hpair i j)
  have hti : ∀ᶠ k in atTop, ∀ i j, Integrable
      (fun x => A k x i j * du k j x * χ i x -
        B x i j * dv j x * χ i x) (volume.restrict U) := by
    filter_upwards [hf] with k hk i j
    exact ((hk i j).mul_bdd (hχ i) (hχb i)).sub
      ((hg i j).mul_bdd (hχ i) (hχb i))
  have hi (i) : Tendsto (fun k => ∫ x in U,
      |∑ j, (A k x i j * du k j x * χ i x - B x i j * dv j x * χ i x)|)
      atTop (𝓝 0) :=
    kCI Finset.univ
      (fun j _ => hti.mono fun k hk => hk i j) (fun j _ => ht i j)
  have ajC := kCI Finset.univ
    (fun i _ => hti.mono fun k hk => integrable_finsetSum _ (fun j _ => hk i j))
    (fun i _ => hi i)
  simpa only [Finset.sum_sub_distrib] using ajC
end Poincare.Analysis.Elliptic
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem nEw
    {O U : Set E} (hO : IsOpen O) (hU : Qn U) (hUO : U ⊆ O)
    {I : Set ℝ} (hI : Qn I)
    {u : E × ℝ → ℝ} {L : ℝ≥0} (hu : Qu L u (O ×ˢ I)) (i : Fin d) :
    AEStronglyMeasurable (fun z : ℝ × E =>
      fderiv ℝ (fun y => u (y, z.1)) z.2 (EuclideanSpace.single i 1))
      ((volume.restrict I).prod (volume.restrict U)) := by
  obtain ⟨ue, hue, hueq⟩ := hu.extend_real
  have hum := measurable_fderiv_apply_const_with_param ℝ
    (f := fun t x => ue (x, t)) (hue.continuous.comp continuous_swap)
    (EuclideanSpace.single i 1)
  apply hum.aestronglyMeasurable.congr
  have hmem : ∀ᵐ z ∂(volume.restrict I).prod (volume.restrict U), z ∈ I ×ˢ U := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hI.prod hU)
  filter_upwards [hmem] with z hz
  have heq : (fun y => u (y, z.1)) =ᶠ[𝓝 z.2] fun y => ue (y, z.1) := by
    filter_upwards [hO.mem_nhds (hUO hz.2)] with y hy
    exact hueq ⟨hy, hz.1⟩
  rw [heq.fderiv_eq]
theorem aeng
    {O U : Set E} (hO : IsOpen O) (hU : Qn U) (hUO : U ⊆ O)
    [IsFiniteMeasure (volume.restrict U)]
    {u v : E → ℝ} {L : ℝ≥0}
    (hu : Qu L u O) (hv : Qu L v O)
    {A B : E → Fin d → Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x ∈ U, ∀ i j, |A x i j| ≤ C)
    (hB : ∀ x ∈ U, ∀ i j, |B x i j| ≤ C) :
    ‖∫ x in U,
      |(∑ i, ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1) *
          fderiv ℝ u x (EuclideanSpace.single i 1)) -
        ∑ i, ∑ j, B x i j * fderiv ℝ v x (EuclideanSpace.single j 1) *
          fderiv ℝ v x (EuclideanSpace.single i 1)|‖ ≤
      2 * (d : ℝ) ^ 2 * C * (L : ℝ) ^ 2 * volume.real U := by
  have hb (f : E → ℝ) (hf : Qu L f O)
      (Q : E → Fin d → Fin d → ℝ) (hQ : ∀ x ∈ U, ∀ i j, |Q x i j| ≤ C)
      (x : E) (hx : x ∈ U) :
      |∑ i, ∑ j, Q x i j * fderiv ℝ f x (EuclideanSpace.single j 1) *
        fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ (d : ℝ) ^ 2 * C * (L : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ i, |∑ j, Q x i j * fderiv ℝ f x (EuclideanSpace.single j 1) *
          fderiv ℝ f x (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ _j : Fin d, C * (L : ℝ) * L := by
        apply Finset.sum_le_sum
        intro i _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul]
        exact mul_le_mul
          (mul_le_mul (hQ x hx i j) (fpp hO hf (hUO hx) j)
            (abs_nonneg _) hC)
          (fpp hO hf (hUO hx) i)
          (abs_nonneg _) (mul_nonneg hC L.coe_nonneg)
      _ = _ := by simp [pow_two, mul_assoc, mul_left_comm]
  have hbound : ∀ᵐ x ∂volume.restrict U,
      ‖|(∑ i, ∑ j, A x i j * fderiv ℝ u x (EuclideanSpace.single j 1) *
          fderiv ℝ u x (EuclideanSpace.single i 1)) -
        ∑ i, ∑ j, B x i j * fderiv ℝ v x (EuclideanSpace.single j 1) *
          fderiv ℝ v x (EuclideanSpace.single i 1)|‖ ≤
        2 * (d : ℝ) ^ 2 * C * (L : ℝ) ^ 2 := by
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs, abs_abs]
    have h := (abs_sub _ _).trans (add_le_add (hb u hu A hA x hx) (hb v hv B hB x hx))
    nlinarith
  simpa only [Measure.real, Measure.restrict_apply_univ] using
    norm_integral_le_of_norm_le_const hbound
theorem yBg
    {O U : Set E} (hO : IsOpen O) (hU : Qn U) (hUO : U ⊆ O)
    {I : Set ℝ} (hI : Qn I)
    [IsFiniteMeasure (volume.restrict U)] [IsFiniteMeasure (volume.restrict I)]
    {u : ℕ → E × ℝ → ℝ} {v : E × ℝ → ℝ} {L : ℝ≥0}
    (hu : ∀ᶠ k in atTop, Qu L (u k) (O ×ˢ I))
    (hv : Qu L v (O ×ˢ I))
    {A : ℕ → E × ℝ → Fin d → Fin d → ℝ} {B : E × ℝ → Fin d → Fin d → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ᶠ k in atTop, ∀ i j, AEStronglyMeasurable (fun z : ℝ × E => A k z.swap i j)
      ((volume.restrict I).prod (volume.restrict U)))
    (hB : ∀ i j, AEStronglyMeasurable (fun z : ℝ × E => B z.swap i j)
      ((volume.restrict I).prod (volume.restrict U)))
    (hAb : ∀ᶠ k in atTop, ∀ z ∈ U ×ˢ I, ∀ i j, |A k z i j| ≤ C)
    (hBb : ∀ z ∈ U ×ˢ I, ∀ i j, |B z i j| ≤ C)
    (hlim : ∀ t ∈ I, Tendsto (fun k => ∫ x in U,
      |(∑ i, ∑ j, A k (x, t) i j * fderiv ℝ (fun y => u k (y, t)) x (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y => u k (y, t)) x (EuclideanSpace.single i 1)) -
        ∑ i, ∑ j, B (x, t) i j * fderiv ℝ (fun y => v (y, t)) x (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y => v (y, t)) x (EuclideanSpace.single i 1)|) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ t in I, ∫ x in U,
      |(∑ i, ∑ j, A k (x, t) i j * fderiv ℝ (fun y => u k (y, t)) x (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y => u k (y, t)) x (EuclideanSpace.single i 1)) -
        ∑ i, ∑ j, B (x, t) i j * fderiv ℝ (fun y => v (y, t)) x (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y => v (y, t)) x (EuclideanSpace.single i 1)|) atTop (𝓝 0) := by
  have hmeas : ∀ᶠ k in atTop, AEStronglyMeasurable (fun t => ∫ x in U,
      |(∑ i, ∑ j, A k (x, t) i j * fderiv ℝ (fun y => u k (y, t)) x (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y => u k (y, t)) x (EuclideanSpace.single i 1)) -
        ∑ i, ∑ j, B (x, t) i j * fderiv ℝ (fun y => v (y, t)) x (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y => v (y, t)) x (EuclideanSpace.single i 1)|) (volume.restrict I) := by
    filter_upwards [hu, hA] with k hku hkA
    have hdu (i : Fin d) := nEw hO hU hUO hI hku i
    have hdv (i : Fin d) := nEw hO hU hUO hI hv i
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Real.norm_eq_abs, Prod.swap] using
      ((Finset.aestronglyMeasurable_sum Finset.univ (fun i _ =>
      Finset.aestronglyMeasurable_sum Finset.univ (fun j _ => ((hkA i j).mul (hdu j)).mul (hdu i)))).sub
      (Finset.aestronglyMeasurable_sum Finset.univ (fun i _ =>
        Finset.aestronglyMeasurable_sum Finset.univ (fun j _ => ((hB i j).mul (hdv j)).mul (hdv i))))).norm.integral_prod_right'
  have hb : ∀ᶠ k in atTop, ∀ᵐ t ∂volume.restrict I,
      ‖∫ x in U,
        |(∑ i, ∑ j, A k (x, t) i j * fderiv ℝ (fun y => u k (y, t)) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y => u k (y, t)) x (EuclideanSpace.single i 1)) -
          ∑ i, ∑ j, B (x, t) i j * fderiv ℝ (fun y => v (y, t)) x (EuclideanSpace.single j 1) *
            fderiv ℝ (fun y => v (y, t)) x (EuclideanSpace.single i 1)|‖ ≤
        2 * (d : ℝ) ^ 2 * C * (L : ℝ) ^ 2 * volume.real U := by
    filter_upwards [hu, hAb] with k hk hkb
    filter_upwards [ae_restrict_mem hI] with t ht
    have hul : Qu L (fun y => u k (y, t)) O := by
      simpa only [mul_one, Function.comp_def] using hk.comp
        (LipschitzWith.prodMk_right t).lipschitzOnWith (fun y hy => ⟨hy, ht⟩)
    have hvl : Qu L (fun y => v (y, t)) O := by
      simpa only [mul_one, Function.comp_def] using hv.comp
        (LipschitzWith.prodMk_right t).lipschitzOnWith (fun y hy => ⟨hy, ht⟩)
    exact aeng hO hU hUO hul hvl hC
      (fun x hx => hkb (x, t) ⟨hx, ht⟩) (fun x hx => hBb (x, t) ⟨hx, ht⟩)
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => 2 * (d : ℝ) ^ 2 * C * (L : ℝ) ^ 2 * volume.real U)
    hmeas hb (integrable_const _) (by
      filter_upwards [ae_restrict_mem hI] with t ht
      exact hlim t ht)
  simpa only [integral_zero] using h
end Poincare.Analysis.Elliptic
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped ContDiff Topology
namespace Poincare.ODE.Plane
open Poincare.ODE.aOT
theorem aeyn
    {V : Qa ℝ (Fin 2) → Qa ℝ (Fin 2)}
    (hV : Qp ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {γ : ℝ → Qa ℝ (Fin 2)}
    (hγ : ∀ t, Qm γ (V (γ t)) t) :
    ¬ Bornology.IsBounded (γ '' Ici 0) := by
  intro hbounded
  obtain ⟨e, ε, hε, agg, hp, he, hi, an1, _⟩ :=
    aeyo hV hne (fun t _ => hγ t) hbounded
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hrε : r < ε := half_lt_self hε
  have aeyp := aeyq hV hγ e an1 hr hrε agg hp
  obtain ⟨a, b, s₁, s₂, R, h, _, hab, hrR, hh, hhε, hs₁, hs₂,
      afm, heqa, heqb, kO⟩ :=
    aeyr hV hγ e an1 hr hrε agg aeyp
  let R' := (r + R) / 2
  have hrR' : r < R' := by dsimp [R']; linarith
  have kSD : R' < R := by dsimp [R']; linarith
  have hR' : 0 < R' := hr.trans hrR'
  obtain ⟨W, κ, hW, _, aeys, ggN, hκ, j86, hκlo, hκhi⟩ :=
    aeyv hr hrR' (half_pos hh)
      (abs_le.mpr hs₁) (abs_le.mpr hs₂)
  let K : Set (ℝ × ℝ) := Icc (-R') R' ×ˢ Icc (-(h / 2)) (h / 2)
  have hKs : K ⊆ e.source := by
    intro z hz
    exact afm ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hKo : K ⊆ Ioo (-R) R ×ˢ Ioo (-h) h := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hv : ∀ z ∈ e.source, fderiv ℝ e z (0, 1) = V (e z) := by
    rintro ⟨s, t⟩ hz
    have hd := (he.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique (an1 s t hz)
  obtain ⟨Z, hZ, hZne, kDk, hZe⟩ :=
    aeyw e he hi hV hne hv
      (isCompact_Icc.prod isCompact_Icc) hKs hW
      (fun z hz => by have := congrArg Prod.snd hz; rw [aeys] at this; norm_num at this)
      (fun z hz => ggN z (by
        by_contra hn
        push Not at hn
        exact hz ⟨abs_le.mp hn.1.le, abs_le.mp hn.2.le⟩))
  have hZγ (t : ℝ) (ht : t ∈ Icc (a + h) (b - h)) : Z (γ t) = V (γ t) :=
    kDk _ (fun htK => kO t ht (image_mono hKo htK))
  have aeyy (u : ℝ) (hu : u ∈ Icc (-h) h) : κ u ∈ e.source := by
    apply afm
    have aq1 := abs_le.mp (j86 u).2
    exact ⟨⟨by linarith [aq1.1], by linarith [aq1.2]⟩,
      by simpa only [(j86 u).1] using hu⟩
  let β : ℝ → Qa ℝ (Fin 2) := fun t => e (κ (t - b))
  have hβ (t : ℝ) (ht : t ∈ Icc (b - h) (b + h)) :
      Qm β (Z (β t)) t := by
    have hsrc := aeyy (t - b) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := (he.contDiffAt (e.open_source.mem_nhds hsrc)).differentiableAt (by simp)
    have hc : Qm (fun u => e (κ u)) (Z (e (κ (t - b)))) (t - b) := by
      rw [hZe _ hsrc]
      exact hd.hasFDerivAt.comp_hasDerivAt _ (hκ _)
    simpa only [β, Function.comp_def, one_smul, id_eq] using
      hc.scomp t ((hasDerivAt_id t).sub_const b)
  have hβγ : β =ᶠ[𝓝 (b - h)] γ := by
    have hnh : Ioo (b - ε) (b - h / 2) ∈ 𝓝 (b - h) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnh] with t ht
    have hu : t - b ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [β]
    rw [hκlo _ (by linarith [ht.2])]
    symm
    simpa only [add_sub_cancel] using heqb (t - b) hu
  let q : ℝ → Qa ℝ (Fin 2) := fun t => if t ≤ b - h then γ t else β t
  have cph (t : ℝ) (ht : t ≤ b - h) : q =ᶠ[𝓝 t] γ := by
    rcases lt_or_eq_of_le ht with ht | rfl
    · filter_upwards [eventually_lt_nhds ht] with s hs
      exact if_pos hs.le
    · filter_upwards [hβγ] with s hs
      dsimp only [q]
      split_ifs <;> simp_all
  have dhv (t : ℝ) (ht : b - h < t) : q =ᶠ[𝓝 t] β := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact if_neg (not_le.mpr hs)
  have hq : ∀ t ∈ Icc (a + h) (b + h), Qm q (Z (q t)) t := by
    intro t ht
    by_cases hb : t ≤ b - h
    · have heq := cph t hb
      rw [heq.self_of_nhds, hZγ t ⟨ht.1, hb⟩]
      exact (hγ t).congr_of_eventuallyEq heq
    · have hb' := lt_of_not_ge hb
      have heq := dhv t hb'
      rw [heq.self_of_nhds]
      exact (hβ t ⟨hb'.le, ht.2⟩).congr_of_eventuallyEq heq
  have hclosed : q (a + h) = q (b + h) := by
    have hhI : h ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
    rw [show q (a + h) = γ (a + h) from if_pos (by linarith), heqa h hhI]
    rw [show q (b + h) = β (b + h) from if_neg (by linarith)]
    simp only [β, add_sub_cancel_left, hκhi h (by linarith)]
  have hinj := aeym hZ hZne hq
  have avE := hinj ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hclosed
  linarith
end Poincare.ODE.Plane
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
private theorem stR
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {a : ℝ} (ha : 0 < a) (p x : M) (r : ℝ) :
    (PoincareMT.ac3 g a ha).edist p x ≤ ENNReal.ofReal (Real.sqrt a*r) ↔
      g.edist p x ≤ ENNReal.ofReal r := by
  rw [PoincareMT.beT, ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
  rw [mul_comm (ENNReal.ofReal (Real.sqrt a)) (g.edist p x),
    mul_comm (ENNReal.ofReal (Real.sqrt a)) (ENNReal.ofReal r)]
  exact ENNReal.mul_le_mul_iff_left (by positivity) ENNReal.ofReal_ne_top
theorem nNc
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M]
    [IsManifold (𝓡 (m+k)) ∞ M]
    (g : RiemannianMetric (m+k) M) (D : aO g)
    (hc : mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m+k)) x), -1 ≤ D.oH x v w)
    (f h : Fin k → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ, ℝ) ∞ (h i))
    (U : Opens M) {δ H : ℝ}
    (hunit : ∀ x ∈ U, ∀ i,
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1)
    (hpair : ∀ x ∈ U, ∀ i,
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1+2*δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (f i) x) (D.gradient (h j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    (agQ : ∀ x ∈ U, ∀ i z,
      D.k8 (f i) x z z ≤ H*g.inner x z z ∧
      D.k8 (h i) x z z ≤ H*g.inner x z z)
    (v : Fin k → ℝ) (hm : 2 ≤ m) {a : ℝ} (ha : 1 ≤ a) :
    let P := fun x i => f i x
    let hP : ContMDiff (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) ∞ P := contMDiff_pi_space.mpr hf
    ∀ hreg : ∀ x ∈ U, Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) P x),
    let G := PoincareMT.ac3 g a (zero_lt_one.trans_le ha)
    let DG := PoincareMT.asA g D a (zero_lt_one.trans_le ha)
    let fs := fun i x => Real.sqrt a * f i x
    let hs := fun i x => Real.sqrt a * h i x
    let Ps := fun x => Real.sqrt a • P x
    let vs := Real.sqrt a • v
    mC G ∧
      (∀ x (z w : TangentSpace (𝓡 (m+k)) x), -1 ≤ DG.oH x z w) ∧
      (∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ, ℝ) ∞ (fs i)) ∧
      (∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ, ℝ) ∞ (hs i)) ∧
      (∀ x ∈ U, ∀ i,
        G.cV x (DG.gradient (fs i) x) ≤ 1 ∧
        G.cV x (DG.gradient (hs i) x) ≤ 1) ∧
      (∀ x ∈ U, ∀ i,
        G.inner x (DG.gradient (fs i) x) (DG.gradient (hs i) x) ≤ -1+2*δ) ∧
      (∀ x ∈ U, ∀ i j, i ≠ j →
        |G.inner x (DG.gradient (fs i) x) (DG.gradient (fs j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (fs i) x) (DG.gradient (hs j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (hs i) x) (DG.gradient (fs j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (hs i) x) (DG.gradient (hs j) x)| ≤ δ) ∧
      (∀ x ∈ U, ∀ i j, i ≠ j →
        G.inner x (DG.gradient (fs i) x) (DG.gradient (fs j) x) ≤ 0) ∧
      (∀ x ∈ U, ∀ i z,
        DG.k8 (fs i) x z z ≤ (H/Real.sqrt a)*G.inner x z z ∧
        DG.k8 (hs i) x z z ≤ (H/Real.sqrt a)*G.inner x z z) ∧
      ∃ hPs : ContMDiff (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) ∞ Ps,
      ∃ bKK : ∀ x ∈ U, Surjective
        (mfderiv (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) Ps x),
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m) hP U hreg v
        letI := akU (m := m) hP U hreg v
        letI := ajb (m := m) hPs U bKK vs
        letI := akU (m := m) hPs U bKK vs
        let a9L := g.aoz hP U hreg v
        let bOa := G.aoz hPs U bKK vs
        ∃ e : afj P U v ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj Ps U vs,
          (∀ x, abe Ps U vs (e x) = abe P U v x) ∧
          (∀ (x : afj P U v) (z w : TangentSpace (𝓡 m) x),
            bOa.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x z)
              (mfderiv (𝓡 m) (𝓡 m) e x w) = a*a9L.inner x z w) ∧
          (∀ x y, bOa.edist (e x) (e y) =
            ENNReal.ofReal (Real.sqrt a)*a9L.edist x y) ∧
          (∀ (p : M) (r : ℝ),
            e '' {x | abe P U v x ∈ g.ball p r} =
              {y | abe Ps U vs y ∈ G.ball p (Real.sqrt a*r)}) ∧
          (∀ η : ℝ,
            (∀ x : afj P U v, ∀ y : M,
              g.edist (abe P U v x) y ≤ ENNReal.ofReal η → y ∈ U) →
            ∀ x : afj Ps U vs, ∀ y : M,
              G.edist (abe Ps U vs x) y ≤ ENNReal.ofReal (Real.sqrt a*η) →
                y ∈ U) ∧
          ∀ K : afj P U v → ℝ, Continuous K → (∀ x, 0 ≤ K x) →
            (∀ x (z w : TangentSpace (𝓡 m) x),
              -K x ≤ a9L.abj.oH x z w) →
            let aFk := fun y => a⁻¹*K (e.symm y)
            Continuous aFk ∧ (∀ y, 0 ≤ aFk y) ∧
              (∀ y (z w : TangentSpace (𝓡 m) y),
                -aFk y ≤ bOa.abj.oH y z w) ∧
              ∀ (p : M) (r R : ℝ),
                g.emF hP U hreg v K p r R ≤
                  G.emF hPs U bKK vs aFk p
                    (Real.sqrt a*r) (Real.sqrt a*R) := by
  dsimp only
  intro hreg
  let P := fun x i => f i x
  let hP : ContMDiff (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
    contMDiff_pi_space.mpr hf
  have hap : 0 < a := zero_lt_one.trans_le ha
  let G := PoincareMT.ac3 g a hap
  let DG := PoincareMT.asA g D a hap
  let Ps := fun x => Real.sqrt a • P x
  let vs := Real.sqrt a • v
  have hcG : mC G := PoincareMT.cj3 g a hap hc
  have cX2 : ∀ x (z w : TangentSpace (𝓡 (m+k)) x),
      -1 ≤ DG.oH x z w := by
    intro x z w
    change -1 ≤ (PoincareMT.asA g D a hap).oH x z w
    rw [PoincareMT.cN6]
    have hl := mul_le_mul_of_nonneg_left (hsec x z w) (inv_nonneg.mpr hap.le)
    have hi : a⁻¹ ≤ 1 := (inv_le_one₀ hap).mpr ha
    nlinarith
  obtain ⟨hfs, hhs, g6C, eHg, d2G, g6D, gkW⟩ :=
    D.nNx f h hf hh hunit hpair mD aJw agQ hap
  refine ⟨hcG, cX2, hfs, hhs, g6C, eHg, d2G, g6D, gkW, ?_⟩
  obtain ⟨hPs, bKK, z4⟩ :=
    g.stS hP U hreg v hm ha
  refine ⟨hPs, bKK, ?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hP U hreg v
  let := akU (m := m) hP U hreg v
  let := ajb (m := m) hPs U bKK vs
  let := akU (m := m) hPs U bKK vs
  let a9L := g.aoz hP U hreg v
  let bOa := G.aoz hPs U bKK vs
  obtain ⟨e, hinc, d7, hdist, _, himage, hratio⟩ := z4
  refine ⟨e, hinc, d7, hdist, himage, ?_, ?_⟩
  · intro η adr x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    change G.edist (abe Ps U vs (e x)) y ≤ ENNReal.ofReal (Real.sqrt a*η) at hxy
    rw [hinc] at hxy
    exact adr x y ((stR g hap (abe P U v x) y η).mp hxy)
  · intro K hK hK0 cee
    refine ⟨continuous_const.mul (hK.comp e.symm.continuous),
      (fun y => mul_nonneg (inv_nonneg.mpr hap.le) (hK0 (e.symm y))),
      ?_, ?_⟩
    · exact a9L.abj.g6E
        bOa.abj e hap d7 cee
    · intro p r R
      exact hratio K hK0 p r R
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
def cfP (Ω : Set Plane) (q : Plane → ℝ)
    (hq : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qv q)
    (w : aeI D Ω) : Lp ℝ 2 g.e6 :=
  (hq.continuous.memLp_of_hasCompactSupport hqc).toLp q + toL2 D Ω w
theorem ow1 (q : Plane → ℝ)
    (hq : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qv q)
    (U : Lp ℝ 2 g.e6) :
    ⟪d6u D q hq hqc, U⟫_ℝ =
      ∫ x, U x * D.laplacian q x ∂g.e6 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [((D.bir hq).memLp_of_hasCompactSupport
    (D.cGg hqc)).coeFn_toLp] with x hx
  change inner ℝ ((d6u D q hq hqc) x) (U x) = _
  rw [show (d6u D q hq hqc) x = D.laplacian q x from hx]
  simp
theorem ukI {Ω : Set Plane} (f : aep D Ω)
    (w : aeI D Ω) :
    cQv D Ω f f.smooth f.hasCompactSupport w =
      -aIA D Ω w (f : aeI D Ω) := by
  induction w using Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · fun_prop
    · fun_prop
  | ih v =>
    rw [k8r, hh7]
theorem ukH {Ω : Set Plane} (q : Plane → ℝ)
    (hq : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hqc : Qv q)
    (w : aeI D Ω) (f : aep D Ω) :
    (∫ x, cfP D Ω q hq hqc w x * D.laplacian f x ∂g.e6) =
      cQv D Ω q hq hqc f - aIA D Ω w f := by
  rw [← ow1 D f f.smooth f.hasCompactSupport]
  simp only [cfP, inner_add_right]
  have ere :
      ⟪d6u D f f.smooth f.hasCompactSupport,
        (hq.continuous.memLp_of_hasCompactSupport hqc).toLp q⟫_ℝ =
      cQv D Ω q hq hqc f := by
    rw [ow1, ow2]
    calc
      _ = ∫ x, q x * D.laplacian f x ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [(hq.continuous.memLp_of_hasCompactSupport hqc).coeFn_toLp]
          with x hx
        rw [hx]
      _ = _ := D.g7U hq f.smooth hqc
  rw [ere]
  change _ + cQv D Ω f f.smooth f.hasCompactSupport w = _
  rw [ukI, sub_eq_add_neg]
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.amO
theorem omh
    {n : ℕ} [Nonempty (Fin n)]
    (J : (Fin n → ℂ) ≃ₗᵢ[ℝ] (Fin n → ℂ))
    (hJ : ∀ (s : ℂ) v, J (s • v) = star s • J v) (hJJ : Function.Involutive J)
    {H : ℂ → Qa ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {L : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {A : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hH : Ql ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHi : Ql ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hL : Ql ℝ 1 L (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hunit : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}, IsUnit (L z))
    (hA : Qr A (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hAi : Ql ℝ 1 A (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (heq : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im →
      ahO (fun w => L w (atB.aEQ H r w)) z =
        A z (L z (atB.aEQ H r z)))
    (hreal : ∀ z ∈ closedBall (0 : ℂ) r, z.im = 0 →
      J (L z (atB.aEQ H r z)) =
        L z (atB.aEQ H r z))
    (hnot : ¬∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0,
      fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z = 0) :
    ∃ (d : ℝ) (m : ℕ) (q : ℂ → Fin n → ℂ), 0 < d ∧ d < r ∧
      Qr q (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) ∧
      Ql ℝ 1 q (ball (0 : ℂ) d ∩ {z | 0 < z.im}) ∧
      (∀ z ∈ closedBall (0 : ℂ) d ∩ {w | 0 ≤ w.im}, q z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) d ∩ {w | 0 ≤ w.im},
        atB.aEQ H r z = z ^ m • q z) ∧
      MemLp (fun z => fderiv ℝ q z 1)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      MemLp (fun z => fderiv ℝ q z I)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
        ∀ w ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
          ‖q z - q w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let U := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  let F := fun z => L z (atB.aEQ H r z)
  have hKU := atB.bsY hr
  have hUK : U ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hDc := hH.continuousOn_fderivWithin hKU.2.2.1 le_rfl
  have hGc : Qr (atB.aEQ H r) K :=
    (aTt.continuous.comp_continuousOn
      (hDc.clm_apply continuousOn_const)).sub
        ((aTt.continuous.comp_continuousOn
          (hDc.clm_apply continuousOn_const)).const_smul I)
  have hGi : Ql ℝ 1 (atB.aEQ H r) U := by
    apply (h4m hKU.1 hHi).congr
    intro z hz
    simp only [atB.aEQ,
      fderivWithin_of_mem_nhds (atB.dzH hz), amD]
  have hFc : Qr F K := hL.continuousOn.clm_apply hGc
  let S := ContinuousLinearMap.restrictScalarsL ℂ (Fin n → ℂ) (Fin n → ℂ) ℝ ℝ
  have hFi : Ql ℝ 1 F U :=
    (S.contDiff.comp_contDiffOn (hL.mono hUK)).clm_apply hGi
  obtain ⟨A0, R, B, hR, hRr, hB, hA0, hs0, hb0, cQ, k2T, _, hcases⟩ :=
    olb J hJ hJJ hr hFc hFi hA hAi heq hreal
  have fIV : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, z ∈ K := by
    have hball : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ball (0 : ℂ) r :=
      isOpen_ball.mem_nhds (mem_ball_self hr)
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hi
    exact ⟨ball_subset_closedBall hz, hi⟩
  rcases hcases with hzero | ⟨m, u, hu, hu0, _, _, xg⟩
  · exfalso
    apply hnot
    filter_upwards [hzero, fIV] with z hz hzK
    apply (atB.jrY H r z).mp
    have hh := congrArg (fun w => Ring.inverse (L z) w) hz
    change (Ring.inverse (L z) * L z) (atB.aEQ H r z) = _ at hh
    rw [Ring.inverse_mul_cancel _ (hunit z hzK)] at hh
    simpa using hh
  · obtain ⟨d0, hd0, tTc, hqc, hqi, a7I, hq1, hqI, C, hC, aru⟩ :=
      tR2 hR hB hA0 hs0 hb0 cQ k2T hu hu0
        hr hL hunit
    let q := fun z => Ring.inverse (L z) (aAT A0 z (u z))
    obtain ⟨V, hV, tTd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp xg
    obtain ⟨s, hs, hVs⟩ := Metric.mem_nhds_iff.mp hV
    let d := min s d0 / 2
    have hd : 0 < d := half_pos (lt_min hs hd0)
    have hds : d < s := (half_lt_self (lt_min hs hd0)).trans_le (min_le_left _ _)
    have dzM : d < d0 := (half_lt_self (lt_min hs hd0)).trans_le (min_le_right _ _)
    have hdr : d < r := (dzM.trans tTc).trans_le (min_le_left _ _)
    have cHm : closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im} ⊆
        closedBall (0 : ℂ) d0 ∩ {z | 0 ≤ z.im} :=
      inter_subset_inter (closedBall_subset_closedBall dzM.le) Subset.rfl
    have dzO : ball (0 : ℂ) d ∩ {z | 0 < z.im} ⊆
        ball (0 : ℂ) d0 ∩ {z | 0 < z.im} :=
      inter_subset_inter (ball_subset_ball dzM.le) Subset.rfl
    refine ⟨d, m, q, hd, hdr, hqc.mono cHm, hqi.mono dzO,
      fun z hz => a7I z (cHm hz), ?_,
      hq1.mono_measure (Measure.restrict_mono dzO le_rfl),
      hqI.mono_measure (Measure.restrict_mono dzO le_rfl),
      C, hC, fun z hz w hw => aru z (cHm hz) w (cHm hw)⟩
    intro z hz
    have hzK : z ∈ K :=
      ⟨closedBall_subset_closedBall hdr.le hz.1, hz.2⟩
    have jsb := tTd ⟨hVs (closedBall_subset_ball hds hz.1), hz.2⟩
    have hh := congrArg (fun w => Ring.inverse (L z) w) jsb
    change (Ring.inverse (L z) * L z) (atB.aEQ H r z) = _ at hh
    rw [Ring.inverse_mul_cancel _ (hunit z hzK), map_smul] at hh
    exact hh
end PoincareMT.amO
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.amO
open atB ak2
theorem olY {n : ℕ} [Nonempty (Fin n)]
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ : ContinuousOn Q (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ1 : ContDiffOn ℝ 1 Q (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (bb6 : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}, Q z ≠ 0)
    (xg : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      aEQ H r z = z ^ m • Q z)
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0)
    (dPj : MemLp (fun z => fderiv ℝ Q z 1)
      2 (volume.restrict (ball (0 : ℂ) r ∩ {z | 0 < z.im})))
    (dPk : MemLp (fun z => fderiv ℝ Q z I)
      2 (volume.restrict (ball (0 : ℂ) r ∩ {z | 0 < z.im}))) :
    let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    let U := ball (0 : ℂ) r ∩ {z | 0 < z.im}
    let P := fun z => b5k (g.jd (H z))
      (aM2 (Q z)) (a7H (Q z))
    ContinuousOn P K ∧
      (∀ z ∈ U, P z = b5k (g.jd (H z))
        (fderiv ℝ H z 1) (fderiv ℝ H z I)) ∧
      (∀ z ∈ U, 0 < g.inner (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1)) ∧
      MemLp (fun z => fderiv ℝ P z 1) 2 (volume.restrict U) ∧
      MemLp (fun z => fderiv ℝ P z I) 2 (volume.restrict U) := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let U := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  let G := fun z => g.jd (H z)
  let P := fun z => b5k (G z)
    (aM2 (Q z)) (a7H (Q z))
  obtain ⟨hU, aB9, fI3, hclosure⟩ := bsY hr
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) r).inter_right
    (isClosed_le continuous_const continuous_im)
  have hUK : U ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hKU : K ⊆ closure U := by rw [hclosure]
  have hGs : ContDiff ℝ 1 g.jd :=
    (contDiff_iff_contDiffAt.mpr g.afL).of_le (by simp)
  have hGK : ContDiffOn ℝ 1 G K := hGs.comp_contDiffOn hH
  have gsM (z : ℂ) (hz : z ∈ U) :
      G z (fderiv ℝ H z 1) (fderiv ℝ H z I) = 0 ∧
        G z (fderiv ℝ H z I) (fderiv ℝ H z I) =
          G z (fderiv ℝ H z 1) (fderiv ℝ H z 1) := by
    have hh := abP z (hUK hz)
    dsimp only at hh
    rw [fderivWithin_of_mem_nhds (dzH hz)] at hh
    exact ⟨hh.2, hh.1.symm⟩
  have hfac (z : ℂ) (hz : z ∈ U) :
      amD H z = z ^ m • Q z := by
    have hh := xg z (hUK hz)
    simpa only [aEQ, fderivWithin_of_mem_nhds (dzH hz),
      amD] using hh
  have hzne (z : ℂ) (hz : z ∈ U) : z ≠ 0 := by
    intro he
    have hh : 0 < z.im := hz.2
    simp only [he, zero_im, lt_self_iff_false] at hh
  have hpart (v : ℂ) (hv : v = 1 ∨ v = I) :
      ContinuousOn P K ∧
        (∀ z ∈ U, P z = b5k (G z) (fderiv ℝ H z 1) (fderiv ℝ H z I)) ∧
        MemLp (fun z => fderiv ℝ P z v) 2 (volume.restrict U) := by
    have hDG := fI4 hK fI3 hU hUK hGK v
    have hDQ : MemLp (fun z => fderiv ℝ Q z v) 2 (volume.restrict (K ∩ U)) := by
      rw [inter_eq_right.mpr hUK]
      exact hv.elim (fun h => h ▸ dPj) (fun h => h ▸ dPk)
    have hh := ol2 hK hU hUK hKU hGK.continuousOn
      (hGK.mono hUK) (fun z _ v w => g.symm (H z) v w)
      (fun z _ v hv => g.pos (H z) v hv) hQ hQ1 bb6
      (fun z hz => ⟨z ^ m, pow_ne_zero m (hzne z hz), hfac z hz⟩) gsM v hDG hDQ
    change ContinuousOn P K ∧
      (∀ z ∈ U, P z = b5k (G z) (fderiv ℝ H z 1) (fderiv ℝ H z I)) ∧
        MemLp (fun z => fderiv ℝ P z v) 2 (volume.restrict (K ∩ U)) at hh
    rwa [inter_eq_right.mpr hUK] at hh
  obtain ⟨hPc, aQg, hP1⟩ := hpart 1 (Or.inl rfl)
  refine ⟨hPc, aQg, ?_, hP1, (hpart I (Or.inr rfl)).2.2⟩
  intro z hz
  have h4H : amD H z ≠ 0 := by
    rw [hfac z hz]
    exact smul_ne_zero (pow_ne_zero m (hzne z hz)) (bb6 z (hUK hz))
  obtain ⟨ha, hb⟩ := b97 H z
  have hp := eL0 (G z) (fun v hv => g.pos (H z) v hv) h4H
    (by simpa only [ha, hb] using (gsM z hz).2)
  simpa +instances only [ha] using! hp
end PoincareMT.amO
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff
namespace PoincareMT.atB
open amO
theorem tQW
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
      ahO (amD H) z = bfp D H z (amD H z)) :
    (∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0,
      fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z = 0) ∨
      ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0,
        fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z = 0 → z = 0 := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  let L := fun q => bOS (cQe (g.inner q) (V q) j)
  let F := b92 H L r
  let A := gsJ D H L r
  have hG : ContDiffOn ℝ ∞ g.jd U :=
    (contDiff_iff_contDiffAt.mpr g.afL).contDiffOn
  have hL : ContDiffOn ℝ ∞ L U := bOS.contDiff.comp_contDiffOn
    (oll j hG hV hj)
  have hunit (z : ℂ) (hz : z ∈ K) : IsUnit (L (H z)) :=
    olp _ _ j (hj _ (hHU hz)) (g.pos _)
  have hWsub : W ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  obtain ⟨hFc, hAc⟩ := k2r D hr hU hL hH hHU hunit
  obtain ⟨hFi, hAi, hFeq⟩ := k2s D hU hL hHi
    (hHU.mono hWsub Subset.rfl) (fun z hz => hunit z (hWsub hz)) heq
  have hzero (z : ℂ) (hz : z ∈ K) : F z = 0 ↔ fderivWithin ℝ H K z = 0 := by
    rw [← jrY H r z]
    constructor
    · intro h
      have hh := congrArg (fun v => Ring.inverse (L (H z)) v) h
      change (Ring.inverse (L (H z)) * L (H z)) (aEQ H r z) = _ at hh
      rw [Ring.inverse_mul_cancel _ (hunit z hz)] at hh
      simpa using hh
    · intro h
      change L (H z) (aEQ H r z) = 0
      rw [h, map_zero]
  have hr2 : 0 < r / 2 := half_pos hr
  have hK2 : closedBall (0 : ℂ) (r / 2) ∩ {z | 0 ≤ z.im} ⊆ K := by
    intro z hz
    exact ⟨closedBall_subset_closedBall (by linarith) hz.1, hz.2⟩
  have hW2 : ball (0 : ℂ) (r / 2) ∩ {z | 0 < z.im} ⊆ W := by
    intro z hz
    exact ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hreal (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r / 2)) (hi : z.im = 0) :
      c9s j (F z) = F z := by
    have b93 : ‖z‖ < r := (mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have hm : z ∈ K := ⟨mem_closedBall_zero_iff.mpr b93.le, by simp [hi]⟩
    have hmr : (z.re : ℂ) ∈ K := he.symm ▸ hm
    have hh := olq j hI hU hc oO hH hHU u7 hinv hVeq hj afn
      (by simpa only [he] using b93)
      (abP (z.re : ℂ) hmr).1 (abP (z.re : ℂ) hmr).2
    exact Eq.mp (congrArg (fun w => c9s j (F w) = F w) he) hh
  obtain ⟨A0, R, B, _, _, _, _, _, _, _, _, _, hcases⟩ :=
    olb (c9s j) (olm j)
      (oln j) hr2 (hFc.mono hK2) (hFi.mono hW2)
      (hAc.mono hK2) (hAi.mono hW2)
      (fun z hz hi => hFeq z (hW2 ⟨hz, hi⟩)) hreal
  have fIV : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, z ∈ K := by
    have hball : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ball (0 : ℂ) r :=
      isOpen_ball.mem_nhds (mem_ball_self hr)
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hi
    exact ⟨ball_subset_closedBall hz, hi⟩
  rcases hcases with hlocal | ⟨m, Q, _, _, hQ0, hQc, xg⟩
  · left
    filter_upwards [hlocal, fIV] with z hz hzK
    exact (hzero z hzK).mp hz
  · right
    filter_upwards [xg, fIV,
      (hQc.eventually_ne hQ0).filter_mono nhdsWithin_le_nhds] with z hzf hzK hzQ hz
    by_contra hne
    have hp : z ^ m ≠ 0 := pow_ne_zero m hne
    exact (smul_ne_zero hp hzQ) (hzf.symm.trans ((hzero z hzK).mpr hz))
end PoincareMT.atB
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
namespace awl
variable {kappa : ℝ} (B : awl kappa)
local instance afn3 : Qb B.carrier.carrier := B.carrier.topologicalSpace
local instance afn4 : Qk B.carrier.carrier := B.carrier.measurableSpace
local instance afn5 : Qo B.carrier.carrier := B.carrier.borelSpace
local instance afn6 : Qd (Qa ℝ (Fin 3)) B.carrier.carrier :=
  B.carrier.chartedSpace
local instance afn7 : Qg (𝓡 3) ∞ B.carrier.carrier := B.carrier.isManifold
local instance afn8 : T2Space B.carrier.carrier := B.carrier.t2Space
local instance afn9 : T3Space B.carrier.carrier := B.carrier.t3Space
local instance afoa : SecondCountableTopology B.carrier.carrier := B.carrier.abd
local instance afob : Qt B.carrier.carrier := B.connectedSpace
theorem yFA
    (P : auG) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ 0 → ∀ x : B.carrier.carrier,
      |(B.flow.flow.connection t).iQ x| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := B.flow.a72 0 le_rfl
  refine ⟨3 * C, by positivity, ?_⟩
  intro t ht x
  rw [abs_of_nonneg (show 0 ≤ (B.flow.flow.connection t).iQ x from
    Real.sqrt_nonneg _)]
  exact (P.bmQ B.carrier.carrier B.flow t 0 ht le_rfl x).trans
    (((B.flow.flow.connection 0).b82 x).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound x)) (by norm_num)))
end awl
namespace ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoc (C : d5 3) : Qt C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {kappa : ℝ} (S : ami kappa)
theorem mdF
    (P : auG)
    (cQc : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ t : ℝ, t ≤ 0 → ∀ x : (S.term k).carrier.carrier,
        x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base r →
          |((S.term k).flow.flow.connection t).iQ x| ≤ C) :
    bwv S := by
  classical
  choose B hB hbound using fun k ↦ (S.term k).yFA P
  intro r hr
  obtain ⟨C, hC, cQc⟩ := cQc r hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp cQc
  refine ⟨C + ∑ j ∈ Finset.range N, B j, add_nonneg hC
    (Finset.sum_nonneg fun j _ ↦ hB j), ?_⟩
  intro k
  change ∀ t : ℝ, t ≤ 0 → ∀ x : (S.term k).carrier.carrier,
    x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base r →
      |((S.term k).flow.flow.connection t).iQ x| ≤ _
  intro t ht x hx
  by_cases hk : N ≤ k
  · exact (hN k hk t ht x hx).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hB j))
  · have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hk)
    exact (hbound k t ht x).trans
      ((Finset.single_le_sum (fun j _ ↦ hB j) hkN).trans (le_add_of_nonneg_left hC))
theorem yFB
    (P : auG) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k : ℕ, ∀ t : ℝ, t ≤ 0 → ∀ x : (S.term k).carrier.carrier,
      x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base (L k) →
        |((S.term k).flow.flow.connection t).iQ x| ≤ C) :
    bwv S := by
  apply S.mdF P
  intro r _
  refine ⟨C, hC, ?_⟩
  filter_upwards [hL.eventually_ge_atTop r] with k hk t ht x hx
  exact hbound k t ht x (lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hk))
end ami
section yFC
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afod (C : d5 3) : Qt C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
theorem yFc
    (P : auG)
    (C : ℕ → d5 3) (K : ∀ k, oz 3 (C k).carrier)
    {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 ≤ ν) (aaS : ∀ k, (K k).kappa = κ)
    (p x : ∀ k, (C k).carrier) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (hx : ∀ k, x k ∈ ((K k).flow.metric 0).ball (p k) (r k))
    (z9 : ∀ k, ENNReal.ofReal (ν * r k ^ 3) ≤
      m7 ((K k).flow.metric 0) (((K k).flow.metric 0).ball (p k) (r k)))
    (jg : Tendsto (fun k ↦ r k ^ 2 * ((K k).flow.connection 0).aF (x k))
      atTop atTop) :
    ∃ S : ami κ,
      (∀ k, (S.term k).carrier = C k) ∧ bwv S ∧
      (∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
        ∀ t : ℝ, t ≤ 0 → ∀ y ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base a,
          |((S.term k).flow.flow.connection t).iQ y| ≤ 4) ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
        ENNReal.ofReal ((ν / 27) * a ^ 3) ≤
          m7 ((S.term k).flow.flow.metric 0)
            (((S.term k).flow.flow.metric 0).ball (S.term k).base a) := by
  classical
  choose G q L hGk alq e8Y hnorm hbound hvol using fun k ↦
    yFk P (K k) (p k) (x k)
      (hr k) hν (hx k) (z9 k)
  let S : ami κ := {
    aqS := hκ
    term := fun k ↦ {
      carrier := C k
      connectedSpace := connectedSpace_iff_univ.mpr (C k).connected
      flow := G k
      base := q k
      dct := (hGk k).trans (aaS k)
      bC9 := hnorm k
    }
  }
  have hL : Tendsto L atTop atTop := by
    have h := (Real.tendsto_sqrt_atTop.comp jg).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    convert h using 1
    ext k
    rw [e8Y k, Function.comp_apply, Real.sqrt_mul (sq_nonneg (r k)),
      Real.sqrt_sq (hr k).le]
  refine ⟨S, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · exact S.yFB P L hL (by norm_num) hbound
  · intro a _
    filter_upwards [hL.eventually_ge_atTop a] with k hk t ht y hy
    exact hbound k t ht y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hk))
  · intro a ha
    filter_upwards [hL.eventually_ge_atTop a] with k hk
    exact hvol k a ha hk
end yFC
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle Filter
open PoincareMT.bY.Frame
open scoped Manifold ContDiff Topology InnerProductSpace Classical
namespace PoincareMT.bfX
private theorem yy1
    {X E : Type*} [Qb X] [Qh E]
    [Qw ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ E) {k : ℕ}
    {T : X → aei E k} {S : Set X}
    (h : ∀ v : Fin k → ι, Qr (fun x => T x (fun i => e (v i))) S) :
    Qr T S := by
  let C : aei E k →ₗ[ℝ] ((Fin k → ι) → ℝ) :=
    { toFun := fun R v => R (fun i => e (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hC : Function.Injective C := by
    intro A B heq
    apply aei.toMultilinear.injective
    apply Module.Basis.ext_multilinear (fun _ => e)
    intro v
    exact congrFun heq v
  obtain ⟨L, hL⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hC)
  have hLC (R : aei E k) : L (C R) = R :=
    congrArg (fun f : aei E k →ₗ[ℝ] aei E k => f R) hL
  have hc : Qr (fun x => C (T x)) S := continuousOn_pi.mpr h
  have hd := L.toContinuousLinearMap.continuous.comp_continuousOn hc
  change Qr (fun x => L (C (T x))) S at hd
  simpa only [hLC] using hd
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem yy2
    (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (hscalar : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (Ico a b ×ˢ univ))
    (c : ℝ) {d : ℝ} (hd : d < b) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    ∃ (O : M → Set M), (∀ p, IsOpen (O p)) ∧ (∀ p, p ∈ O p) ∧
      ∃ e : ∀ p x, x ∈ O p →
          aei (TangentSpace (𝓡 3) p) 2 ≃ₗᵢ[ℝ]
            aei (TangentSpace (𝓡 3) x) 2,
        (∀ p x hx, e p x hx '' a1Q c = a1Q c) ∧
        ∀ p, ContinuousOn (fun z : M × ℝ =>
          if hx : z.1 ∈ O p then
            (e p z.1 hx).symm (dFV F aDO z.2 z.1)
          else 0) (O p ×ˢ Icc a d) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  choose r Y hr hrU hY oC hpar P hP using
    fun p : M => (F.connection a).odu p
  let O (p : M) := aO.cZg (n := 3) p (r p)
  let e (p x : M) (hx : x ∈ O p) := aei.transport (P p ⟨x, hx⟩) 2
  refine ⟨O, fun p => aO.fcm p (r p),
    fun p => aO.fco p (hr p), e, ?_, ?_⟩
  · intro p x hx
    exact mb8 (P p ⟨x, hx⟩) c
  · intro p
    apply yy1 (stdOrthonormalBasis ℝ
      (TangentSpace (𝓡 3) p)).toBasis
    intro v
    let W (i : Fin 2) (x : M) := aO.aVB p
      (Y p (stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) p) (v i))) x
    have hW (i : Fin 2) (x : M) (hx : x ∈ O p) :
        ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% (W i)) x :=
      aO.dlC p
        (hY p _).contDiffAt hx.1
    let Z (i : Fin 2) (z : ℝ × M) := anK F z.1 z.2 (W i z.2)
    have hZ (i : Fin 2) (z : ℝ × M) (hz : z ∈ Ico a b ×ˢ O p) :
        ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
          (fun z => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) z.2 (Z i z))
          (Ico a b ×ˢ O p) z := by
      have htr := ((lGt F) z ⟨hz.1, trivial⟩).mono
        (prod_mono Subset.rfl (subset_univ (O p)))
      exact htr.clm_bundle_apply
        (((hW i z.2 hz.2).comp z contMDiffAt_snd).contMDiffWithinAt)
    have hcoeff : ContinuousOn (fun z : ℝ × M =>
        (F.connection z.1).bed z.2 ![Z 0 z, Z 1 z])
        (Ico a b ×ˢ O p) := by
      intro z hz
      have hsub : Ico a b ×ˢ O p ⊆ Ico a b ×ˢ (univ : Set M) :=
        prod_mono Subset.rfl (subset_univ (O p))
      have hR := (hscalar z ⟨hz.1, trivial⟩).mono hsub
      have hG := (F.smooth z ⟨hz.1, trivial⟩).mono hsub
      have hpair := (contMDiffWithinAt_totalSpace.mp
        (hG.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
          (hZ 0 z hz) (hZ 1 z hz))).2
      exact (((hR.div_const 2).mul hpair).sub
        (p3e F hz.1 hz.2
          (Z 0) (Z 1) (hZ 0 z hz) (hZ 1 z hz))).continuousWithinAt
    have hswap := hcoeff.comp continuous_swap.continuousOn
      (show MapsTo Prod.swap (O p ×ˢ Icc a d) (Ico a b ×ˢ O p) from
        fun z hz => ⟨⟨hz.2.1, hz.2.2.trans_lt hd⟩, hz.1⟩)
    apply hswap.congr
    intro z hz
    dsimp only
    rw [dif_pos hz.1]
    change dFV F aDO z.2 z.1
      (fun i => P p ⟨z.1, hz.1⟩ (stdOrthonormalBasis ℝ
        (TangentSpace (𝓡 3) p) (v i))) = _
    simp only [mb9, hP]
    congr 2
    ext i
    fin_cases i <;> rfl
end PoincareMT.bfX
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open PoincareMT.bfX PoincareMT.bY.Frame
open scoped Manifold ContDiff Topology InnerProductSpace
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local instance (x : M) : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem yy7
    {E : M → Type*} [∀ x, Qh (E x)]
    [∀ x, Qw ℝ (E x)] [∀ x, FiniteDimensional ℝ (E x)]
    (D : aO g)
    (e : ∀ x, E x ≃ₗ[ℝ] Qc (𝓡 3) x)
    (he : ∀ x v w, g.inner x (e x v) (e x w) = inner ℝ v w)
    (T : (x : M) → aei (Qc (𝓡 3) x) 2)
    (hT : vX (fun x v => T x v))
    (p : M) (c : ℝ)
    (q : aei (E p) 2 × aei (E p) 2)
    (hq : q ∈ Poincare.acI.bV7 (a1Q c))
    (aaD : ⟪q.2, aei.toMultilinear.symm
        ((aei.toMultilinear (T p)).compLinearMap (fun _ => (e p).toLinearMap)) -
          q.1⟫_ℝ = Metric.infDist
        (aei.toMultilinear.symm
          ((aei.toMultilinear (T p)).compLinearMap (fun _ => (e p).toLinearMap)))
        (a1Q c))
    (hmax : IsLocalMax (fun x => Metric.infDist
        (aei.toMultilinear.symm
          ((aei.toMultilinear (T x)).compLinearMap (fun _ => (e x).toLinearMap)))
        (a1Q c)) p) :
    ⟪q.2, aei.toMultilinear.symm
      ((aei.toMultilinear (D.dOl hT p)).compLinearMap
        (fun _ => (e p).toLinearMap))⟫_ℝ ≤ 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let L (x : M) : E x ≃ₗᵢ[ℝ] Qc (𝓡 3) x := (e x).isometryOfInner (he x)
  let P (x : M) := aei.transport (L x) 2
  have hpull (x : M) : (P x).symm (T x) =
      aei.toMultilinear.symm
        ((aei.toMultilinear (T x)).compLinearMap (fun _ => (e x).toLinearMap)) := by
    apply aei.ext
    intro v
    change T x (fun i => L x (v i)) = T x (fun i => e x (v i))
    congr 1
  have hmap (x : M) : P x '' a1Q c = a1Q c :=
    mb8 (L x) c
  have hdist (x : M) : Metric.infDist (T x) (a1Q c) =
      Metric.infDist ((P x).symm (T x)) (a1Q c) :=
    Poincare.acI.mcc (P x) (hmap x) (T x)
  have hq' := Poincare.acI.iB7 (P p) hq
  rw [hmap] at hq'
  have mcd : ⟪P p q.2, T p - P p q.1⟫_ℝ =
      Metric.infDist (T p) (a1Q c) := by
    rw [Poincare.acI.jZM, hdist]
    exact aaD
  have cq8 : IsLocalMax (fun x => Metric.infDist (T x) (a1Q c)) p := by
    simpa only [hdist, hpull] using hmax
  have h := D.yy8 p c T hT
    (P p q.1, P p q.2) hq' mcd cq8
  have hinner := (P p).inner_map_map q.2 ((P p).symm (D.dOl hT p))
  rw [(P p).apply_symm_apply] at hinner
  rw [hinner] at h
  exact h
end PoincareMT.aO
namespace PoincareMT.bfX
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem yy9
    (F : bY 3 M (Ico a b))
    (aDO : ∀ s, (F.connection s).adt)
    (hab : a < b) {t : ℝ} (ht : t ∈ Ico a b) (p : M) (c : ℝ) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    ∀ q : aei (TangentSpace (𝓡 3) p) 2 × aei (TangentSpace (𝓡 3) p) 2,
      q ∈ Poincare.acI.bV7 (a1Q c) →
      ⟪q.2, dFV F aDO t p - q.1⟫_ℝ =
        Metric.infDist (dFV F aDO t p) (a1Q c) →
      IsLocalMax (fun x => Metric.infDist
        (dFV F aDO t x) (a1Q c)) p →
      ⟪q.2, iB8 F aDO t p⟫_ℝ ≤ 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  intro q hq aaD hmax
  let D := F.connection t
  let T (x : M) := D.a4s (aDO t) x
  have hT : vX (fun x v => T x v) := by
    simpa only [T, aO.cJR] using
      D.eWC (aDO t)
  let e (x : M) := (dDA F t x).toLinearEquiv
  have hpull (x : M) : aei.toMultilinear.symm
      ((aei.toMultilinear (T x)).compLinearMap (fun _ => (e x).toLinearMap)) =
      dFV F aDO t x := by
    apply aei.ext
    intro v
    rfl
  have ab7 : aei.toMultilinear.symm
      ((aei.toMultilinear (D.dOl hT p)).compLinearMap
        (fun _ => (e p).toLinearMap)) =
      iB8 F aDO t p := by
    apply aei.ext
    intro v
    simp only [LinearEquiv.apply_symm_apply, MultilinearMap.compLinearMap_apply,
      aO.hN9, p3l,
      T, aO.cJR]
    rw [← jLI F t p]
    rfl
  have h := D.yy7 e
    (fky F hab ht) T hT p c q hq
    (by simpa only [hpull] using aaD) (by simpa only [hpull] using hmax)
  rwa [ab7] at h
end PoincareMT.bfX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open PoincareMT.adN
open scoped Topology NNReal Manifold ContDiff
universe u v
namespace PoincareMT.M30
theorem yL5
    {ι : Type u} [Nonempty ι] {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type v} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (e : ∀ k i, Piece U i → M k)
    (D : ∀ i j, C(Piece U i × Piece U j, ℝ))
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    {W : Set ℝ} (hW : IsOpen W) (cKv : Set.OrdConnected W)
    (hzero : (0 : ℝ) ∈ W)
    {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (M k) (J k))
    (htime : ∀ a b : ℝ, Icc a b ⊆ W →
      ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (B : ι → ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (aHj : ∀ i, ContDiffOn ℝ ∞ (B i) (W ×ˢ U i))
    (bfJ : ∀ i m K, IsCompact K → K ⊆ W ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN k).metric z.1).c7
            (aeT U hU (e k i)) z.2))
      (iteratedFDeriv ℝ m (B i)) atTop K)
    (mo : ∀ t ∈ W, ∀ i x, x ∈ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((aeN k).metric t).c7
          (aeT U hU (e k i)) x v v) :
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
    let O := a7W hD L he c hc jG hopen hconn
    let hO := cIh U hU hD L he c hc jG hopen hconn hsmooth hbound
    letI := atE U hU O
    letI := aQU U hU O hO
    ∃ (g : ℝ → ∀ i, a7w U hU i)
      (lV : ∀ t, bK7 U hU O (g t))
      (F : bY n (Quotient O.setoid) W),
      F.metric = (fun t => bof U hU O hO (g t) (lV t)) ∧
      (∀ t ∈ W, ∀ i (x : Piece U i) v w,
        (g t i).inner x v w = B i (t, x) v w) ∧
      ∀ i m K, IsCompact K → K ⊆ W ×ˢ U i → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
            ((aeN k).metric z.1).c7
              (aeT U hU (e k i)) z.2))
        (iteratedFDeriv ℝ m
          (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
            (F.metric z.1).c7
              (aeT U hU (O.include i)) z.2)) atTop K := by
  classical
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let O := a7W hD L he c hc jG hopen hconn
  let hO := cIh U hU hD L he c hc jG hopen hconn hsmooth hbound
  let := atE U hU O
  let := aQU U hU O hO
  have bxy : W.Nontrivial := by
    obtain ⟨a, b, _, f01, eyQ⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (hW.mem_nhds hzero)
    have hab : (0 : ℝ) ∈ Ioo a b := Icc_mem_nhds_iff.mp f01
    refine ⟨0, hzero, b / 2, eyQ ⟨?_, ?_⟩, ?_⟩ <;>
      rcases hab with ⟨ha, hb⟩ <;> linarith
  have bfK (i : ι) : TendstoLocallyUniformlyOn
      (fun k z => ((aeN k).metric z.1).c7
        (aeT U hU (e k i)) z.2)
      (B i) atTop (W ×ˢ U i) :=
    aF4.ckD
      (hW.prod (hU i)) (bfJ i 0)
  have iC6 : ∀ t ∈ W, ∀ i, TendstoLocallyUniformlyOn
      (fun k => ((aeN k).metric t).c7
        (aeT U hU (e k i)))
      (fun x => B i (t, x)) atTop (U i) := by
    intro t ht i
    exact (bfK i).comp (fun x => (t, x)) (fun _ hx => ⟨ht, hx⟩)
      (continuous_const.prodMk continuous_id).continuousOn
  obtain ⟨g, lV, hcoeff, acg, _⟩ :=
    mfv U hU hD L he c hc jG
      hopen hconn hsmooth 0 hzero (fun k => (aeN k).metric) B iC6
      aHj mo hbound
  have hlocal : ∀ i, ∃ F : bY n (Piece U i) W,
      F.metric = fun t => g t i := by
    intro i
    exact yL6 U hU hW cKv bxy
      aeN htime i (fun k => e k i) (fun k => hsmooth k i) (fun t => g t i)
      (acg i) (B i) (fun t ht => hcoeff t ht i) (bfJ i)
  choose aGh cbN using hlocal
  obtain ⟨F, hF⟩ := mfw U hU O hO
    g lV aGh cbN
  refine ⟨g, lV, F, hF, hcoeff, ?_⟩
  intro i m K hK hKW
  have yL7 : EqOn
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
        (F.metric z.1).c7
          (aeT U hU (O.include i)) z.2)
      (B i) (W ×ˢ U i) := by
    rw [hF]
    exact mfx U hU O hO
      (fun i t => g t i) lV B hcoeff i
  exact (bfJ i m K hK hKW).congr_right
    ((baA (hW.prod (hU i)) yL7.symm m).mono hKW)
end PoincareMT.M30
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
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem pez
    (hconv : aqw G e)
    {U : Set G.limit.carrier.carrier} (hU : IsOpen U)
    (hcompact : Qq (closure U)) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ k in atTop,
      m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
          ((fun x ↦ ((e k).toFun (0, x)).2) '' U) ≤
        ENNReal.ofReal C ^ 3 * m7 (G.limit.flow.flow.metric 0) U ∧
      m7 (G.limit.flow.flow.metric 0) U ≤
        ENNReal.ofReal C ^ 3 *
          m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
            ((fun x ↦ ((e k).toFun (0, x)).2) '' U) := by
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j,
    hconv.ino hcompact hC] with k hk d7
  let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
  let g := G.limit.flow.flow.metric 0
  let h := (S.term (G.subsequence k)).flow.flow.metric 0
  have hUE : U ⊆ E.source := subset_closure.trans (hj.trans (hmono hk))
  have hE : Qe (𝓡 3) (𝓡 3) 1 E E.source :=
    ((e k).gCY (mem_Iic.mpr le_rfl)
      (G.ae9 k)).of_le (by simp)
  have hEi : Qe (𝓡 3) (𝓡 3) 1 E.symm E.target :=
    ((e k).gCZ (mem_Iic.mpr le_rfl)
      (G.ae9 k)).of_le (by simp)
  have hEd : E.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hE.mdifferentiableOn one_ne_zero, hEi.mdifferentiableOn one_ne_zero⟩
  have hf : ∀ x ∈ U, ∀ v : Qc (𝓡 3) x,
      h.cV (E x) (mfderiv (𝓡 3) (𝓡 3) E x v) ≤ C * g.cV x v :=
    fun x hx v ↦ (d7 x (subset_closure hx) v).1
  have hb : ∀ x ∈ U, ∀ v : Qc (𝓡 3) x,
      g.cV x v ≤ C * h.cV (E x) (mfderiv (𝓡 3) (𝓡 3) E x v) :=
    fun x hx v ↦ (d7 x (subset_closure hx) v).2
  have hu := g.ckW h E hU hUE hE
    (zero_lt_one.trans hC) hf hU.measurableSet (Subset.refl U)
  have him : IsOpen (E '' U) := E.isOpen_image_of_subset_source hU hUE
  have hinv := g.cGW h E hEd hUE hb
  have hl := h.ckW g E.symm him
    (by rintro _ ⟨x, hx, rfl⟩; exact E.map_source (hUE hx))
    hEi (zero_lt_one.trans hC) hinv him.measurableSet (Subset.refl _)
  have wL : E.symm '' (E '' U) = U := by
    rw [image_image]
    exact Set.EqOn.image_eq_self (fun x hx ↦ E.left_inv (hUE hx))
  rw [wL] at hl
  simpa only [auP, g, h, E,
    aGJ.wem] using And.intro hu hl
theorem weX
    (hconv : aqw G e)
    {U : Set G.limit.carrier.carrier} (hU : IsOpen U)
    (hcompact : Qq (closure U)) :
    Tendsto (fun k ↦
      m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
        ((fun x ↦ ((e k).toFun (0, x)).2) '' U)) atTop
      (𝓝 (m7 (G.limit.flow.flow.metric 0) U)) :=
  Poincare.jK7
    (V := fun _ ↦ m7 (G.limit.flow.flow.metric 0) U)
    (r := 0) 3 continuousAt_const
    (fun _ hC ↦ (hconv.pez hU hcompact hC).mono fun _ h ↦ h.1)
    (fun _ hC ↦ (hconv.pez hU hcompact hC).mono fun _ h ↦ h.2)
theorem weY
    (hconv : aqw G e)
    (A : nJ (G.limit.flow.flow.metric 0)) :
    Tendsto (fun k ↦
      m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
        ((fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier)) atTop
      (𝓝 (m7 (G.limit.flow.flow.metric 0) A.carrier)) :=
  hconv.weX A.rO
    (A.djY (G.limit.flow.complete 0 le_rfl))
end aqw
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem zlW
    {ι : Type*} {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    {E : ℕ → Set (Quotient O.setoid)}
    (hE : ∀ k, IsOpen (E k)) (a4k : Monotone E) (a1g : (⋃ k, E k) = univ)
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (f : ∀ k, Quotient O.setoid → M k)
    (hf : letI := atE U hU O
      ∀ k, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (f k) (E k))
    {e : ∀ k i, Piece U i → M k}
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (akM : ∀ i C, IsCompact C → TendstoUniformlyOn
      (fun k x => dist (f k (O.include i x)) (e k i x)) (fun _ => 0) atTop C)
    (a0E : ∀ i m K, IsCompact K → K ⊆ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (azr U hU
          (fun x => Function.invFun (e k i) (f k (O.include i x)))))
      (iteratedFDeriv ℝ m id) atTop K)
    {T : ℝ} {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (M k) (J k))
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (B : ι → ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (Iio T ×ˢ U i))
    (bfW : ∀ i m K, IsCompact K → K ⊆ Iio T ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (fun y => ((aeN k).metric y.1).c7
          (aeT U hU (e k i)) y.2))
      (iteratedFDeriv ℝ m (B i)) atTop K) :
    ∀ i m K, IsCompact K → K ⊆ Iio T ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (fun y => ((aeN k).metric y.1).c7
          (aeT U hU (f k ∘ O.include i)) y.2))
      (iteratedFDeriv ℝ m (B i)) atTop K := by
  apply mfK U hU O hO
    hE a4k a1g f hf L he c hc jG hopen hconn hsmooth akM a0E
    (Iio T) isOpen_Iio (fun k ↦ (aeN k).metric) B hB ?_ bfW
  intro i z hz
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hzT : z.1 < T := hz.1
  let a := z.1 - 1
  let b := (z.1 + T) / 2
  have ha : a < z.1 := by dsimp [a]; linarith
  have hzb : z.1 < b := by dsimp [b]; linarith
  have hb : b < T := by dsimp [b]; linarith
  refine ⟨Ioo a b ×ˢ U i, isOpen_Ioo.prod (hU i), ⟨⟨ha, hzb⟩, hz.2⟩, ?_⟩
  filter_upwards [htime a b hb] with k hk
  exact gLx U hU
    (hsmooth k i).contMDiff ((aeN k).smooth.mono
      (prod_mono (Ioo_subset_Icc_self.trans hk) (Subset.refl _))) isOpen_Ioo
section zl3
variable {n : ℕ} (D : ℕ → d5 n)
local instance aftU (k : ℕ) :
    Qb (D k).carrier := (D k).topologicalSpace
local instance aftV (k : ℕ) :
    Qd (Qa ℝ (Fin n)) (D k).carrier :=
  (D k).chartedSpace
local instance aftW (k : ℕ) :
    Qg (𝓡 n) ∞ (D k).carrier := (D k).isManifold
noncomputable def zl4
    {ι : Type} [Countable ι]
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O)
    (hclosed : ∀ i j, IsClosed {q : Piece U i × Piece U j |
      O.Rel ⟨i, q.1⟩ ⟨j, q.2⟩})
    [ConnectedSpace (Quotient O.setoid)]
    {T a b : ℝ} (ko : a < 0 ∧ 0 < b) (hb : b ≤ T)
    {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (D k).carrier (J k))
    (p : ∀ k, (D k).carrier)
    (N : ℕ) (hsub : ∀ k, Ioo a b ⊆ J (k + N))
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
    {G : adL
        (eyR D aeN p N hsub (ko.1.trans ko.2)) //
      G.f9.aio (G.m4.w9 0)} := by
  let C := O.cl1 U hU hO hclosed
  letI := atE U hU O
  letI := aQU U hU O hO
  let zl5 : anZ n a b C :=
    C.beo F q (fun _ ht ↦ ht.2.trans_le hb) (ko.1.trans ko.2)
  let S := eyR D aeN p N hsub (ko.1.trans ko.2)
  have hem : ∀ k, Topology.IsOpenEmbedding (fun x : E k => f (k + N) x) := by
    intro k
    exact (hemb (k + N)).comp (Topology.IsOpenEmbedding.inclusion
      (a4k (by omega : k ≤ k + N)) ((hE k).preimage continuous_subtype_val))
  have hfm : ∀ k, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (f (k + N)) (E k) :=
    fun k x ↦ hf (k + N) ⟨x, a4k (by omega : k ≤ k + N) x.property⟩
  have hwin : Ioo a b ⊆ Iio T := fun _ ht ↦ ht.2.trans_le hb
  let G := mfL U hU O hO hclosed
    S.flow zl5 ayB lV hF hE hEc hEK a4k a1g
    (fun k ↦ f (k + N)) hem hfm hbase (fun k ↦ gM8 (k + N)) B
    (fun i ↦ (bka i).mono (prod_mono hwin (Subset.refl _)))
    (fun t ht ↦ hB t (hwin ht))
    (fun i m K hK hKU V hV ↦ (tendsto_add_atTop_nat N).eventually
      (qO i m K hK (hKU.trans (prod_mono hwin (Subset.refl _))) V hV))
  refine ⟨G, G.mfM ko ?_⟩
  intro A hA
  obtain ⟨j, hj⟩ := alQ A hA
  exact ⟨j, (tendsto_add_atTop_nat N).eventually hj⟩
end zl3
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
theorem zl2
    {ι : Type*} [Nonempty ι] {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (e : ∀ k i, Piece U i → M k)
    (D : ∀ i j, C(Piece U i × Piece U j, ℝ))
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    {T : ℝ} (hT : 0 < T) {J : ℕ → Set ℝ}
    (aeN : ∀ k, bY n (M k) (J k))
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (B : ι → ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (aHj : ∀ i, ContDiffOn ℝ ∞ (B i) (Iio T ×ˢ U i))
    (bfJ : ∀ i m K, IsCompact K → K ⊆ Iio T ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((aeN k).metric z.1).c7
          (aeT U hU (e k i)) z.2))
      (iteratedFDeriv ℝ m (B i)) atTop K)
    (mo : ∀ t ∈ Iio T, ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤ ((aeN k).metric t).c7
        (aeT U hU (e k i)) x v v) :
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
    let O := a7W hD L he c hc jG hopen hconn
    let hO := cIh U hU hD L he c hc jG hopen hconn hsmooth hbound
    letI := atE U hU O
    letI := aQU U hU O hO
    ∃ (g : ℝ → ∀ i, a7w U hU i)
      (lV : ∀ t, bK7 U hU O (g t))
      (F : bY n (Quotient O.setoid) (Iio T)),
      F.metric = (fun t => bof U hU O hO (g t) (lV t)) ∧
      ∀ t ∈ Iio T, ∀ i (x : Piece U i) v w,
        (g t i).inner x v w = B i (t, x) v w := by
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let O := a7W hD L he c hc jG hopen hconn
  let hO := cIh U hU hD L he c hc jG hopen hconn hsmooth hbound
  let := atE U hU O
  let := aQU U hU O hO
  have bfK (i : ι) : TendstoLocallyUniformlyOn
      (fun k z => ((aeN k).metric z.1).c7
        (aeT U hU (e k i)) z.2)
      (B i) atTop (Iio T ×ˢ U i) :=
    aF4.ckD
      (isOpen_Iio.prod (hU i)) (bfJ i 0)
  have iC6 : ∀ t ∈ Iio T, ∀ i, TendstoLocallyUniformlyOn
      (fun k => ((aeN k).metric t).c7
        (aeT U hU (e k i)))
      (fun x => B i (t, x)) atTop (U i) := by
    intro t ht i
    exact (bfK i).comp (fun x => (t, x)) (fun _ hx => ⟨ht, hx⟩)
      (continuous_const.prodMk continuous_id).continuousOn
  obtain ⟨g, lV, hcoeff, acg, _⟩ :=
    mfv U hU hD L he c hc jG
      hopen hconn hsmooth 0 hT (fun k => (aeN k).metric) B iC6
      aHj mo hbound
  have hlocal : ∀ i, ∃ F : bY n (Piece U i) (Iio T),
      F.metric = fun t => g t i := by
    intro i
    exact zl0 U hU aeN htime
      i (fun k => e k i) (fun k => hsmooth k i) (fun t => g t i)
      (acg i) (B i) (fun t ht => hcoeff t ht i) (bfJ i)
  choose aGh cbN using hlocal
  obtain ⟨FQ, hFQ⟩ := mfw U hU O hO
    g lV aGh cbN
  exact ⟨g, lV, FQ, hFQ, hcoeff⟩
end PoincareMT.adN
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem uZ2
    {g₀ : k5} {D : ayb.{u} g₀}
    {W : aFb D.flow} {T : ℝ}
    {P : aMw D.flow T W}
    {K : aO9 D} {C : aRf D K}
    {H : aUv D W P K C}
    {B₀ : aGH}
    {A : baw D W P K C H B₀}
    {S : aPQ.{u}}
    {ag7 : aVC.{u}} {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    {initial : bWU S (P.component (a7T P)) (D.flow.metric 0)}
    {X : boD D W P K C H B₀ A S.quotient ag7 ari}
    (B : jzO S initial X) :
    X.width (a7T P) =
      bdN S.quotient initial.metric
        (P.component (a7T P)).basepoint initial.alpha := by
  rw [X.jzP, B.aPW_eq, B.oMg]
set_option linter.style.haveILetI false in
theorem uZ8
    {A : l5.{u}}
    (S : aPQ.{u})
    (B : aGH.{u})
    (C : aAY A)
    (a8A : RiemannianMetric 3 A.carrier)
    (metric : RiemannianMetric 3 C.carrier.carrier)
    (amg : ∀ x v w,
      a8A.inner (C.inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
        (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = metric.inner x v w)
    (jzQ : gwZ
      (M := C.carrier.carrier)) :
    Nonempty (bWU S C a8A) := by
  letI : Qt C.carrier.carrier := connectedSpace_iff_univ.mpr C.connected
  letI : LocallyPathConnectedSpace C.carrier.carrier :=
    ChartedSpace.locallyPathConnectedSpace
      (Qa ℝ (Fin 3)) C.carrier.carrier
  letI : PathConnectedSpace C.carrier.carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let p := PathConnectedSpace.somePath jzQ.basepoint C.basepoint
  let B2 := B.transport 2 (X := C.carrier.carrier)
  let B3 := B.transport 3 (X := C.carrier.carrier)
  have aRI :
      Subsingleton (HomotopyGroup.Pi 2 C.carrier.carrier C.basepoint) := by
    constructor
    intro a b
    apply Function.LeftInverse.injective (B2.esy p.symm)
    exact jzQ.ff4.elim _ _
  obtain ⟨e⟩ := jzQ.dng
  let xi0 : HomotopyGroup.Pi 3 C.carrier.carrier jzQ.basepoint :=
    e.symm (Multiplicative.ofAdd (1 : ℤ))
  have u0M : xi0 ≠ 1 := by
    intro hzero
    have heq : Multiplicative.ofAdd (1 : ℤ) = 1 := by
      calc
        Multiplicative.ofAdd (1 : ℤ) = e xi0 := by simp [xi0]
        _ = e 1 := by rw [hzero]
        _ = 1 := map_one e
    change (1 : ℤ) = 0 at heq
    norm_num at heq
  let xi := bfF.map B3 p xi0
  have hxi : xi ≠ 1 := by
    intro hzero
    apply u0M
    calc
      xi0 = bfF.map B3 p.symm xi :=
        (B3.esy p xi0).symm
      _ = bfF.map B3 p.symm 1 := by rw [hzero]
      _ = 1 := B3.map_one p.symm
  let core := S.core C.compact C.connected C.basepoint aRI
  let alpha := core.boE.symm xi
  refine ⟨{ metric := metric
            amg := amg
            aRI := aRI
            alpha := alpha
            nonzero := ?_ }⟩
  change core.boE alpha ≠ 1
  simpa only [alpha, MulEquiv.apply_symm_apply] using hxi
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure bWX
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
    (HX : cAt X) where
  T₁ : ℝ
  T₂ : ℝ
  ordered : 0 ≤ T₁ ∧ T₁ ≤ T₂ ∧ T₂ ≤ T
  esz : jzS
    (↑P.lG : Set ℝ) T₁ T₂
def bWX.start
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
    (I : bWX X HX) : Set.Icc (0 : ℝ) T :=
  ⟨I.T₁, I.ordered.1, I.ordered.2.1.trans I.ordered.2.2⟩
def bWX.time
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
    (I : bWX X HX)
    (t : Set.Icc I.T₁ I.T₂) : Set.Icc (0 : ℝ) T :=
  ⟨t.1, I.ordered.1.trans t.2.1, t.2.2.trans I.ordered.2.2⟩
noncomputable def bLW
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
    (I : bWX X HX) (t : ℝ) : ℝ :=
  let w₁ := X.width I.start
  let a₁ := 1 + 4 * I.T₁
  let a := 1 + 4 * t
  w₁ * Real.rpow (a / a₁) ((3 : ℝ) / 4) +
    2 * Real.pi * Real.rpow a₁ ((1 : ℝ) / 4) * Real.rpow a ((3 : ℝ) / 4) -
    2 * Real.pi * a
structure oMw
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
    (I : bWX X HX) where
  fNd : ∀ t : Set.Icc I.T₁ I.T₂, 0 < 1 + 4 * t.1
  u00 : bLW I I.T₁ = X.width I.start
  jzX : ∀ t : Set.Icc I.T₁ I.T₂,
    Qm (bLW I) (-2 * Real.pi +
      3 * bLW I t.1 / (1 + 4 * t.1)) t.1
  oMx : ∀ t : Set.Icc I.T₁ I.T₂,
    X.width (bWX.time I t) ≤ bLW I t.1
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Topology
namespace PoincareMT
theorem u3L
    {a s : ℝ} {f G : ℝ → ℝ}
    (has : a < s)
    (hbound : ∀ t, t ∈ Ioo a s → f t ≤ G t)
    (hleft : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t, t ∈ Icc a s → s - δ < t → t < s → f s ≤ f t + ε)
    (hG : ContinuousAt G s) : f s ≤ G s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδ, eMs⟩ := hleft (ε / 2) (by linarith)
  have j4 : G s < G s + ε / 2 := by linarith
  have hnhds : G ⁻¹' Iio (G s + ε / 2) ∈ 𝓝 s :=
    hG.preimage_mem_nhds (Iio_mem_nhds j4)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let d : ℝ := min (δ / 2) (min ((s - a) / 2) (r / 2))
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  let t : ℝ := s - d
  have hta : a < t := by
    dsimp [t]
    have bOo : d ≤ (s - a) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hts : t < s := by
    dsimp [t]
    linarith
  have hst : s - δ < t := by
    dsimp [t]
    have bOo : d ≤ δ / 2 := min_le_left _ _
    linarith
  have htmem : t ∈ Ioo a s := ⟨hta, hts⟩
  have hfg := hbound t htmem
  have hfs := eMs t ⟨le_of_lt hta, hts.le⟩ hst hts
  have habs : dist t s < r := by
    rw [Real.dist_eq]
    dsimp [t]
    have bOo : d ≤ r / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hdr : d < r := lt_of_le_of_lt bOo (by linarith)
    simpa [abs_of_nonneg hd.le] using hdr
  have hGt : G t < G s + ε / 2 := by
    apply hball
    exact habs
  linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow} {T : ℝ}
  {P : aMw D.flow T W}
  {K : aO9 D} {C : aRf D K}
  {H : aUv D W P K C}
  (B : aGH)
  (A : baw D W P K C H B)
  (aVL : aPQ.{u})
  (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
  (hpost : Nonempty (D.flow.slice S.1).carrier)
  (hdelta : D.flow.parameters.delta S.1 < bST D.flow.aj5)
  (hh : D.flow.parameters.h S.1 < bSU D.flow.aj5)
  (eta : ℝ) (jh : 0 < eta)
theorem u26
    (s : Set.Icc (0 : ℝ) T)
    (hs : (D.flow.event S.1 hS).kQ < s.1) (hsS : s.1 < S.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event S.1 hS).kQ s.1))
    (pre : b05 aVL.quotient (P.component s))
    (aEL : pre.a8A = D.flow.metric s.1)
    (post : b05 aVL.quotient (H.aEw S hS hpost).child)
    (gw8 : post.metric = (H.aEw S hS hpost).bSW)
    (f : ContinuousMap (H.aEw S hS hpost).parent.carrier.carrier
      (H.aEw S hS hpost).child.carrier.carrier)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f)
    (hhom : f.Homotopic (A.cH3 S hS hpost hdelta hh).comparison.map)
    (hbound : ∀ x y, (H.aEw S hS hpost).bSW.edist (f x) (f y) ≤
      ENNReal.ofReal (1 + eta) * ((H.aEw S hS hpost).cAu s.1).edist x y)
    (alR : bIH B (P.component s).basepoint
      (H.aEw S hS hpost).child.basepoint
      (f.comp (bAt (esI H S hS hpost s hs hJ)))
      pre.alpha post.alpha) :
    Nonempty {E : gw3 B A aVL.quotient S s hS hpost hdelta hh eta jh //
      E.pre = pre ∧ E.post = post} := by
  let e := esI H S hS hpost s hs hJ
  let F := f.comp (bAt e)
  have hF : Qj (𝓡 3) (𝓡 3) ∞ F := hf.comp e.contMDiff
  obtain ⟨L, p, lp, aeF⟩ := alR
  have d7 := u27 H S hS hpost s hs hsS hJ pre aEL
  have hdist : ∀ x y, post.metric.edist (F x) (F y) ≤
      ENNReal.ofReal (1 + eta) * pre.metric.edist x y := by
    intro x y
    rw [gw8]
    exact u2T pre.metric
      ((H.aEw S hS hpost).cAu s.1)
      (H.aEw S hS hpost).bSW
      (bAt e) e.contMDiff d7 f hbound x y
  refine ⟨⟨{
    pre := pre
    post := post
    oMq := hs
    oMr := hJ
    jzV := icQ H S hS hpost
    u0U := oM7 H S hS hpost
    u0V :=
      (Path.refl (H.aEw S hS hpost).parent.basepoint).cast
        (u2W H S hS hpost) rfl
    gw4 := e
    u0W := fun _ => rfl
    bhk_eq_parent := d7
    f := F
    smooth := hF
    oMs := p
    jzT := lp
    loop := L
    oMt := aeF
    ljZ := oM2 F L
    u0Y := hhom.comp (ContinuousMap.Homotopic.refl _)
    u0Z := gw8
    jzW := hdist
    oMu := u21 pre.metric post.metric
      F hF L jh hdist
    oMv := ?_ }, rfl, rfl⟩⟩
  intro family _hnull hrep
  have h := jAb aVL B F hF L
    (P.component s).basepoint (H.aEw S hS hpost).child.basepoint
    (aVL.core (H.aEw S hS hpost).child.compact
      (H.aEw S hS hpost).child.connected
      (H.aEw S hS hpost).child.basepoint post.aRI)
    pre.alpha lp.loop family hrep
  rw [aeF] at h
  exact h
theorem u28
    (pre : ∀ s : Set.Icc (0 : ℝ) T, b05 aVL.quotient (P.component s))
    (aEL : ∀ s, (pre s).a8A = D.flow.metric s.1)
    (post : b05 aVL.quotient (H.aEw S hS hpost).child)
    (gw8 : post.metric = (H.aEw S hS hpost).bSW)
    (ctp : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : (D.flow.event S.1 hS).kQ < s.1) (_hsS : s.1 < S.1)
      (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event S.1 hS).kQ s.1))
      (f : ContinuousMap (H.aEw S hS hpost).parent.carrier.carrier
        (H.aEw S hS hpost).child.carrier.carrier)
      (_hf : Qj (𝓡 3) (𝓡 3) ∞ f)
      (hbase : f (H.aEw S hS hpost).parent.basepoint =
        (A.cH3 S hS hpost hdelta hh).comparison.da0),
      (∀ alpha, aBg (n := 3) f hbase alpha =
        aBg (A.cH3 S hS hpost hdelta hh).comparison.map
          (A.cH3 S hS hpost hdelta hh).comparison.based alpha) →
      bIH B (P.component s).basepoint
        (H.aEw S hS hpost).child.basepoint
        (f.comp (bAt (esI H S hS hpost s hs hJ)))
        (pre s).alpha post.alpha) :
    Nonempty {F : gw1 B A aVL.quotient S hS hpost hdelta hh eta jh //
      ∀ s iJ aeP aw7 hJ,
        (F.transport s iJ aeP aw7 hJ).pre = pre s ∧
        (F.transport s iJ aeP aw7 hJ).post = post} := by
  classical
  obtain ⟨delta, hd, happ⟩ :=
    (A.cH3 S hS hpost hdelta hh).oM9 eta jh
  have each (s : Set.Icc (0 : ℝ) T) (iJ : S.1 - delta < s.1)
      (aeP : s.1 < S.1) (aw7 : (D.flow.event S.1 hS).kQ < s.1)
      (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event S.1 hS).kQ s.1)) :
      Nonempty {E : gw3 B A aVL.quotient S s hS hpost hdelta hh eta jh //
        E.pre = pre s ∧ E.post = post} := by
    obtain ⟨f, hf, ⟨hbase, hpi⟩, hhom, hbound, _hdegree⟩ := happ s.1 iJ aeP
    exact u26 B A aVL S hS hpost hdelta hh eta jh
      s aw7 aeP hJ (pre s) (aEL s) post gw8 f hf hhom hbound
      (ctp s aw7 aeP hJ f hf hbase hpi)
  refine ⟨⟨{
    delta := delta
    avI := hd
    transport := fun s iJ aeP aw7 hJ =>
      (Classical.choice (each s iJ aeP aw7 hJ)).val }, ?_⟩⟩
  intro s iJ aeP aw7 hJ
  exact (Classical.choice (each s iJ aeP aw7 hJ)).property
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem oM0 (E : Finset ℝ) (s : ℝ) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ t ∈ E, t ≠ s → delta ≤ |t - s| := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a E ha ih =>
    obtain ⟨delta, hd, o8⟩ := ih
    by_cases has : a = s
    · refine ⟨delta, hd, ?_⟩
      intro t ht hts
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact False.elim (hts has)
      · exact o8 t ht hts
    · refine ⟨min delta |a - s|, lt_min hd (abs_pos.mpr (sub_ne_zero.mpr has)), ?_⟩
      intro t ht hts
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (o8 t ht hts)
theorem oMZ
    {F : kW.{u}} {T : ℝ}
    {W : aFb F}
    (P : aMw F T W)
    (s : Set.Icc (0 : ℝ) T) (hs : s.1 < T) :
    ∃ b : ℝ, s.1 < b ∧ b ≤ T ∧ Disjoint F.lG (Set.Ioc s.1 b) := by
  obtain ⟨delta, hd, o8⟩ := oM0 P.lG s.1
  let b := min T (s.1 + delta / 2)
  have hsb : s.1 < b := lt_min hs (by linarith)
  refine ⟨b, hsb, min_le_left _ _, Set.disjoint_left.mpr ?_⟩
  intro t ht ahM
  have htP : t ∈ P.lG := by
    change t ∈ (↑P.lG : Set ℝ)
    rw [P.esH]
    exact ⟨ht, s.2.1.trans ahM.1.le,
      ahM.2.trans (min_le_left _ _)⟩
  have h := o8 t htP (ne_of_gt ahM.1)
  rw [abs_of_pos (sub_pos.mpr ahM.1)] at h
  have ht' := ahM.2.trans (min_le_right T (s.1 + delta / 2))
  linarith
theorem u2m
    {F : kW.{u}} {T : ℝ}
    {W : aFb F}
    (P : aMw F T W) (hT : 0 < T)
    (s : Set.Icc (0 : ℝ) T)
    (hs : s.1 ∉ (↑P.lG : Set ℝ)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ s.1 ∈ Set.Icc a b ∧
      Disjoint F.lG (Set.Ioc a b) ∧
      ∃ delta : ℝ, 0 < delta ∧
        ∀ t : Set.Icc (0 : ℝ) T, |t.1 - s.1| < delta → t.1 ∈ Set.Icc a b := by
  obtain ⟨delta, hd, o8⟩ := oM0 P.lG s.1
  let a := max 0 (s.1 - delta / 2)
  let b := min T (s.1 + delta / 2)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : b ≤ T := min_le_left _ _
  have hab : a < b := by
    dsimp [a, b]
    rw [max_lt_iff]
    exact ⟨lt_min hT (by linarith [s.2.1]),
      lt_min (by linarith [s.2.2]) (by linarith)⟩
  have hsa : a ≤ s.1 := max_le s.2.1 (by linarith)
  have hsb : s.1 ≤ b := le_min s.2.2 (by linarith)
  refine ⟨a, b, ha, hab, hb, ⟨hsa, hsb⟩, ?_, delta / 2, by linarith, ?_⟩
  · apply Set.disjoint_left.mpr
    intro t ht ahM
    have htP : t ∈ P.lG := by
      change t ∈ (↑P.lG : Set ℝ)
      rw [P.esH]
      exact ⟨ht, ha.trans ahM.1.le, ahM.2.trans hb⟩
    have hts : t ≠ s.1 := by
      intro heq
      apply hs
      simpa [heq] using htP
    have h := o8 t htP hts
    have nW := (le_max_right 0 (s.1 - delta / 2)).trans_lt ahM.1
    have apz := ahM.2.trans (min_le_right T (s.1 + delta / 2))
    have : |t - s.1| < delta := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · intro t ht
    obtain ⟨nW, apz⟩ := abs_lt.mp ht
    exact ⟨max_le t.2.1 (by linarith), le_min t.2.2 (by linarith)⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
noncomputable def fgb
    {g₀ : k5}
    (D : ayb.{u} g₀)
    {W : aFb D.flow}
    {T : ℝ} (P : aMw D.flow T W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint D.flow.lG (Set.Ioc a b)) :
    bY 3
      (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).carrier.carrier
      (Set.Icc a b) :=
  jz9
    (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩)
    (D.flow.am3 a b hab
      (fun _u hu => P.afN
        ⟨ha.trans hu.1, hu.2.trans hb⟩) hJ).flow
@[simp] theorem oMT
    {g₀ : k5}
    (D : ayb.{u} g₀)
    {W : aFb D.flow}
    {T : ℝ} (P : aMw D.flow T W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint D.flow.lG (Set.Ioc a b))
    (s : Set.Icc a b) (x v w) :
    ((fgb D P ha hab hb hJ).metric s.1).inner x v w =
      (((D.flow.am3 a b hab
        (fun _u hu => P.afN
          ⟨ha.trans hu.1, hu.2.trans hb⟩) hJ).flow.metric s.1).inner)
        ((P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).inclusion x)
        (mfderiv (𝓡 3) (𝓡 3)
          (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).inclusion x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).inclusion x w) := by
  rfl
@[simp] theorem u1S
    {g₀ : k5}
    (D : ayb.{u} g₀)
    {W : aFb D.flow}
    {T : ℝ} (P : aMw D.flow T W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint D.flow.lG (Set.Ioc a b))
    (s : Set.Icc a b) (x) :
    ((fgb D P ha hab hb hJ).connection s.1).aF x =
      ((D.flow.am3 a b hab
        (fun _u hu => P.afN
          ⟨ha.trans hu.1, hu.2.trans hb⟩) hJ).flow.connection s.1).aF
        ((P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩).inclusion x) := by
  exact u1T
    (P.component ⟨a, ⟨ha, hab.le.trans hb⟩⟩)
    (D.flow.am3 a b hab
      (fun _u hu => P.afN
        ⟨ha.trans hu.1, hu.2.trans hb⟩) hJ).flow s.1 x
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT
theorem u2g
    {M : Type u} [Qb M]
    [Qd lQ M] [Qg (𝓡 3) ∞ M]
    {a b T : ℝ}
    (ag7 : aVC.{u})
    {aoN : aLi.{u}}
    (ari : a1z ag7 aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7 aPI ari)
    (eOB : bY 3 M (Set.Icc a b))
    (ff6 : Set.Icc (0 : ℝ) T → ℝ)
    (events : Set ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hJ : Disjoint events (Set.Ioc a b))
    (input : bLt M a b)
    (anc : input.flow = eOB)
    (eOC : eOA input)
    (oT : ∀ s : Set.Icc a b,
      ff6 ⟨s.1, ⟨ha.trans s.2.1, s.2.2.trans hb⟩⟩ = bhh input s) :
    Nonempty (jzR ag7 ari eOB ff6 events
      (a := a) (b := b) (T := T)) := by
  let predecessors := ljX ag7 aPI ari input eOC
  obtain ⟨conclusion⟩ := bAs M input eOC
  refine ⟨{
    ordered := hab
    inside := ⟨ha, hb⟩
    u0N := hJ
    input := input
    oMh := anc
    eOC := eOC
    predecessors := predecessors
    conclusion := conclusion
    interval := fun s => ⟨s.1, ⟨ha.trans s.2.1, s.2.2.trans hb⟩⟩
    ff7 := fun s => rfl
    ff8 := oT }⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [Qt M] [SecondCountableTopology M]
  [Qk M] [Qo M] {I : mO}
theorem oOB
    (F : bY n M I.domain)
    (P : asF F.metric I)
    (H : bmH (a4j F P))
    {T tau aUx : ℝ}
    (capture : ctB (a4j F P) M I
      P.product.amx (dRa F P) F T aUx)
    (out : eOR (a4j F P) M I
      P.product.amx (dRa F P) F T aUx capture)
    (kB : 0 < tau) (oOC : tau ≤ aUx)
    (x : (a4j F P).Point)
    (hbase : (a4j F P).e9.rW x = T)
    (E : acB (a4j F P) T x) :
    Nonempty (alT (a4j F P) T tau x E) := by
  let G := a4j F P
  let e := P.product.amx
  obtain ⟨q, hq0, _, aKC, _⟩ := out.L.c0N tau kB oOC x.2 x.2
  obtain ⟨p, d7R⟩ := capture.idp 0 tau q
  let z : G.Point := e.tol9 (⟨T - 0, q.agF 0 ⟨le_rfl, q.ordered.le⟩⟩, q.curve 0)
  let y : G.Point := e.tol9
    (⟨T - tau, q.agF tau ⟨q.ordered.le, le_rfl⟩⟩, q.curve tau)
  have hcap : ∀ s ∈ Icc 0 tau, p.curve s ∈ range e.tol9 := by
    intro s _
    rw [cIe F P]
    exact mem_univ _
  let r := capture.bqN 0 tau z y p hcap
  have htrace : EqOn r.curve q.curve (Icc 0 tau) := by
    intro s hs
    have hc := (capture.gxr 0 tau z y p hcap s hs).trans (d7R s hs).symm
    exact congrArg Prod.snd (e.embedding.injective hc)
  have bhb : aEx F T 0 tau r := by
    intro k hk0 u6b
    rw [fgo (F := F) (T := T) kB.le htrace]
    exact aKC k (hk0.trans (htrace ⟨le_rfl, kB.le⟩))
      (u6b.trans (htrace ⟨kB.le, le_rfl⟩))
  have bCD : z ∈ range e.tol9 := by
    rw [cIe F P]
    exact mem_univ _
  have hpmin : ajV p :=
    (out.gxm 0 tau z y oOC bCD p hcap).mpr bhb
  have hz : z = x := by
    change e.tol9 _ = x
    rw [P.product.bIM]
    apply Prod.ext
    · apply Subtype.ext
      change T - 0 = x.1.val
      change x.1.val = T at hbase
      simpa only [sub_zero] using hbase.symm
    · exact hq0
  have aeF : ∀ (z' : G.Point) (_hz : z' = x)
      (p' : zH G T 0 tau z' y), ajV p' →
      Nonempty (alT G T tau x E) := by
    intro z' hz' p' hp'
    subst z'
    exact idk H E p' hp'
  exact aeF z hz p hpmin
end PoincareMT.Generalized.asS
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
theorem oN9 (S : esO G)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : Qn W) (hWH : W ⊆ H.carrier) :
    Qn (H.ahe '' W) :=
  ((S.jAJ T τ x E H A).2 W ∅ hWH
    (Set.empty_subset _) hW MeasurableSet.empty (by simp)).1
theorem u5f
    (S : esO G)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : Qn W) (hWH : W ⊆ H.carrier) :
    bvK A W =
      ∫ Z in W, A.density (H.ahe Z) * A.bvL.jacobian Z
        ∂A.bvL.btp := by
  classical
  have himage := oN9 S A hW hWH
  have hinj := (S.jAJ T τ x E H A).1
  have hemb := MeasurableEmbedding.subtype_coe A.bvL.idd
  obtain ⟨ρ, hρ, ide⟩ :=
    hemb.exists_measurable_extend A.oOa (fun _ => inferInstance)
  have oOb (q : (G.slices (T - τ)).Point)
      (hq : q ∈ H.ahe '' H.carrier) : ρ q = A.density q :=
    congrFun ide ⟨q, hq⟩
  have hmem (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) :
      H.ahe Z ∈ H.ahe '' W ↔ Z ∈ W := by
    constructor
    · rintro ⟨Y, hY, hYZ⟩
      exact (hinj (hWH hY) hZ hYZ) ▸ hY
    · intro hZ'
      exact ⟨Z, hZ', rfl⟩
  have hcv := (A.bvL.idf
    ((H.ahe '' W).indicator ρ) (hρ.indicator himage)).2
  calc
    bvK A W =
        ∫ q in H.ahe '' W, ρ q
          ∂m7 (G.slices (T - τ)).abN := by
      apply setIntegral_congr_fun himage
      intro q hq
      exact (oOb q (Set.image_mono hWH hq)).symm
    _ = ∫ q in H.ahe '' H.carrier,
        (H.ahe '' W).indicator ρ q
          ∂m7 (G.slices (T - τ)).abN := by
      rw [setIntegral_indicator himage,
        Set.inter_eq_right.mpr (Set.image_mono hWH)]
    _ = ∫ Z in H.carrier,
        (H.ahe '' W).indicator ρ (H.ahe Z) *
          A.bvL.jacobian Z ∂A.bvL.btp := hcv.symm
    _ = ∫ Z in H.carrier,
        W.indicator (fun Z => A.density (H.ahe Z) *
          A.bvL.jacobian Z) Z ∂A.bvL.btp := by
      apply setIntegral_congr_fun A.bvL.fNy
      intro Z hZ
      dsimp only
      by_cases hZW : Z ∈ W
      · rw [Set.indicator_of_mem ((hmem Z hZ).2 hZW), Set.indicator_of_mem hZW,
          oOb _ ⟨Z, hZ, rfl⟩]
      · rw [Set.indicator_of_notMem (mt (hmem Z hZ).1 hZW),
          Set.indicator_of_notMem hZW, zero_mul]
    _ = ∫ Z in W,
        A.density (H.ahe Z) * A.bvL.jacobian Z
          ∂A.bvL.btp := by
      rw [setIntegral_indicator hW, Set.inter_eq_right.mpr hWH]
theorem u5g
    (S : esO G)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : Qn W) (hWH : W ⊆ H.carrier)
    (z5 : IntegrableOn A.fgm W A.bvL.btp) :
    bvK A W ≤
      ∫ Z in W, A.fgm Z ∂A.bvL.btp := by
  rw [u5f S A hW hWH]
  exact setIntegral_mono_on (A.oOc.mono_set hWH)
    z5 hW (fun Z hZ => A.oOd Z (hWH hZ))
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.Generalized.asS
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 0)) M] [Qg (𝓡 0) ∞ M]
  [Qk M] [Qo M] [T3Space M]
theorem u6Y (g : RiemannianMetric 0 M)
    {A : Set M} (hA : A.Nonempty) : 1 ≤ m7 g A := by
  let : Bundle.RiemannianBundle (Qc (𝓡 0) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 0))
      (Qc (𝓡 0) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 0) M
  rw [gxw,
    Measure.euclideanHausdorffMeasure_zero]
  exact Measure.one_le_hausdorffMeasure_zero_of_nonempty hA
theorem u6Z (g : RiemannianMetric 0 M)
    (x : M) {r : ℝ} (hr : 0 < r) : 1 ≤ m7 g (g.ball x r) := by
  apply u6Y g
  refine ⟨x, ?_⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 0) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 0))
      (Qc (𝓡 0) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 0) M
  change edist x x < ENNReal.ofReal r
  rw [edist_self]
  exact ENNReal.ofReal_pos.mpr hr
theorem u60 : fNu.{u} 0 := by
  intro auO l₀ V gxx hl₀ hV
  refine ⟨{
    jAG := gxx
    jAH := hl₀
    jAI := hV
    kappa := 1
    aqS := zero_lt_one
    estimate := ?_
  }⟩
  intro X instX time I G T x E r K C instC ae15 ae16 idz ae17 B D
  simpa only [oN5, pow_zero, mul_one, ENNReal.ofReal_one] using
    u6Z (G.slices T).abN x B.radius_pos
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
noncomputable def fNL (n : ℕ) (auO l₀ V : ℝ) : ℝ :=
  Real.rpow auO (-(n : ℝ) / 2) * Real.exp (-l₀) * V
theorem u61 {auO l₀ V : ℝ}
    (gxx : 0 < auO) (hV : 0 < V) :
    0 < fNL n auO l₀ V := by
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos gxx _) (Real.exp_pos _)) hV
theorem u63 {T τ : ℝ} {x : G.Point}
    {E : acB G T x} (H : alT G T τ x E)
    {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    aQx G T 0 τ x (H.av4 Z) ≤
      E.bmG Z (Real.sqrt τ) := by
  obtain ⟨p, _, hp, _⟩ := H.c0L Z hZ
  have hbdd : BddBelow (c0P G T 0 τ x (H.av4 Z)) := by
    refine ⟨ag5 G p, ?_⟩
    rintro a ⟨q, rfl⟩
    exact hp q
  have hroot : 0 < Real.sqrt τ := Real.sqrt_pos.2 H.ai5
  have abf : E.action Z (Real.sqrt τ) ∈
      c0P G T 0 (Real.sqrt τ ^ 2) x (E.gamma Z (Real.sqrt τ)) :=
    ⟨E.path Z (Real.sqrt τ) (H.awG Z hZ) hroot,
      (E.bPp Z (Real.sqrt τ) (H.awG Z hZ) hroot).symm⟩
  rw [Real.sq_sqrt H.ai5.le, ← H.cgc Z hZ] at abf
  have hinf := csInf_le hbdd abf
  rw [E.c0M Z (Real.sqrt τ) (H.awG Z hZ) hroot]
  exact div_le_div_of_nonneg_right hinf (by positivity)
variable {T : ℝ} {x : (G.slices T).Point}
  {E : acB G T x.val} {auO l₀ V r : ℝ}
  {K : mO} {C : Type u} [Qb C]
  [Qd (Qa ℝ (Fin n)) C]
  [Qg (𝓡 n) ∞ C] [T2Space C] [SecondCountableTopology C]
  {B : byh G T x r K C}
theorem u65
    (D : dBu G T x E auO l₀ V r K C B)
    (hV : 0 < V) : D.W.Nonempty := by
  by_contra hW
  have hempty : D.W = ∅ := Set.not_nonempty_iff_eq_empty.mp hW
  have hzero : ENNReal.ofReal V ≤ 0 := by
    simpa [hempty] using D.fgk
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hV)) hzero
theorem u66
    (D : dBu G T x E auO l₀ V r K C B)
    {Z : G.Horizontal x.val} (hZ : Z ∈ D.W) :
    aQx G T 0 D.caU x.val (D.stable.av4 Z) ≤ l₀ :=
  (u63 D.stable (D.fgj hZ)).trans
    (D.fNw Z hZ)
theorem u62
    (bPo : cAx.{u} n)
    (D : dBu G T x E auO l₀ V r K C B)
    (hl₀ : 0 ≤ l₀) (hV : 0 < V) :
    ∀ τ, 0 < τ → τ ≤ D.caU →
      ∃ Hτ : alT G T τ x.val E,
        D.W ⊆ Hτ.carrier ∧
        ∃ Aτ : bFL G T τ x.val E Hτ,
          fNL n auO l₀ V ≤
            bvK Aτ D.W := by
  obtain ⟨L⟩ := bPo.conclusion X time I G
  obtain ⟨S⟩ := L.llh
  obtain ⟨A₀⟩ := L.oOO T D.caU x.val E D.stable
  have jG := S.oOP T auO x.val E D.caU
    D.fgg D.fgi D.stable A₀ D.W D.W_open
    (u65 D hV) D.W_open.measurableSet D.fgj
    l₀ V hl₀ hV (fun Z hZ => u66 D hZ)
    D.fgk
  have aoK : Real.rpow auO (-(n : ℝ) / 2) ≤
      Real.rpow D.caU (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos D.fgg D.fgi
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have huniform : fNL n auO l₀ V ≤
      Real.rpow D.caU (-(n : ℝ) / 2) * Real.exp (-l₀) * V :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right aoK (Real.exp_pos _).le) hV.le
  intro τ hτ hτ₀
  obtain ⟨Hτ, hW, Aτ, hA⟩ := jG.2 τ hτ hτ₀
  exact ⟨Hτ, hW, Aτ, huniform.trans hA⟩
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
theorem vK6 (H : alT G T τ x E)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) (hm : Qn W) :
    0 ≤ bvK A W := by
  apply setIntegral_nonneg (fiJ H hW hm)
  exact fun q hq => A.lxT q (image_mono hW hq)
theorem vK7 (H : alT G T τ x E)
    (A : bFL G T τ x E H)
    {W V : Set (G.Horizontal x)} (hWV : W ⊆ V) (hV : V ⊆ H.carrier)
    (hm : Qn V) :
    bvK A W ≤ bvK A V := by
  apply setIntegral_mono_set (A.fgn.mono_set (image_mono hV))
  · filter_upwards [ae_restrict_mem (fiJ H hV hm)] with q hq
    exact A.lxT q (image_mono hV hq)
  · exact Eventually.of_forall (fun q hq => image_mono hWV hq)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
  {H : alT G T τ x E}
theorem o2A (D : cmE G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) (hm : Qn W)
    (φ : (G.slices (T - τ)).Point → ℝ) (hφ : Measurable φ) :
    (IntegrableOn (fun Z => φ (H.ahe Z) * D.jacobian Z) W D.btp ↔
      IntegrableOn φ (H.ahe '' W)
        (m7 (G.slices (T - τ)).abN)) ∧
    (∫ Z in W, φ (H.ahe Z) * D.jacobian Z ∂D.btp) =
      ∫ q in H.ahe '' W, φ q
        ∂m7 (G.slices (T - τ)).abN := by
  classical
  let V := H.ahe '' W
  have hV : Qn V := fiJ H hW hm
  have asj : V ⊆ H.ahe '' H.carrier := image_mono hW
  let f := fun Z => φ (H.ahe Z) * D.jacobian Z
  have heq : EqOn (fun Z => V.indicator φ (H.ahe Z) * D.jacobian Z)
      (W.indicator f) H.carrier := by
    intro Z hZ
    change V.indicator φ (H.ahe Z) * D.jacobian Z = W.indicator f Z
    by_cases hZW : Z ∈ W
    · rw [indicator_of_mem (show H.ahe Z ∈ V from ⟨Z, hZW, rfl⟩),
        indicator_of_mem hZW]
    · have hZV : H.ahe Z ∉ V := by
        rintro ⟨Y, hYW, hYZ⟩
        exact hZW ((ijr H (hW hYW) hZ hYZ) ▸ hYW)
      rw [indicator_of_notMem hZV, indicator_of_notMem hZW, zero_mul]
  have hsource : IntegrableOn (fun Z => V.indicator φ (H.ahe Z) * D.jacobian Z)
      H.carrier D.btp ↔ IntegrableOn f W D.btp := by
    rw [integrableOn_congr_fun heq D.fNy, integrableOn_indicator_iff hm,
      inter_eq_left.mpr hW]
  have htarget : IntegrableOn (V.indicator φ) (H.ahe '' H.carrier)
      (m7 (G.slices (T - τ)).abN) ↔
      IntegrableOn φ V (m7 (G.slices (T - τ)).abN) := by
    rw [integrableOn_indicator_iff hV, inter_eq_left.mpr asj]
  have fQH :
      (∫ Z in H.carrier, V.indicator φ (H.ahe Z) * D.jacobian Z
        ∂D.btp) = ∫ Z in W, f Z ∂D.btp := by
    rw [setIntegral_congr_fun D.fNy heq, setIntegral_indicator hm,
      inter_eq_right.mpr hW]
  have ijL :
      (∫ q in H.ahe '' H.carrier, V.indicator φ q
        ∂m7 (G.slices (T - τ)).abN) =
      ∫ q in V, φ q ∂m7 (G.slices (T - τ)).abN := by
    rw [setIntegral_indicator hV, inter_eq_right.mpr asj]
  obtain ⟨hint, lx1⟩ := D.idf (V.indicator φ) (hφ.indicator hV)
  exact ⟨hsource.symm.trans (hint.trans htarget),
    fQH.symm.trans (lx1.trans ijL)⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped ENNReal
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
theorem vLh (H : alT G T τ x E)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) {l₀ : ℝ}
    (hl : ∀ Z ∈ W, aQx G T 0 τ x (H.av4 Z) ≤ l₀)
    {q : (G.slices (T - τ)).Point} (hq : q ∈ H.ahe '' W) :
    Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-l₀) ≤ A.density q := by
  obtain ⟨Z, hZ, rfl⟩ := hq
  rw [A.gxo _ ⟨Z, hW hZ, rfl⟩]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg H.ai5.le _)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [H.bPn Z (hW hZ)]
  exact hl Z hZ
theorem vLi (H : alT G T τ x E)
    (A : bFL G T τ x E H)
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) (hm : Qn W)
    {l₀ V : ℝ}
    (hl : ∀ Z ∈ W, aQx G T 0 τ x (H.av4 Z) ≤ l₀)
    (hV : ENNReal.ofReal V ≤
      m7 (G.slices (T - τ)).abN
        (H.ahe '' W)) :
    Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-l₀) * V ≤
      bvK A W := by
  apply MeasureTheory.vEh
    (mul_nonneg (Real.rpow_nonneg H.ai5.le _) (Real.exp_pos _).le)
    (A.fgn.mono_set (Set.image_mono hW)) hV
  apply (MeasureTheory.ae_restrict_iff' (fiJ H hW hm)).mpr
  exact Filter.Eventually.of_forall (fun _ hq => vLh H A hW hl hq)
theorem vLg (H : alT G T τ x E)
    (A : bFL G T τ x E H)
    (aVy : ∀ (σ : ℝ) (Hσ : alT G T σ x E),
      Nonempty (bFL G T σ x E Hσ))
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) (hne : W.Nonempty)
    (hopen : IsOpen W) (hm : Qn W) {l₀ V : ℝ}
    (hl : ∀ Z ∈ W, aQx G T 0 τ x (H.av4 Z) ≤ l₀)
    (hV : ENNReal.ofReal V ≤
      m7 (G.slices (T - τ)).abN
        (H.ahe '' W)) :
    Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-l₀) * V ≤
        bvK A W ∧
      ∀ σ, 0 < σ → σ ≤ τ →
        ∃ Hσ : alT G T σ x E,
          W ⊆ Hσ.carrier ∧
          ∃ Aσ : bFL G T σ x E Hσ,
            Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-l₀) * V ≤
              bvK Aσ W := by
  have jG := vLi H A hW hm hl hV
  refine ⟨jG, ?_⟩
  intro σ hσ hστ
  have hmin : ∀ Z ∈ W,
      ∃ p : zH G T 0 τ x (H.av4 Z), ajV p := by
    intro Z hZ
    obtain ⟨p, _, hp, _⟩ := H.c0L Z (hW hZ)
    exact ⟨p, hp⟩
  obtain ⟨Hσ, hWσ, hmono⟩ := A.lxU W hW hne hopen hm hmin σ hσ hστ
  obtain ⟨Aσ⟩ := aVy σ Hσ
  refine ⟨Hσ, hWσ, Aσ, ?_⟩
  rw [lx3 Hσ Aσ hWσ hm]
  exact jG.trans hmono
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
  [T3Space C] [Qt C] [SecondCountableTopology C]
  [Qk C] [Qo C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {T iE : ℝ}
  (D : ctB G C K e g F T iE)
def o2g : aX3 e.toaFv where
  metric := F.metric
  smooth := F.smooth
  abS := g.abS
  abS_eq := g.abS_eq
  ahN := by
    intro t c v w
    rw [D.ahN t.property]
    exact g.ahN t c v w
theorem fQN
    (v8 : aR5.{u, u} G.wC G.oZ) :
    c0J G.wC (o2g D) F.connection :=
  v8.fge C K e.toaFv
    (o2g D) F.connection
omit [T3Space C] [Qt C] [SecondCountableTopology C]
  [Qk C] [Qo C] in
theorem lxS
    (θ : ℝ → (G.oZ.interval K).Point) (q : ℝ → C) {s : ℝ}
    (hθ : Qi (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ s)
    (hq : Qi (𝓘(ℝ, ℝ)) (𝓡 n) q s) :
    aEb G (fun r => e.tol9 (θ r, q r)) s =
      g.abS (θ s) (q s) (jV q s) := by
  let J := G.oZ.interval K
  let vt := mfderiv (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ s (1 : ℝ)
  have ht : vt = J.aWs (θ s) vt • J.apD (θ s) := by
    apply (J.aWs (θ s)).injective
    simp only [map_smul, ayA.apD,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have he := e.smooth.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    (x := (θ s, q s))
  have hd := mfderiv_comp_apply s he (hθ.prodMk hq) (1 : ℝ)
  rw [mfderiv_prodMk hθ hq] at hd
  change mfderiv (𝓘(ℝ, ℝ)) (gI n)
      (fun r => e.tol9 (θ r, q r)) s (1 : ℝ) =
    mfderiv (gI n) (gI n) e.tol9 (θ s, q s)
      (vt, jV q s) at hd
  rw [mfderiv_prod_eq_add_apply he, ht, map_smul, e.bqJ,
    ← g.abS_eq] at hd
  have hzero : G.e9.aou (e.tol9 (θ s, q s))
      (G.e9.ajt (e.tol9 (θ s, q s))) = 0 := by
    apply Subtype.ext
    simp only [G.e9.cRj, G.e9.ajt_normalized,
      one_smul, sub_self, ZeroMemClass.coe_zero]
  unfold aEb
  rw [hd, map_add, map_smul, hzero,
    smul_zero, zero_add, G.e9.bIL]
include D in
theorem vKs
    (v8 : aR5.{u, u} G.wC G.oZ)
    (θ : ℝ → (G.oZ.interval K).Point) (q : ℝ → C) {s : ℝ}
    (hθ : Qi (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ s)
    (hq : Qi (𝓘(ℝ, ℝ)) (𝓡 n) q s) :
    aD5 G (fun r => e.tol9 (θ r, q r))
        (aEb G (fun r => e.tol9 (θ r, q r))) s =
      Real.sqrt s * ((F.connection (θ s).val).aF (q s) +
        (F.metric (θ s).val).inner (q s) (jV q s) (jV q s)) := by
  unfold aD5
  rw [lxS θ q hθ hq, ← g.ahN,
    ← D.ahN (θ s).property]
  have hscalar := (fQN D v8).scalar_eq (θ s) (q s)
  change (F.connection (θ s).val).aF (q s) =
    afA G.wC (e.tol9 (θ s, q s)) at hscalar
  rw [← hscalar]
theorem gAG
    (v8 : aR5.{u, u} G.wC G.oZ)
    {τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
    (a1K : ∀ s ∈ Icc τ₁ τ₂, p.curve s ∈ range e.tol9) :
    ag4 F T τ₁ τ₂ (D.bqN τ₁ τ₂ x y p a1K).curve =
      ag5 G p := by
  classical
  let q := D.bqN τ₁ τ₂ x y p a1K
  let θ : ℝ → (G.oZ.interval K).Point := fun s =>
    if hs : s ∈ Icc τ₁ τ₂ then ⟨T - s, q.agF s hs⟩
    else ⟨T - τ₁, q.agF τ₁ ⟨le_rfl, q.ordered.le⟩⟩
  have ijT (s : ℝ) (hs : s ∈ Icc τ₁ τ₂) : (θ s).val = T - s := by
    simp only [θ, dif_pos hs]
  have djv : Qe (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ θ (Ioo τ₁ τ₂) := by
    apply eQR
    exact (contMDiff_const.sub contMDiff_id).contMDiffOn.congr
      (fun s hs => ijT s (Ioo_subset_Icc_self hs))
  apply intervalIntegral.integral_congr_Ioo_of_le p.ad4.le
  intro s hs
  have hθ := ((djv s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
    (by simp)
  have hq := ((q.regular s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
    (by simp)
  have iJ : p.curve =ᶠ[𝓝 s] (fun r => e.tol9 (θ r, q.curve r)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    have hr' := Ioo_subset_Icc_self hr
    simpa only [θ, dif_pos hr'] using
      (D.gxr τ₁ τ₂ x y p a1K r hr').symm
  have z8 : a0I G p s =
      aD5 G p.curve (aEb G p.curve) s := by
    unfold a0I aD5
    rw [eQK p hs]
  rw [z8, d86 iJ,
    vKs D v8 θ q.curve hθ hq,
    ijT s (Ioo_subset_Icc_self hs)]
  rfl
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
  (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
noncomputable def dCD (V : as6 S) :
    as6 (M13.aLp S Q hQ a) :=
  fun p => M13.aB1 S Q hQ a p (V p)
theorem lxg (V : as6 S) (U : Set S.Point)
    (hV : aBV S V U) :
    aBV (M13.aLp S Q hQ a)
      (dCD S Q hQ a V) U :=
  (M13.jGi S Q hQ a).comp_contMDiffOn hV
theorem lxe (V : as6 S) (p : S.Point) :
    bqL (M13.aLp S Q hQ a)
      (dCD S Q hQ a V) p =
        (1 / Q : ℝ) • M13.aB1 S Q hQ a p
          (bqL S V p) := by
  let : Qd (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n)))
      S.Point := S.chartedSpace
  let : Qg (gI n) ∞ S.Point := S.isManifold
  change (M13.aLp S Q hQ a).aou p
    (VectorField.mlieBracket (gI n)
      ((1 / Q : ℝ) • S.ajt) (a84 S V) p) = _
  rw [VectorField.mlieBracket_const_smul_left
    (S.b1a.mdifferentiable (by simp) p), map_smul,
    M13.fQD]
  rfl
private theorem vH4
    (V W : as6 S) (U : Set S.Point) (hU : IsOpen U)
    (hV : aBV S V U)
    (hW : aBV S W U) (p : S.Point) (hp : p ∈ U) :
    Qi (gI n) 𝓘(ℝ)
      (fun q => S.q8.inner q (V q) (W q)) p := by
  have ht : Qi (gI n) ((gI n).prod 𝓘(ℝ))
      (fun q : S.Point => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial S.Point ℝ) q
        (S.q8.inner q (V q) (W q))) p := by
    apply MDifferentiableAt.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    · exact S.q8.contMDiff.mdifferentiableAt (by simp)
    · exact (hV.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    · exact (hW.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  simp only [mdifferentiableAt_totalSpace] at ht
  exact ht.2
theorem vH5 (U : Set S.Point) (hU : IsOpen U)
    (V W : as6 S) (hV : aBV S V U)
    (hW : aBV S W U) (p : S.Point) (hp : p ∈ U) :
    b6g (M13.aLp S Q hQ a)
      (dCD S Q hQ a V)
      (dCD S Q hQ a W) p =
        b6g S V W p := by
  let : Qd (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n)))
      S.Point := S.chartedSpace
  let : Qg (gI n) ∞ S.Point := S.isManifold
  have hpair := vH4 S V W U hU hV hW p hp
  have hg : (fun q : S.Point => (M13.aLp S Q hQ a).q8.inner q
      (dCD S Q hQ a V q)
      (dCD S Q hQ a W q)) =
      (fun q => Q * S.q8.inner q (V q) (W q)) := by
    funext q
    exact M13.dCC S Q hQ a q (V q) (W q)
  unfold b6g
  rw [hg, lxe, lxe]
  change mvfderiv (gI n)
      (fun q : S.Point => Q * S.q8.inner q (V q) (W q)) p
      ((1 / Q : ℝ) • S.ajt p) -
    (M13.aLp S Q hQ a).q8.inner p
      ((1 / Q : ℝ) • M13.aB1 S Q hQ a p
        (bqL S V p))
      (M13.aB1 S Q hQ a p (W p)) -
    (M13.aLp S Q hQ a).q8.inner p
      (M13.aB1 S Q hQ a p (V p))
      ((1 / Q : ℝ) • M13.aB1 S Q hQ a p
        (bqL S W p)) = _
  rw [mvfderiv_fun_mul mdifferentiableAt_const hpair]
  simp only [mvfderiv_const, smul_zero, add_zero, map_smul, smul_apply, smul_eq_mul,
    M13.dCC]
  field_simp [hQ.ne']
theorem vH6
    (D : ∀ t, aFQ S t)
    (L : arj S D)
    (L' : arj (M13.aLp S Q hQ a)
      (M13.bMf S D Q hQ a))
    (hL : dnn L) (hL' : dnn L')
    (p : S.Point) (v w : S.Horizontal p) :
    byf (M13.aLp S Q hQ a) p
      (M13.aB1 S Q hQ a p v)
      (M13.aB1 S Q hQ a p w) =
        byf S p v w := by
  let V : as6 S := FiberBundle.extend (Qa ℝ (Fin n)) v
  let W : as6 S := FiberBundle.extend (Qa ℝ (Fin n)) w
  obtain ⟨U, hUp, hV⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞)
    (gI n) (Qa ℝ (Fin n)) v
  obtain ⟨U', lxj, hW⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞)
    (gI n) (Qa ℝ (Fin n)) w
  obtain ⟨O, hOU, hO, hp⟩ := mem_nhds_iff.mp (Filter.inter_mem hUp lxj)
  have hVO : aBV S V O := hV.mono (fun _ hx => (hOU hx).1)
  have hWO : aBV S W O := hW.mono (fun _ hx => (hOU hx).2)
  calc
    _ = byf (M13.aLp S Q hQ a) p
        (M13.aB1 S Q hQ a p (V p))
        (M13.aB1 S Q hQ a p (W p)) := by
      simp only [V, W, FiberBundle.extend_apply_self]
    _ = b6g (M13.aLp S Q hQ a)
        (dCD S Q hQ a V)
        (dCD S Q hQ a W) p :=
      hL'.ijI O hO _ _
        (lxg S Q hQ a V O hVO)
        (lxg S Q hQ a W O hWO) p hp
    _ = b6g S V W p :=
      vH5 S Q hQ a O hO V W hVO hWO p hp
    _ = byf S p (V p) (W p) :=
      (hL.ijI O hO V W hVO hWO p hp).symm
    _ = _ := by simp only [V, W, FiberBundle.extend_apply_self]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
noncomputable def gAC (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) : cmE G T τ x E H := by
  classical
  let : T2Space (G.Horizontal x) :=
    FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
  let c (Z : G.Horizontal x) (_hZ : Z ∈ H.carrier) :=
    Classical.choose (ijJ
      (G.slices (T - τ)).abN (H.ahe Z))
  have hc (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) (i j : Fin n) :
      (G.slices (T - τ)).abN.inner (H.ahe Z)
        (c Z hZ i) (c Z hZ j) = if i = j then 1 else 0 :=
    Classical.choose_spec (ijJ
      (G.slices (T - τ)).abN (H.ahe Z)) i j
  let C := b.bTr
  let e := dSi H b
  let ρ := M10.asc (G.slices (T - τ)).abN e
  let J : G.Horizontal x → ℝ := fun Z => ρ (C.symm Z)
  have hJ (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) :
      J Z = eQ3 G b c Z hZ := by
    have hpre : b.bTr (C.symm Z) ∈ H.carrier := by
      simpa only [C, ContinuousLinearEquiv.apply_symm_apply] using hZ
    have h := lxr H b c (C.symm Z) hpre
    simpa only [J, ρ, C, e, ContinuousLinearEquiv.apply_symm_apply] using h
  have he : Qe (𝓡 n) (𝓡 n) 1 e e.source :=
    (lxs H b).of_le (by simp)
  have hei : Qe (𝓡 n) (𝓡 n) 1 e.symm e.target :=
    (o1t H b).of_le (by simp)
  have hρ : Qr ρ e.source := by
    intro z hz
    exact (M10.dbU (G.slices (T - τ)).abN
      (he.contMDiffAt (e.open_source.mem_nhds hz))).continuousWithinAt
  refine {
    btp := eum G b
    bcm := b
    c1w := c
    fNA := hb
    o1u := hc
    idh := rfl
    fNy := H.rO.measurableSet
    o1v := H.dQ8.domRestrict.measurable
    idd := e.open_target.measurableSet
    jacobian := J
    gAB := hJ
    o1w := fun Z hZ => (hJ Z hZ).trans
      (o1x b c hc Z hZ)
    lxt := fun Z => M10.d9h _ _ _
    idf := ?_ }
  intro φ hφ
  let f : G.Horizontal x → ℝ := fun Z => φ (H.ahe Z) * J Z
  have hfcomp : f ∘ C = fun z => ρ z * φ (e z) := by
    funext z
    change φ (H.ahe (C z)) * ρ (C.symm (C z)) =
      ρ z * φ (H.ahe (C z))
    rw [ContinuousLinearEquiv.symm_apply_apply, mul_comm]
  have hsource := b.lxu f H.carrier
  have fQH := b.lxv f H.carrier
  rw [hfcomp] at hsource fQH
  have ijK : MeasureTheory.AEStronglyMeasurable φ
      ((m7 (G.slices (T - τ)).abN).restrict e.target) :=
    hφ.aestronglyMeasurable
  have htarget := M10.jGf
    (G.slices (T - τ)).abN e he hei hρ ijK
  have ijL := M10.jGg
    (G.slices (T - τ)).abN e he hei hρ ijK
  exact ⟨hsource.trans htarget.symm, fQH.trans ijL.symm⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT
section Array
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma wyH (C : I → I → ℝ)
    (hC : ∀ a b, C a b = C b a) (a b c d : I) :
    (∑ e, (C a e * aNX e b c d + C b e * aNX a e c d +
      C c e * aNX a b e d + C d e * aNX a b c e)) =
    C a c * (if b = d then 1 else 0) + C b d * (if a = c then 1 else 0) -
      C a d * (if b = c then 1 else 0) - C b c * (if a = d then 1 else 0) := by
  simp only [aNX, sub_div, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ite_and, ite_div, zero_div, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero]
  rw [hC c a, hC d b, hC d a, hC c b]
  split_ifs <;> ring
omit [Fintype I] in
private lemma wyI (a b c d : I) :
    (((if a = c then 1 else 0 : ℝ) * (if b = d then 1 else 0) -
      (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 2) =
      aNX a b c d := by
  unfold aNX
  split_ifs <;> simp_all
end Array
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma wyJ
    {g : RiemannianMetric n M} (D : aO g) (hD : D.adt)
    (x : M) (a c : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
    D.aWq (fun y z => g.inner y (z 0) (z 1)) x
      ![g.orthonormalBasis x a, g.orthonormalBasis x c] =
        2 * D.e4 x (g.orthonormalBasis x a) (g.orthonormalBasis x c) := by
  rw [D.jyR]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eS7,
    mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [(hD.2.2.2.1 x (g.orthonormalBasis x c) (g.orthonormalBasis x a)
    (g.orthonormalBasis x c) (g.orthonormalBasis x a)).2.2.2]
  ring
lemma wyK
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (a b c d : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) :
    let E := (F.metric t).orthonormalBasis x
    HasDerivAt (fun s => bq7 (F.metric s) x ![E a, E b, E c, E d])
      (-(F.connection t).aWq (bq7 (F.metric t)) x
        ![E a, E b, E c, E d]) t := by
  let E := (F.metric t).orthonormalBasis x
  let D := F.connection t
  have hg (i j) := (F.equation t (interior_subset ht) x (E i) (E j)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have h := (((hg a c).mul (hg b d)).sub ((hg a d).mul (hg b c))).div_const 2
  have hD := hC.acO n M (F.metric t) D
  have hs (i j) : D.e4 x (E i) (E j) = D.e4 x (E j) (E i) :=
    (hD.2.2.2.1 x (E i) (E j) (E i) (E j)).2.2.2
  have ha := wyH (fun i j => D.e4 x (E i) (E j)) hs a b c d
  convert h using 1 <;> try rfl
  dsimp only [E]
  simp only [aO.aWq, Fin.sum_univ_four, bq7,
    Function.update_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    ← Finset.sum_add_distrib]
  simp only [eS7, wyI]
  dsimp only [D, E] at ha
  rw [ha]
  ring
noncomputable def cSJ
    (F : bY n M J) (T₀ t : ℝ) (x : M) (α : ℝ → M → ℝ) (ψ : ℝ → ℝ)
    (U : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ) (s : ℝ) : ℝ :=
  let b := (F.metric t).orthonormalBasis x
  (∑ a, ∑ c, (aLs (F.connection s) (s - T₀) x (b a) (b c) +
      α s x * (F.metric s).inner x (b a) (b c)) * W a * W c) +
    2 * (∑ a, ∑ c, ∑ d, akR (F.connection s) x (b a) (b c) (b d) * U a c * W d) +
    (∑ a, ∑ c, ∑ d, ∑ e,
      ((F.connection s).jW x (b a) (b c) (b d) (b e) +
        ψ s * bq7 (F.metric s) x ![b a, b c, b d, b e]) * U a c * U d e)
lemma plY
    (F : bY n M J) (T₀ t : ℝ) (x : M) (α : ℝ → M → ℝ) (ψ : ℝ → ℝ)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hU : ∀ a c, U a c = -U c a) :
    let b := (F.metric t).orthonormalBasis x
    cSJ F T₀ t x α ψ U W t =
      (∑ a, ∑ c, aLs (F.connection t) (t - T₀) x (b a) (b c) * W a * W c) +
      2 * (∑ a, ∑ c, ∑ d, akR (F.connection t) x (b a) (b c) (b d) * U a c * W d) +
      (∑ a, ∑ c, ∑ d, ∑ e,
        (F.connection t).jW x (b a) (b c) (b d) (b e) * U a c * U d e) +
      α t x * (∑ a, W a ^ 2) + ψ t * (∑ a, ∑ c, (U a c) ^ 2) := by
  dsimp only [cSJ]
  have hi := ipw U hU
  simp only [eS7, fTZ,
    add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
  simp only [mul_assoc] at hi
  rw [hi]
  simp only [pow_two]
  ring
private lemma wyL
    (F : bY n M J) (T₀ t : ℝ) (x : M) (α : ℝ → M → ℝ) (ψ : ℝ → ℝ)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hQ : let b := (F.metric t).orthonormalBasis x
      (Matrix.fromBlocks
        (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) =>
          (F.connection t).jW x (b ac.1) (b ac.2) (b de.1) (b de.2) +
            ψ t * aNX ac.1 ac.2 de.1 de.2)
        (fun ac d => akR (F.connection t) x (b ac.1) (b ac.2) (b d))
        (fun c de => akR (F.connection t) x (b de.1) (b de.2) (b c))
        (fun a c => aLs (F.connection t) (t - T₀) x (b a) (b c) +
          α t x * (if a = c then 1 else 0))).PosSemidef)
    (aag : cSJ F T₀ t x α ψ U W t = 0) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    (∑ a, ∑ c, D.aWq (fun y z =>
      aLs D (t - T₀) y (z 0) (z 1) + α t y * (F.metric t).inner y (z 0) (z 1))
        x ![b a, b c] * W a * W c) +
      2 * (∑ a, ∑ c, ∑ d, D.aWq
        (fun y z => akR D y (z 0) (z 1) (z 2)) x ![b a, b c, b d] * U a c * W d) +
      (∑ a, ∑ c, ∑ d, ∑ e, D.aWq
        (fun y z => D.wX y z + ψ t * bq7 (F.metric t) y z)
        x ![b a, b c, b d, b e] * U a c * U d e) = 0 := by
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let R := fun a c d e => D.jW x (b a) (b c) (b d) (b e) +
    ψ t * bq7 (F.metric t) x ![b a, b c, b d, b e]
  let P := fun a c d => akR D x (b a) (b c) (b d)
  let Q := fun a c => aLs D (t - T₀) x (b a) (b c) +
    α t x * (F.metric t).inner x (b a) (b c)
  have hQ' : (Matrix.fromBlocks
      (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) => R ac.1 ac.2 de.1 de.2)
      (fun ac d => P ac.1 ac.2 d) (fun c de => P de.1 de.2 c) Q).PosSemidef := by
    simpa only [R, P, Q, b, D, fTZ,
      eS7] using hQ
  have h := wyM R P Q U
    (fun a c => D.e4 x (b a) (b c)) W hQ' aag
  dsimp only [R, P, Q, D, b] at h
  dsimp only
  simp only [aO.aWq, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_four, Function.update_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    aO.wX, bq7, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, Finset.sum_add_distrib] at h ⊢
  exact h
private lemma wyN
    {g : RiemannianMetric n M} (D : aO g) {r : ℕ}
    (A B : r6 n M r) (f : M → ℝ) (x : M)
    (v : Fin r → Qc (𝓡 n) x) :
    D.aWq (fun y z => A y z + f y * B y z) x v =
      D.aWq A x v + f x * D.aWq B x v := by
  simp only [aO.aWq, mul_add, Finset.sum_add_distrib]
  simp only [mul_left_comm, ← Finset.mul_sum]
private lemma wyO
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0) (x : M)
    (α : ℝ → M → ℝ) (ψ : ℝ → ℝ)
    (hα : DifferentiableAt ℝ (fun s => α s x) t) (hψ : DifferentiableAt ℝ ψ t)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hU : ∀ a c, U a c = -U c a) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    deriv (cSJ F T₀ t x α ψ U W) t =
      (∑ a, ∑ c,
        (deriv (fun s => aLs (F.connection s) (s - T₀) x (b a) (b c)) t -
          α t x * D.aWq (fun y z => (F.metric t).inner y (z 0) (z 1))
            x ![b a, b c]) * W a * W c) +
      2 * (∑ a, ∑ c, ∑ d,
        deriv (fun s => akR (F.connection s) x (b a) (b c) (b d)) t * U a c * W d) +
      (∑ a, ∑ c, ∑ d, ∑ e,
        (deriv (fun s => (F.connection s).jW x (b a) (b c) (b d) (b e)) t -
          ψ t * D.aWq (bq7 (F.metric t))
            x ![b a, b c, b d, b e]) * U a c * U d e) +
      deriv (fun s => α s x) t * (∑ a, W a ^ 2) +
      deriv ψ t * (∑ a, ∑ c, (U a c) ^ 2) := by
  let b := (F.metric t).orthonormalBasis x
  have hg (a c) : HasDerivAt (fun s => (F.metric s).inner x (b a) (b c))
      (-(F.connection t).aWq
        (fun y z => (F.metric t).inner y (z 0) (z 1)) x ![b a, b c]) t := by
    rw [wyJ _ (hC.acO n M _ _) x a c]
    convert (F.equation t (interior_subset ht) x (b a) (b c)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht) using 1 <;> try rfl
    ring
  have hM := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      (((plZ hC F T₀ ht hτ x (b a) (b c)).hasDerivAt.add
        (hα.hasDerivAt.mul (hg a c))).mul_const (W a)).mul_const (W c)
  have hP := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun d _ => by
        have hp := (gD6 hC F ht x (b a) (b c) (b d)).differentiableAt.hasDerivAt
        exact (hp.mul_const (U a c)).mul_const (W d)
  have hR := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun d _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun e _ => by
          have hr := ((hC.bSP n M J F t (interior_subset ht) x
            (b a) (b c) (b d) (b e)).hasDerivAt
              (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.hasDerivAt
          exact ((hr.add (hψ.hasDerivAt.mul
            (wyK hC F ht x a c d e))).mul_const (U a c)).mul_const (U d e)
  have hd := ((hM.add (hP.const_mul 2)).add hR).deriv
  change deriv (cSJ F T₀ t x α ψ U W) t = _ at hd
  rw [hd]
  dsimp only
  have hi := ipw U hU
  simp only [b, eS7, fTZ,
    add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_neg, neg_mul, Finset.sum_neg_distrib, mul_assoc,
    ← Finset.mul_sum] at hi ⊢
  rw [hi]
  simp only [pow_two]
  ring
lemma wyP
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0) (x : M)
    (α : ℝ → M → ℝ) (ψ : ℝ → ℝ)
    (hα : DifferentiableAt ℝ (fun s => α s x) t) (hψ : DifferentiableAt ℝ ψ t)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hU : ∀ a c, U a c = -U c a)
    (hQ : let b := (F.metric t).orthonormalBasis x
      (Matrix.fromBlocks
        (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) =>
          (F.connection t).jW x (b ac.1) (b ac.2) (b de.1) (b de.2) +
            ψ t * aNX ac.1 ac.2 de.1 de.2)
        (fun ac d => akR (F.connection t) x (b ac.1) (b ac.2) (b d))
        (fun c de => akR (F.connection t) x (b de.1) (b de.2) (b c))
        (fun a c => aLs (F.connection t) (t - T₀) x (b a) (b c) +
          α t x * (if a = c then 1 else 0))).PosSemidef)
    (aag : cSJ F T₀ t x α ψ U W t = 0) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let Ric := fun a c => D.e4 x (b a) (b c)
    let k := (2 * (t - T₀))⁻¹
    let V := fun e a c =>
      ((Ric e a + k * (if e = a then 1 else 0)) * W c -
        W a * (Ric e c + k * (if e = c then 1 else 0))) / 2
    deriv (cSJ F T₀ t x α ψ U W) t =
      fT0 F T₀ t x U W +
        ipx D (t - T₀) x U W V +
        deriv (fun s => α s x) t * (∑ a, W a ^ 2) +
        deriv ψ t * (∑ a, ∑ c, (U a c) ^ 2) := by
  have hd := wyO hC F T₀ ht hτ x α ψ hα hψ U W hU
  have ha := wyL F T₀ t x α ψ U W hQ aag
  dsimp only at hd ha ⊢
  simp only [wyN] at ha
  dsimp only [fT0, ipx]
  simp only [bY.aIL, aO.wX,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc] at hd ha ⊢
  linarith only [hd, ha]
theorem wyQ [T2Space M]
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : 0 < t - T₀) (x : M)
    (α : ℝ → M → ℝ) (ψ : ℝ → ℝ)
    (ipy : DifferentiableAt ℝ (fun s => α s x) t)
    (eaN : DifferentiableAt ℝ ψ t)
    (ipz : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (α t))
    (hα : 0 ≤ α t x) (hψ : 0 ≤ ψ t) (bbH : ψ t ≤ 1)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hU : ∀ a c, U a c = -U c a)
    (hQ : ∀ᶠ y in 𝓝 x, let b := (F.metric t).orthonormalBasis y
      (Matrix.fromBlocks
        (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) =>
          (F.connection t).jW y (b ac.1) (b ac.2) (b de.1) (b de.2) +
            ψ t * aNX ac.1 ac.2 de.1 de.2)
        (fun ac d => akR (F.connection t) y (b ac.1) (b ac.2) (b d))
        (fun c de => akR (F.connection t) y (b de.1) (b de.2) (b c))
        (fun a c => aLs (F.connection t) (t - T₀) y (b a) (b c) +
          α t y * (if a = c then 1 else 0))).PosSemidef)
    (aag : cSJ F T₀ t x α ψ U W t = 0) :
    let D := F.connection t
    let k := (2 * (t - T₀))⁻¹
    let KR := D.aah 0 x
    let KP := 2 * n * D.aah 1 x
    let KM := 2 * (n : ℝ) ^ 2 * D.aah 2 x +
      3 * (n : ℝ) ^ 3 * KR ^ 2 + n * KR / (2 * (t - T₀))
    (deriv (fun s => α s x) t - D.laplacian (α t) x + 4 * k * α t x -
      2 * (n : ℝ) ^ 3 * (KR + 1) * α t x -
      (2 * (n : ℝ) ^ 3 * KM + 6 * (n : ℝ) ^ 4 * KP ^ 2 +
        4 * (n : ℝ) ^ 4 * KR ^ 2 + 4 * n * k ^ 2) * ψ t) * (∑ a, W a ^ 2) +
      (deriv ψ t - (6 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 4 * (2 * KR + 1)) * ψ t) *
        (∑ a, ∑ c, (U a c) ^ 2) ≤
      deriv (cSJ F T₀ t x α ψ U W) t := by
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let Ric := fun a c => D.e4 x (b a) (b c)
  let k := (2 * (t - T₀))⁻¹
  let V := fun e a c =>
    ((Ric e a + k * (if e = a then 1 else 0)) * W c -
      W a * (Ric e c + k * (if e = c then 1 else 0))) / 2
  have hV (e a c) : V e a c = -V e c a := by dsimp only [V]; ring
  have hD := hC.acO n M (F.metric t) D
  have hn := aag
  rw [plY F T₀ t x α ψ U W hU] at hn
  have hd := wyP
    hC F T₀ ht (ne_of_gt hτ) x α ψ ipy eaN U W hU hQ.self_of_nhds aag
  have hh := wyR
    hC F T₀ ht hτ x U W (α t x) (ψ t) hα hψ bbH hU hQ.self_of_nhds hn
  have hs := wyS
    D hD (t - T₀) ipz (ψ t) x hQ U W hU hn V hV
  have hj := wyT D hD x
    (D.aah 0 x) k (ψ t) (Real.sqrt_nonneg _) le_rfl hψ W
  dsimp only [V, Ric, D, b, k] at hd hh hs hj ⊢
  linarith only [hd, hh, hs, hj]
def dTH (n : ℕ) (K T : ℝ) : ℝ :=
  1 + 2 * (n : ℝ) ^ 3 * (K + 1) +
    (6 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 4 * (2 * K + 1)) +
    (4 * (n : ℝ) ^ 5 * K + 30 * (n : ℝ) ^ 6 * K ^ 2 +
      4 * (n : ℝ) ^ 4 * K ^ 2) * T ^ 2 + (n : ℝ) ^ 4 * K * T + n
lemma pl0 {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) :
    0 < dTH n K T := by
  unfold dTH
  positivity
private lemma wyU
    (K T τ R P Q : ℝ) (hK : 0 ≤ K) (hτ : 0 < τ) (hT : τ ≤ T)
    (hR : 0 ≤ R) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hRK : R ≤ K) (hPK : P ≤ K) (hQK : Q ≤ K) :
    let C := dTH n K T
    2 * (n : ℝ) ^ 3 * (R + 1) ≤ C ∧
    6 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 4 * (2 * R + 1) ≤ C ∧
    2 * (n : ℝ) ^ 3 * (2 * (n : ℝ) ^ 2 * Q + 3 * (n : ℝ) ^ 3 * R ^ 2 +
      n * R / (2 * τ)) + 6 * (n : ℝ) ^ 4 * (2 * n * P) ^ 2 +
      4 * (n : ℝ) ^ 4 * R ^ 2 + 4 * n * ((2 * τ)⁻¹) ^ 2 ≤ C / τ ^ 2 := by
  let A := 2 * (n : ℝ) ^ 3 * (K + 1)
  let B := 6 * (n : ℝ) ^ 3 + 8 * (n : ℝ) ^ 4 * (2 * K + 1)
  let E := (4 * (n : ℝ) ^ 5 * K + 30 * (n : ℝ) ^ 6 * K ^ 2 +
    4 * (n : ℝ) ^ 4 * K ^ 2) * T ^ 2 + (n : ℝ) ^ 4 * K * T + n
  have hT₀ : 0 ≤ T := hτ.le.trans hT
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hCA : A ≤ dTH n K T := by
    change A ≤ 1 + A + B + _ + _ + _
    dsimp only [E] at hE
    linarith only [hB, hE]
  have hCB : B ≤ dTH n K T := by
    change B ≤ 1 + A + B + _ + _ + _
    dsimp only [E] at hE
    linarith only [hA, hE]
  have hCE : E ≤ dTH n K T := by
    change E ≤ 1 + A + B + _ + _ + _
    dsimp only [E]
    linarith only [hA, hB]
  refine ⟨le_trans ?_ hCA, le_trans ?_ hCB, ?_⟩
  · dsimp only [A]
    gcongr
  · dsimp only [B]
    gcongr
  · apply (le_div_iff₀ (sq_pos_of_pos hτ)).2
    calc
      _ = (4 * (n : ℝ) ^ 5 * Q + 6 * (n : ℝ) ^ 6 * R ^ 2 +
          24 * (n : ℝ) ^ 6 * P ^ 2 + 4 * (n : ℝ) ^ 4 * R ^ 2) * τ ^ 2 +
          (n : ℝ) ^ 4 * R * τ + n := by field_simp; ring
      _ ≤ (4 * (n : ℝ) ^ 5 * K + 6 * (n : ℝ) ^ 6 * K ^ 2 +
          24 * (n : ℝ) ^ 6 * K ^ 2 + 4 * (n : ℝ) ^ 4 * K ^ 2) * T ^ 2 +
          (n : ℝ) ^ 4 * K * T + n := by gcongr
      _ = E := by dsimp only [E]; ring
      _ ≤ _ := hCE
theorem wyV [T2Space M]
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t K T : ℝ} (ht : t ∈ interior J) (hτ : 0 < t - T₀)
    (hT : t - T₀ ≤ T) (hK : 0 ≤ K) (x : M)
    (hbound : ∀ j ≤ 2, (F.connection t).aah j x ≤ K)
    (α : ℝ → M → ℝ) (ψ : ℝ → ℝ)
    (ipy : DifferentiableAt ℝ (fun s => α s x) t)
    (eaN : DifferentiableAt ℝ ψ t)
    (ipz : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (α t))
    (hα : 0 ≤ α t x) (hψ : 0 ≤ ψ t) (bbH : ψ t ≤ 1)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hU : ∀ a c, U a c = -U c a)
    (hQ : ∀ᶠ y in 𝓝 x, let b := (F.metric t).orthonormalBasis y
      (Matrix.fromBlocks
        (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) =>
          (F.connection t).jW y (b ac.1) (b ac.2) (b de.1) (b de.2) +
            ψ t * aNX ac.1 ac.2 de.1 de.2)
        (fun ac d => akR (F.connection t) y (b ac.1) (b ac.2) (b d))
        (fun c de => akR (F.connection t) y (b de.1) (b de.2) (b c))
        (fun a c => aLs (F.connection t) (t - T₀) y (b a) (b c) +
          α t y * (if a = c then 1 else 0))).PosSemidef)
    (aag : cSJ F T₀ t x α ψ U W t = 0) :
    let C := dTH n K T
    (deriv (fun s => α s x) t - (F.connection t).laplacian (α t) x +
      2 / (t - T₀) * α t x - C * α t x - C * ψ t / (t - T₀) ^ 2) *
        (∑ a, W a ^ 2) +
      (deriv ψ t - C * ψ t) * (∑ a, ∑ c, (U a c) ^ 2) ≤
      deriv (cSJ F T₀ t x α ψ U W) t := by
  have hc := wyU (n := n) K T (t - T₀)
    ((F.connection t).aah 0 x)
    ((F.connection t).aah 1 x)
    ((F.connection t).aah 2 x) hK hτ hT
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (hbound 0 (by omega)) (hbound 1 (by omega)) (hbound 2 (by omega))
  have hd := wyQ hC F T₀ ht hτ x α ψ
    ipy eaN ipz hα hψ bbH U W hU hQ aag
  dsimp only at hc hd ⊢
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ => sq_nonneg (W a)))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg (U a c)))) hd
  · have ha := mul_le_mul_of_nonneg_right hc.1 hα
    have hp := mul_le_mul_of_nonneg_right hc.2.2 hψ
    have hk : 4 * (2 * (t - T₀))⁻¹ = 2 / (t - T₀) := by
      field_simp
      ring
    rw [hk]
    rw [div_mul_eq_mul_div] at hp
    linarith only [ha, hp]
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right hc.2.1 hψ) _
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set Filter
namespace PoincareMT.bY.Local
theorem vTt
    {n : Nat} (l : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    l = ∑ i : Fin n,
      (l (EuclideanSpace.single i 1)) • EuclideanSpace.proj i := by
  classical
  let b := PiLp.basisFun 2 ℝ (Fin n)
  have hv (v : Qa ℝ (Fin n)) :
      v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
    calc
      v = ∑ i : Fin n, (b.repr v) i • b i := (b.sum_repr v).symm
      _ = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [b, PiLp.basisFun_repr, PiLp.basisFun_apply]
  apply ContinuousLinearMap.ext
  intro v
  calc
    l v = l (∑ i : Fin n, v i • EuclideanSpace.single i 1) :=
      congrArg l (hv v)
    _ = (∑ i : Fin n,
      (l (EuclideanSpace.single i 1)) • EuclideanSpace.proj i) v := by
      simp only [map_sum, map_smul]
      simp [EuclideanSpace.proj, mul_comm]
theorem lzR
    {n : Nat}
    {G : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ}
    (hG : G.IsInvertible) (v : Qa ℝ (Fin n)) :
    G.inverse (∑ i : Fin n,
      (G v (EuclideanSpace.single i 1)) • EuclideanSpace.proj i) = v := by
  have hc := vTt (G v)
  rw [← hc]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun L : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) => L v) hG.inverse_comp_self
theorem o5h
    {n : Nat}
    {G : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ}
    (hG : G.IsInvertible) (dv : Qa ℝ (Fin n))
    (p : Fin n -> ℝ)
    (hp : ∀ i : Fin n,
      G dv (EuclideanSpace.single i 1) = p i) :
    dv = G.inverse (∑ i : Fin n, p i • EuclideanSpace.proj i) := by
  calc
    dv = G.inverse (∑ i : Fin n,
        (G dv (EuclideanSpace.single i 1)) • EuclideanSpace.proj i) :=
      (lzR hG dv).symm
    _ = G.inverse (∑ i : Fin n, p i • EuclideanSpace.proj i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hp i]
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vTu
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) (X : Fin 3 → (y : M) → TangentSpace (𝓡 n) y)
    (hX : ∀ j, ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% (X j))
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x0).baseSet)
    {x : M} (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n)) x0).baseSet) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let D := F.connection t
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x ((F.metric t).inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let R := D.curvature x
    let u := X 0 x
    let v := X 1 x
    let w := X 2 x
    let Z := fun r s : TangentSpace (𝓡 n) x =>
      R (R u v r) s w - (2 : ℝ) • R v r (R s u w) +
        (2 : ℝ) • R r u (R v s w) + R (R u v w) r s -
        R (R u r s) v w - R u (R v r s) w - R u v (R w r s)
    HasDerivAt
      (fun s => arL (F.connection s) 0 X x)
      ((∑ i : Fin n, ∑ j : Fin n, a i j •
        arL D 2
          (Fin.cons (E i) (Fin.cons (E j) X)) x) +
        ∑ i : Fin n, ∑ j : Fin n, a i j • Z (E i x) (E j x)) t := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let D := F.connection t
  let g := F.metric t
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  let u := X 0 x
  let v := X 1 x
  let w := X 2 x
  let b := g.orthonormalBasis x
  let ext := fun z : TangentSpace (𝓡 n) x => FiberBundle.extend V z
  let eb := fun r => ext (b r)
  let ex := trivializationAt V (TangentSpace (𝓡 n)) x
  have hxx : x ∈ ex.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let S := fun (U : Set M) (A : (y : M) → TangentSpace (𝓡 n) y) =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% A) U
  have hE (i : Fin n) : S e.baseSet (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have biN (z : TangentSpace (𝓡 n) x) : S ex.baseSet (ext z) := by
    suffices hh : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞
        (fun y => (ex ⟨y, ext z y⟩).2) ex.baseSet by
      intro y hy
      rw [ex.contMDiffWithinAt_section _ hy]
      exact hh y hy
    apply (contMDiffOn_const (c := (ex ⟨x, z⟩).2)).congr
    intro y hy
    change (ex ⟨y, ex.symm y (ex ⟨x, z⟩).2⟩).2 = (ex ⟨x, z⟩).2
    have hh := congrArg Prod.snd (ex.apply_mk_symm hy (ex ⟨x, z⟩).2)
    exact hh
  have vTv (z : TangentSpace (𝓡 n) x) : ext z x = z :=
    FiberBundle.extend_apply_self _ _
  let N := fun (A B : (y : M) → TangentSpace (𝓡 n) y) y => D.connection B y (A y)
  let Rf := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) y =>
    D.abO A B C y
  let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) y =>
    N P (Rf A B C) y - Rf (N P A) B C y -
      Rf A (N P B) C y - Rf A B (N P C) y
  let H := fun (P Q A B C : (y : M) → TangentSpace (𝓡 n) y) y =>
    N P (K Q A B C) y - K (N P Q) A B C y -
      K Q (N P A) B C y - K Q A (N P B) C y - K Q A B (N P C) y
  have hK (Y : Fin 4 → (y : M) → TangentSpace (𝓡 n) y) :
      arL D 1 Y =
        K (Y 0) (Y 1) (Y 2) (Y 3) := by
    funext y
    simp [arL, Fin.sum_univ_succ,
      Fin.tail, K, N, Rf, sub_add_eq_sub_sub]
  have hH (Y : Fin 5 → (y : M) → TangentSpace (𝓡 n) y) :
      arL D 2 Y =
        H (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) := by
    funext y
    rw [arL]
    simp only [hK]
    simp [Fin.sum_univ_succ, Fin.tail, H, N, sub_add_eq_sub_sub]
  obtain ⟨T, hT⟩ := cR1 D 2 x
  have hleft (r) :
      H (eb r) (eb r) (ext u) (ext v) (ext w) x = T ![b r, b r, u, v, w] := by
    have hh := hT ex.open_baseSet ![eb r, eb r, ext u, ext v, ext w]
      (by intro j; fin_cases j <;> exact biN _) hxx
    rw [hH] at hh
    change T (fun j => ![eb r, eb r, ext u, ext v, ext w] j x) =
      H (eb r) (eb r) (ext u) (ext v) (ext w) x at hh
    rw [← hh]
    congr 1
    funext j
    fin_cases j <;> exact vTv _
  have hright (i j : Fin n) :
      T ![E i x, E j x, u, v, w] =
        arL D 2 (Fin.cons (E i) (Fin.cons (E j) X)) x := by
    have hh := hT e.open_baseSet (Fin.cons (E i) (Fin.cons (E j) X))
      (by intro r; refine Fin.cases (hE i) ?_ r
          intro r; refine Fin.cases (hE j) ?_ r
          exact hX) hx
    convert hh using 1
    congr 1
    ext r
    fin_cases r <;> rfl
  have hframe (z : TangentSpace (𝓡 n) x) :
      z = ∑ i : Fin n, theta i x z • E i x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V z) hx
  have acN (i j : Fin n) :
      a i j = ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  have kJ (p q : TangentSpace (𝓡 n) x) :
      T ![p, q, u, v, w] =
        ∑ j : Fin n, theta j x q • T ![p, E j x, u, v, w] := by
    change (T.curryLeft p).curryLeft q ![u, v, w] = _
    nth_rw 1 [hframe q]
    simp only [map_sum, map_smul, sum_apply, smul_apply, MultilinearMap.curryLeft_apply]
    rfl
  have hexpand (p q : TangentSpace (𝓡 n) x) :
      T ![p, q, u, v, w] =
        ∑ i : Fin n, ∑ j : Fin n,
          (theta i x p * theta j x q) • T ![E i x, E j x, u, v, w] := by
    change T.curryLeft p ![q, u, v, w] = _
    nth_rw 1 [hframe p]
    simp only [map_sum, map_smul, sum_apply, smul_apply, MultilinearMap.curryLeft_apply]
    change (∑ i, theta i x p • T ![E i x, q, u, v, w]) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [kJ]
    simp only [Finset.smul_sum, smul_smul]
  have htrace :
      (∑ r, H (eb r) (eb r) (ext u) (ext v) (ext w) x) =
        ∑ i : Fin n, ∑ j : Fin n, a i j •
          arL D 2
            (Fin.cons (E i) (Fin.cons (E j) X)) x := by
    have hs : (∑ r, H (eb r) (eb r) (ext u) (ext v) (ext w) x) =
        ∑ r, ∑ i : Fin n, ∑ j : Fin n,
          (theta i x (b r) * theta j x (b r)) • T ![E i x, E j x, u, v, w] := by
      apply Finset.sum_congr rfl
      intro r _
      exact (hleft r).trans (hexpand _ _)
    rw [hs]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_smul, ← acN, hright]
  let R := D.curvature x
  let P := fun z : TangentSpace (𝓡 n) x => ∑ r, D.e4 x z (b r) • b r
  let Q := (∑ r, (R (R u v (b r)) (b r) w -
      (2 : ℝ) • R v (b r) (R (b r) u w) +
      (2 : ℝ) • R (b r) u (R v (b r) w))) +
    P (R u v w) - R (P u) v w - R u (P v) w - R u v (P w)
  let Z := fun r s : TangentSpace (𝓡 n) x =>
    R (R u v r) s w - (2 : ℝ) • R v r (R s u w) +
      (2 : ℝ) • R r u (R v s w) + R (R u v w) r s -
      R (R u r s) v w - R u (R v r s) w - R u v (R w r s)
  have a2z := vP3 D x0 x hx u v w
  change Q = ∑ i : Fin n, ∑ j : Fin n, a i j • Z (E i x) (E j x) at a2z
  have htime := o3F F ht x u v w
  change HasDerivAt (fun s => (F.connection s).curvature x u v w)
    ((∑ r, H (eb r) (eb r) (ext u) (ext v) (ext w) x) + Q) t at htime
  rw [htrace, a2z] at htime
  apply htime.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s =>
    (bSd (F.connection s) e.open_baseSet
      (X 0) (X 1) (X 2) (hX 0) (hX 1) (hX 2) hx).symm
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem o3P
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) :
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
    let low := fun (Z : Fin 5 → (y : M) → TangentSpace (𝓡 n) y) y =>
      g.inner y (K 1 (Fin.init Z) y) (Z (Fin.last 4) y)
    ∀ (X Y Z : (y : M) → TangentSpace (𝓡 n) y),
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% X) e.baseSet →
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Y) e.baseSet →
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Z) e.baseSet →
      ∀ {x : M}, x ∈ e.baseSet →
      g.inner x (deriv (fun s => (F.connection s).connection Y x (X x)) t) (Z x) =
        -(∑ i, ∑ j, a x i j * low ![X, E i, Y, Z, E j] x) -
          (∑ i, ∑ j, a x i j * low ![Y, E i, Z, X, E j] x) +
          ∑ i, ∑ j, a x i j * low ![Z, E i, X, Y, E j] x := by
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
  let low := fun (Z : Fin 5 → (y : M) → TangentSpace (𝓡 n) y) y =>
    g.inner y (K 1 (Fin.init Z) y) (Z (Fin.last 4) y)
  intro X Y Z hX hY hZ x hx
  let b := g.orthonormalBasis x
  let ι := Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))
  let eb := fun i : ι => FiberBundle.extend V (b i)
  let ex := trivializationAt V (TangentSpace (𝓡 n)) x
  let U := e.baseSet ∩ ex.baseSet
  have hU : IsOpen U := e.open_baseSet.inter ex.open_baseSet
  have hxU : x ∈ U := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let S := fun Q : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Q) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have heb (i : ι) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
      (T% (eb i)) U := by
    have hc : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞
        (fun _y : M => (ex ⟨x, b i⟩).2) ex.baseSet := contMDiffOn_const
    have hec : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞
        (fun y => (ex ⟨y, eb i y⟩).2) ex.baseSet := by
      apply hc.congr
      intro y hy
      change (ex ⟨y, ex.symm y (ex ⟨x, b i⟩).2⟩).2 = (ex ⟨x, b i⟩).2
      simpa only using congrArg Prod.snd (ex.apply_mk_symm hy (ex ⟨x, b i⟩).2)
    have hs : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
        (T% (eb i)) ex.baseSet := by
      intro y hy
      rw [ex.contMDiffWithinAt_section _ hy]
      exact hec y hy
    exact hs.mono inter_subset_right
  let N := fun (A B : (y : M) → TangentSpace (𝓡 n) y) y =>
    D.connection B y (A y)
  let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) y =>
    D.abO A B C y
  let dR := fun (A B C W : (y : M) → TangentSpace (𝓡 n) y) y =>
    N A (R B C W) y - R (N A B) C W y -
      R B (N A C) W y - R B C (N A W) y
  have hK (Q : Fin 4 → (y : M) → TangentSpace (𝓡 n) y) :
      K 1 Q = dR (Q 0) (Q 1) (Q 2) (Q 3) := by
    funext y
    simp [K, arL, Fin.sum_univ_succ,
      Fin.tail, dR, N, R, sub_add_eq_sub_sub]
  obtain ⟨T, hT⟩ := fQ7 D x
  have hframe (v : TangentSpace (𝓡 n) x) :
      v = ∑ i : Fin n, theta i x v • E i x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V v) hx
  have acN (i j : Fin n) :
      a x i j = ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  have htrace (u v w : TangentSpace (𝓡 n) x) :
      (∑ i, ∑ j, a x i j * g.inner x (T u (E i x) v w) (E j x)) =
        ∑ r : ι, g.inner x (T u (b r) v w) (b r) := by
    have hterm (r : ι) : g.inner x (T u (b r) v w) (b r) =
        ∑ i, ∑ j, (theta i x (b r) * theta j x (b r)) *
          g.inner x (T u (E i x) v w) (E j x) := by
      calc
        _ = g.inner x (T u (∑ i, theta i x (b r) • E i x) v w)
            (∑ j, theta j x (b r) • E j x) :=
          congrArg₂ (fun A B => g.inner x (T u A v w) B) (hframe (b r)) (hframe (b r))
        _ = _ := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    simp only [acN, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [hterm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  have nW (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (i j : Fin n) :
      low ![A, E i, B, C, E j] x =
        g.inner x (T (A x) (E i x) (B x) (C x)) (E j x) := by
    dsimp only [low]
    rw [hK]
    change g.inner x (dR A (E i) B C x) (E j x) = _
    exact congrArg (fun v => g.inner x v (E j x))
      (hT e.open_baseSet A (E i) B C hA (hE i) hB hC hx).symm
  have horth (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (r : ι) :
      dR A (eb r) B C x = T (A x) (b r) (B x) (C x) := by
    have hh := hT hU A (eb r) B C (hA.mono inter_subset_left) (heb r)
      (hB.mono inter_subset_left) (hC.mono inter_subset_left) hxU
    simpa only [eb, FiberBundle.extend_apply_self] using hh.symm
  have hh := o3W
    F ht e.open_baseSet X Y Z hX hY hZ hx
  change g.inner x (deriv (fun s => (F.connection s).connection Y x (X x)) t) (Z x) =
    -(∑ r : ι, g.inner x (dR X (eb r) Y Z x) (b r)) -
      (∑ r : ι, g.inner x (dR Y (eb r) Z X x) (b r)) +
      ∑ r : ι, g.inner x (dR Z (eb r) X Y x) (b r) at hh
  simp only [horth X Y Z hX hY hZ, horth Y Z X hY hZ hX,
    horth Z X Y hZ hX hY] at hh
  change g.inner x (deriv (fun s => (F.connection s).connection Y x (X x)) t) (Z x) =
    -(∑ i, ∑ j, a x i j * low ![X, E i, Y, Z, E j] x) -
      (∑ i, ∑ j, a x i j * low ![Y, E i, Z, X, E j] x) +
      ∑ i, ∑ j, a x i j * low ![Z, E i, X, Y, E j] x
  simp only [nW X Y Z hX hY hZ, nW Y Z X hY hZ hX,
    nW Z X Y hZ hX hY, htrace]
  exact hh
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vPo
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) :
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
    ∀ (X : Fin 4 → (y : M) → TangentSpace (𝓡 n) y),
      (∀ j, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X j)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      g.inner x (deriv (fun s => K s 0 (Fin.init X) x) t -
        ∑ i, ∑ j, a x i j • K t 2 (Fin.cons (E i) (Fin.cons (E j) (Fin.init X))) x)
          (X (Fin.last 3) x) =
        ap6.evaluate ap6.ikq
            (a x) (fun r Z => low r Z x) E X +
          ap6.evaluate ap6.ikr
            (a x) (fun r Z => low r Z x) E X +
          ap6.evaluate ap6.iks
            (a x) (fun r Z => low r Z x) E X +
          ap6.evaluate ap6.ikt
            (a x) (fun r Z => low r Z x) E X +
          ap6.evaluate ap6.iku
            (a x) (fun r Z => low r Z x) E X +
          ap6.evaluate ap6.ikv
            (a x) (fun r Z => low r Z x) E X +
          ap6.evaluate ap6.ikw
            (a x) (fun r Z => low r Z x) E X := by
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
  intro X hX x hx
  let R := D.curvature x
  let L := fun u v w z => g.inner x (R u v w) z
  let Z := fun r s : TangentSpace (𝓡 n) x =>
    R (R (X 0 x) (X 1 x) r) s (X 2 x) -
      (2 : ℝ) • R (X 1 x) r (R s (X 0 x) (X 2 x)) +
      (2 : ℝ) • R r (X 0 x) (R (X 1 x) s (X 2 x)) +
      R (R (X 0 x) (X 1 x) (X 2 x)) r s -
      R (R (X 0 x) r s) (X 1 x) (X 2 x) -
      R (X 0 x) (R (X 1 x) r s) (X 2 x) -
      R (X 0 x) (X 1 x) (R (X 2 x) r s)
  have hd := (vTu F ht x0
    (Fin.init X) (fun j => hX j.castSucc) hx).deriv
  change deriv (fun s => K s 0 (Fin.init X) x) t =
    (∑ i, ∑ j, a x i j • K t 2 (Fin.cons (E i) (Fin.cons (E j) (Fin.init X))) x) +
      ∑ i, ∑ j, a x i j • Z (E i x) (E j x) at hd
  rw [ap6.vQt, hd, add_sub_cancel_left]
  let S := fun Q : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Q) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ _ i
  let fill := fun (γ : Fin 4 → Fin n) => Sum.elim X (fun s => E (γ s))
  have aAc (γ : Fin 4 → Fin n) (s : Fin 4 ⊕ Fin 4) : S (fill γ s) := by
    cases s with
    | inl j => exact hX j
    | inr j => exact hE (γ j)
  have nW (γ : Fin 4 → Fin n) (slots : Fin 4 → Fin 4 ⊕ Fin 4) :
      low 0 (fun j => fill γ (slots j)) x =
        L (fill γ (slots 0) x) (fill γ (slots 1) x)
          (fill γ (slots 2) x) (fill γ (slots 3) x) := by
    change g.inner x
      (D.abO (fill γ (slots 0)) (fill γ (slots 1)) (fill γ (slots 2)) x)
        (fill γ (slots 3) x) = _
    rw [← bSd D e.open_baseSet _ _ _
      (aAc γ _) (aAc γ _) (aAc γ _) hx]
  have hr := vP4 D x0 x hx
    (X 0 x) (X 1 x) (X 2 x) (X (Fin.last 3) x)
  change g.inner x (∑ j0, ∑ j1, a x j0 j1 • Z (E j0 x) (E j1 x)) (X (Fin.last 3) x) =
    ∑ j0, ∑ j1, ∑ i0, ∑ i1, (a x i0 i1 * a x j0 j1) *
      (L (X 0 x) (X 1 x) (E j0 x) (E i1 x) *
        L (E i0 x) (E j1 x) (X 2 x) (X (Fin.last 3) x) -
      2 * (L (X 1 x) (E j0 x) (E i0 x) (X (Fin.last 3) x) *
        L (E j1 x) (X 0 x) (X 2 x) (E i1 x)) +
      2 * (L (E j0 x) (X 0 x) (E i0 x) (X (Fin.last 3) x) *
        L (X 1 x) (E j1 x) (X 2 x) (E i1 x)) +
      L (X 0 x) (X 1 x) (X 2 x) (E i1 x) *
        L (E i0 x) (E j0 x) (E j1 x) (X (Fin.last 3) x) -
      L (X 0 x) (E j0 x) (E j1 x) (E i1 x) *
        L (E i0 x) (X 1 x) (X 2 x) (X (Fin.last 3) x) -
      L (X 1 x) (E j0 x) (E j1 x) (E i1 x) *
        L (X 0 x) (E i0 x) (X 2 x) (X (Fin.last 3) x) -
      L (X 2 x) (E j0 x) (E j1 x) (E i1 x) *
        L (X 0 x) (X 1 x) (E i0 x) (X (Fin.last 3) x)) at hr
  rw [hr]
  change _ = ap6.jHy (a x) (fun r W => low r W x) E X
  dsimp only [ap6.jHy]
  rw [ap6.lyW]
  have aCV (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
      (∑ u, ∑ v, ∑ i, ∑ j, f i j u v) = ∑ i, ∑ j, ∑ u, ∑ v, f i j u v := by
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [aCV]
  apply Finset.sum_congr rfl
  intro i0 _
  apply Finset.sum_congr rfl
  intro i1 _
  apply Finset.sum_congr rfl
  intro j0 _
  apply Finset.sum_congr rfl
  intro j1 _
  let poly := fun f : (Fin 4 → Fin 4 ⊕ Fin 4) → ℝ =>
    f ![.inl 0, .inl 1, .inr 2, .inr 1] * f ![.inr 0, .inr 3, .inl 2, .inl 3] -
      2 * (f ![.inl 1, .inr 2, .inr 0, .inl 3] * f ![.inr 3, .inl 0, .inl 2, .inr 1]) +
      2 * (f ![.inr 2, .inl 0, .inr 0, .inl 3] * f ![.inl 1, .inr 3, .inl 2, .inr 1]) +
      f ![.inl 0, .inl 1, .inl 2, .inr 1] * f ![.inr 0, .inr 2, .inr 3, .inl 3] -
      f ![.inl 0, .inr 2, .inr 3, .inr 1] * f ![.inr 0, .inl 1, .inl 2, .inl 3] -
      f ![.inl 1, .inr 2, .inr 3, .inr 1] * f ![.inl 0, .inr 0, .inl 2, .inl 3] -
      f ![.inl 2, .inr 2, .inr 3, .inr 1] * f ![.inl 0, .inl 1, .inr 0, .inl 3]
  exact (congrArg (fun f => (a x i0 i1 * a x j0 j1) * poly f)
    (funext (nW ![i0, i1, j0, j1]))).symm
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle BigOperators Topology
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
private theorem v5z {g : RiemannianMetric n M}
    (D : aO g)
    (Z : Fin n → (y : M) → Qc (𝓡 n) y) {x : M}
    (hZ : ∀ a, Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (Z a)) x)
    (v : Qc (𝓡 n) x) :
    D.connection (fun y => ∑ a, Z a y) x v =
      ∑ a, D.connection (Z a) x v := by
  classical
  have hc := D.connection.isCovariantDerivativeOn (s := Set.univ)
  have hsum (s : Finset (Fin n)) :
      D.connection (fun y => ∑ a ∈ s, Z a y) x v =
        ∑ a ∈ s, D.connection (Z a) x v := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        change D.connection 0 x v = 0
        rw [hc.zero, ContinuousLinearMap.zero_apply]
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        change D.connection (Z a + fun y => ∑ c ∈ s, Z c y) x v = _
        rw [hc.add (hZ a) (MDifferentiableAt.sum_section fun c _ => hZ c),
          ContinuousLinearMap.add_apply, ih]
  exact hsum Finset.univ
theorem lBD
    {g : RiemannianMetric n M} (D : aO g)
    (F : Fin n → (y : M) → Qc (𝓡 n) y)
    (f : Fin n → M → ℝ) (Q : (y : M) → Qc (𝓡 n) y)
    {x : M}
    (hF : ∀ a, Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (F a)) x)
    (hf : ∀ a, Qi (𝓡 n) 𝓘(ℝ, ℝ) (f a) x)
    (hQ : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Q) x)
    (hrep : ∀ᶠ y in 𝓝 x, Q y = ∑ a, f a y • F a y)
    (v : Qc (𝓡 n) x) :
    D.connection Q x v =
      ∑ a, (f a x • D.connection (F a) x v +
        mvfderiv (𝓡 n) (f a) x v • F a x) := by
  have hc := D.connection.isCovariantDerivativeOn (s := Set.univ)
  have hterm (a : Fin n) : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% ((f a) • F a)) x := (hf a).smul_section (hF a)
  have heq := hc.congr_of_eventuallyEq hQ
    (MDifferentiableAt.sum_section fun a _ => hterm a) Filter.univ_mem hrep
  calc
    D.connection Q x v =
        D.connection (fun y => ∑ a, f a y • F a y) x v :=
      congrArg (fun L => L v) heq
    _ = ∑ a, D.connection ((f a) • F a) x v :=
      v5z D (fun a => (f a) • F a) hterm v
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg (fun L => L v) (hc.leibniz (hF a) (hf a))
def jI1
    (F : Fin n → (y : M) → Qc (𝓡 n) y)
    (Γ : Fin n → Fin n → Fin n → M → ℝ)
    (x : M) (i j k l : Fin n) : ℝ :=
  mvfderiv (𝓡 n) (Γ l j k) x (F i x) -
    mvfderiv (𝓡 n) (Γ l i k) x (F j x) +
    ∑ a, (Γ a j k x * Γ l i a x - Γ a i k x * Γ l j a x)
theorem vZ1
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (F : Fin n → (y : M) → Qc (𝓡 n) y)
    (hF : ∀ a, Qe (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (F a)) U)
    (Γ : Fin n → Fin n → Fin n → M → ℝ)
    (hcoeff : ∀ y ∈ U, ∀ a c,
      D.connection (F c) y (F a y) = ∑ l, Γ l a c y • F l y)
    {x : M} (hx : x ∈ U)
    (hΓ : ∀ l a c, Qi (𝓡 n) 𝓘(ℝ, ℝ) (Γ l a c) x)
    (b : Module.Basis (Fin n) ℝ (Qc (𝓡 n) x))
    (hpoint : ∀ a, F a x = b a)
    (a3X : ∀ a c, VectorField.mlieBracket (𝓡 n) (F a) (F c) x = 0)
    (i j k l : Fin n) :
    b.repr (D.curvature x (F i x) (F j x) (F k x)) l =
      jI1 F Γ x i j k l := by
  classical
  have g6i (a : Fin n) :=
    ((hF a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have jU (a c r : Fin n) :
      b.coord r (D.connection (F c) x (F a x)) = Γ r a c x := by
    rw [hcoeff x hx a c, map_sum]
    simp [map_smul, hpoint, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply, Finsupp.single_apply, smul_eq_mul]
  have o9 (a c d r : Fin n) :
      b.coord r (D.connection (fun y => D.connection (F d) y (F c y)) x
        (F a x)) =
      mvfderiv (𝓡 n) (Γ r c d) x (F a x) +
        ∑ m, Γ m c d x * Γ r a m x := by
    have hNs := D.baN hU (F c) (F d) (hF c) (hF d)
    have hN := (hNs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hrep : ∀ᶠ y in 𝓝 x,
        D.connection (F d) y (F c y) = ∑ m, Γ m c d y • F m y :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (fun y hy => hcoeff y hy c d)
    have hexp := lBD D F (fun m => Γ m c d)
      (fun y => D.connection (F d) y (F c y)) g6i
      (fun m => hΓ m c d) hN hrep (F a x)
    rw [hexp, map_sum]
    simp only [map_add, map_smul, smul_eq_mul, jU, Finset.sum_add_distrib]
    have hbasis (m : Fin n) : b.coord r (F m x) = if m = r then 1 else 0 := by
      rw [hpoint m, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    simp [hbasis, add_comm]
  change b.coord l (D.curvature x (F i x) (F j x) (F k x)) = _
  rw [bY.Local.bSd D hU (F i) (F j) (F k)
    (hF i) (hF j) (hF k) hx]
  unfold aO.abO
  rw [a3X i j, map_zero, sub_zero, map_sub, o9 i j k l, o9 j i k l]
  simp only [jI1, Finset.sum_sub_distrib]
  ring
end PoincareMT.anS
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
noncomputable section
namespace PoincareMT
universe u
theorem vSw
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (b' : Module.Basis ι ℝ W)
    (L : V ≃ₗ[ℝ] W)
    (hframe : ∀ i, b' i = L (b i))
    (z : V) (i : ι) :
    b'.repr (L z) i = b.repr z i := by
  have hz : L z = ∑ j, b.repr z j • b' j := by
    calc
      L z = L (∑ j, b.repr z j • b j) := by rw [b.sum_repr]
      _ = ∑ j, b.repr z j • L (b j) := by
        simp only [map_sum, map_smul]
      _ = ∑ j, b.repr z j • b' j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hframe j]
  rw [hz, b'.repr_sum_self]
theorem vSx
    {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (b' : Module.Basis ι ℝ W)
    (L : V ≃ₗ[ℝ] W)
    (hframe : ∀ i, b' i = L (b i))
    (RV : V → V → V → V) (RW : W → W → W → W)
    (hR : ∀ a c d, RW (L a) (L c) (L d) = L (RV a c d))
    (x y : V) :
    ∑ i, b.repr (RV (b i) x y) i =
      ∑ i, b'.repr (RW (b' i) (L x) (L y)) i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hframe i, hR, vSw b b' L hframe]
theorem lkv
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (Φ : Diffeomorph (𝓡 n) (𝓡 n) M M ∞)
    (hsmooth : Qj (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        x (cgQ g Φ x)))
    (D : aO g)
    (P : aO (aOU g Φ hsmooth))
    (x : M) (u v : Qc (𝓡 n) x) :
    P.e4 x u v = D.e4 (Φ x)
      (mfderiv (𝓡 n) (𝓡 n) Φ x u)
      (mfderiv (𝓡 n) (𝓡 n) Φ x v) := by
  let A := Φ.mfderivToContinuousLinearEquiv (by simp) x
  let L : Qc (𝓡 n) x ≃ₗ[ℝ] Qc (𝓡 n) (Φ x) :=
    A.toLinearEquiv
  have aH8 : ∀ z : Qc (𝓡 n) x,
      L z = mfderiv (𝓡 n) (𝓡 n) Φ x z := by
    intro z
    change A z = mfderiv (𝓡 n) (𝓡 n) Φ x z
    exact congrArg (fun f => f z)
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ (by simp) (x := x))
  letI : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  let b : Module.Basis (Fin (Module.finrank ℝ (Qc (𝓡 n) x))) ℝ
      (Qc (𝓡 n) x) :=
    Module.finBasis ℝ (Qc (𝓡 n) x)
  let b' : Module.Basis (Fin (Module.finrank ℝ (Qc (𝓡 n) x))) ℝ
      (Qc (𝓡 n) (Φ x)) := b.map L
  have hframe : ∀ i, b' i = L (b i) := by
    intro i
    rfl
  have hR : ∀ a c d, D.curvature (Φ x) (L a) (L c) (L d) =
      L (P.curvature x a c d) := by
    intro a c d
    have h := dSz.o4V g Φ hsmooth D P x a c d
    rw [aH8 a, aH8 c, aH8 d, aH8 (P.curvature x a c d)]
    exact h.symm
  rw [← aH8 u, ← aH8 v,
    bY.Local.cPb P x u v b,
    bY.Local.cPb D (Φ x) (L u) (L v) b']
  exact vSx b b' L hframe
    (fun a c d => P.curvature x a c d)
    (fun a c d => D.curvature (Φ x) a c d) hR u v
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
theorem yUy
    [CompactSpace M]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (F : bY 3 M (Set.Ico a b))
    (jo : kD.{u})
    (oC : ∀ x : M,
      -6 / (1 + 4 * a) ≤ (F.connection a).aF x)
    (hlog : ∀ t ∈ Set.Ico a b, ∀ x : M,
      0 < max (-((F.connection t).a1j x)) 0 →
        2 * max (-((F.connection t).a1j x)) 0 *
            (Real.log (max (-((F.connection t).a1j x)) 0) +
              Real.log (1 + t) - 3) ≤
          (F.connection t).aF x) :
    ((∀ t ∈ Set.Ico a b, ∀ x : M,
      -6 / (1 + 4 * t) ≤ (F.connection t).aF x) ∧
    (∀ R₀ : ℝ, ∀ t ∈ Set.Ico a b, ∀ x : M,
      (F.connection t).aF x ≤ R₀ →
      (F.connection t).iQ x ≤
        13 * max R₀ (Real.exp 4))) := by
  constructor
  · exact qaO ha hab F jo oC
  · intro R₀ t ht x hR
    obtain ⟨k1, k2, k3, h12, h23, asM, hscalar, hnorm⟩ :=
      (F.connection t).eHK
        (jo.acO 3 M (F.metric t) (F.connection t)) x
    have ab5 : 0 < max (-k3) 0 →
        2 * max (-k3) 0 * (Real.log (max (-k3) 0) + Real.log (1 + t) - 3) ≤
          2 * (k1 + k2 + k3) := by
      intro hX
      simpa [asM, hscalar] using hlog t ht x (by simpa [asM] using hX)
    rw [hscalar] at hR
    exact Poincare.jOH (k1 := k1) (k2 := k2) (k3 := k3)
      (N := (F.connection t).iQ x) (R := 2 * (k1 + k2 + k3))
      (R₀ := R₀) (t := t) (ha.trans ht.1) h12 h23 rfl hnorm hR ab5
theorem uRh
    [CompactSpace M]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (F : bY 3 M (Set.Ico a b))
    (jo : kD.{u})
    (oC : ∀ x : M,
      -6 / (1 + 4 * a) ≤ (F.connection a).aF x)
    (hlog : ∀ t ∈ Set.Ico a b, ∀ x : M,
      0 < max (-((F.connection t).a1j x)) 0 →
        2 * max (-((F.connection t).a1j x)) 0 *
            (Real.log (max (-((F.connection t).a1j x)) 0) +
              Real.log (1 + t) - 3) ≤
          (F.connection t).aF x) :
    (∀ t ∈ Set.Ico a b, ∀ x : M,
      -6 / (1 + 4 * t) ≤ (F.connection t).aF x) ∧
    (∀ t ∈ Set.Ico a b, ∀ x : M, ∃ k1 k2 k3 : ℝ,
      k1 ≥ k2 ∧ k2 ≥ k3 ∧
      (F.connection t).a1j x = k3 ∧
      (F.connection t).aF x = 2 * (k1 + k2 + k3) ∧
      (F.connection t).iQ x ^ 2 =
        4 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)) ∧
    (∀ R₀ : ℝ, ∀ t ∈ Set.Ico a b, ∀ x : M,
      (F.connection t).aF x ≤ R₀ →
      (F.connection t).iQ x ≤
        13 * max R₀ (Real.exp 4)) := by
  have hbounds := yUy ha hab F jo oC hlog
  refine ⟨hbounds.1, ?_, hbounds.2⟩
  intro t ht x
  obtain ⟨k1, k2, k3, h12, h23, asM, hscalar, hnorm⟩ :=
    (F.connection t).eHK
      (jo.acO 3 M (F.metric t) (F.connection t)) x
  exact ⟨k1, k2, k3, h12, h23, asM, hscalar, hnorm⟩
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology InnerProductSpace
open Poincare.aPh
universe u
namespace PoincareMT.bY.Frame
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ}
local instance (x : M) : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem yVf
    (F : bY 3 M (Ico a b)) (hC : kD.{u})
    (hab : a < b) {t : ℝ} (ht : t ∈ Ico a b)
    (hn : ∀ x : M, Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3) (p : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    ∀ q ∈ Poincare.acI.bV7 (ba8 (hn p) 0),
      ⟪q.2, (1 + t) • cCT F hC t p - q.1⟫_ℝ =
        Metric.infDist ((1 + t) • cCT F hC t p)
          (ba8 (hn p) 0) →
      IsLocalMax (fun x => Metric.infDist
        ((1 + t) • cCT F hC t x)
        (ba8 (hn x) 0)) p →
      ⟪q.2, (1 + t) • gL3 F hC t p⟫_ℝ ≤ 0 := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  intro q hq aaD hmax
  let D := F.connection t
  let T (x : M) := (1 + t) • D.a4s
    (hC.acO 3 M (F.metric t) D) x
  have hR := D.eWC
    (hC.acO 3 M (F.metric t) D)
  have hT : vX (fun x v => T x v) := by
    simpa only [T, aei.smul_apply, smul_eq_mul,
      aO.cJR] using hR.const_mul (1 + t)
  let e (x : M) := (dDA F t x).toLinearEquiv
  have hpull (x : M) : aei.toMultilinear.symm
      ((aei.toMultilinear (T x)).compLinearMap (fun _ => (e x).toLinearMap)) =
      (1 + t) • cCT F hC t x := by
    apply aei.ext
    intro v
    rfl
  have ab7 : aei.toMultilinear.symm
      ((aei.toMultilinear (D.dOl hT p)).compLinearMap
        (fun _ => (e p).toLinearMap)) =
      (1 + t) • gL3 F hC t p := by
    apply aei.ext
    intro v
    simp only [LinearEquiv.apply_symm_apply, MultilinearMap.compLinearMap_apply,
      aO.hN9, aei.smul_apply,
      smul_eq_mul, qaZ]
    simp only [T, aei.smul_apply, smul_eq_mul,
      aO.cJR]
    rw [D.joF hR (D.a3P hR)]
    rw [← jLI F t p]
    rfl
  have h := D.yVe hn e
    (fky F hab ht) T hT p (s := 0) (by norm_num) q hq
    (by simpa only [hpull] using aaD) (by simpa only [hpull] using hmax)
  rwa [ab7] at h
end PoincareMT.bY.Frame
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
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local instance afqo : Qh (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqp : Qs ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqq :
    Qh (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqr :
    Qs ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def b7b {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (α : ℝ → M) (s : ℝ) : Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
  let q := (extChartAt (𝓡 n) x) ∘ α
  (q s, aGl F T x (s, q s) (deriv q s))
theorem mjr {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (α : ℝ → M) {s : ℝ}
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    aSd F T x univ s (b7b F T x α s) =
      (deriv ((extChartAt (𝓡 n) x) ∘ α) s,
        aQC
          (aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s)))
          (aAB (ay9 F T x) (s, extChartAt (𝓡 n) x (α s)))
          (deriv ((extChartAt (𝓡 n) x) ∘ α) s)) := by
  let q := (extChartAt (𝓡 n) x) ∘ α
  have htarget : q s ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hx)
  change aSd F T x univ s
    (q s, aGl F T x (s, q s) (deriv q s)) = _
  dsimp only [aSd]
  rw [cyC _ (dbL F T x htarget)]
  rw [c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
      _ univ_mem htarget,
    c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
      _ univ_mem htarget]
  rfl
structure bf7 {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (U : Set ℝ) : Prop where
  smooth : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U
  phase : ∀ s ∈ U, ∀ x : M,
    α s ∈ (chartAt (Qa ℝ (Fin n)) x).source →
    Qm (b7b F T x α)
      (aSd F T x univ s (b7b F T x α s)) s
theorem bf7.mono {J : Set ℝ} {F : bY n M J} {T : ℝ}
    {α : ℝ → M} {U V : Set ℝ} (hα : bf7 F T α U) (hVU : V ⊆ U) :
    bf7 F T α V :=
  ⟨hα.smooth.mono hVU, fun s hs ↦ hα.phase s (hVU hs)⟩
theorem bf7.union {J : Set ℝ} {F : bY n M J} {T : ℝ}
    {α : ℝ → M} {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hαU : bf7 F T α U) (hαV : bf7 F T α V) :
    bf7 F T α (U ∪ V) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases hs with hs | hs
    · exact ((hαU.smooth s hs).contMDiffAt (hU.mem_nhds hs)).contMDiffWithinAt
    · exact ((hαV.smooth s hs).contMDiffAt (hV.mem_nhds hs)).contMDiffWithinAt
  · intro s hs
    rcases hs with hs | hs
    · exact hαU.phase s hs
    · exact hαV.phase s hs
theorem mjs {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {α β : ℝ → M} {s : ℝ} (h : α =ᶠ[𝓝 s] β) :
    b7b F T x α =ᶠ[𝓝 s] b7b F T x β := by
  have hq : (extChartAt (𝓡 n) x ∘ α) =ᶠ[𝓝 s] (extChartAt (𝓡 n) x ∘ β) :=
    h.fun_comp (extChartAt (𝓡 n) x)
  filter_upwards [hq, hq.deriv] with r hr hdr
  simp only [b7b, hr, hdr]
theorem bf7.congr {J : Set ℝ} {F : bY n M J} {T : ℝ}
    {α β : ℝ → M} {U : Set ℝ} (hU : IsOpen U) (hα : bf7 F T α U)
    (heq : EqOn β α U) : bf7 F T β U := by
  refine ⟨hα.smooth.congr heq, ?_⟩
  intro s hs x hx
  have iJ : β =ᶠ[𝓝 s] α := Filter.eventuallyEq_of_mem (hU.mem_nhds hs) heq
  have hp := mjs F T x iJ
  have h := hα.phase s hs x (by simpa only [heq hs] using hx)
  rw [← hp.self_of_nhds] at h
  exact h.congr_of_eventuallyEq hp
theorem mjt {J U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) (hU : IsOpen U)
    (htime : ∀ s ∈ U, T - s ^ 2 ∈ J) :
    Ql ℝ ∞ (Function.uncurry (aSd F T x univ))
      (U ×ˢ ((extChartAt (𝓡 n) x).target ×ˢ univ)) := by
  apply (eQW F jo T x hU.uniqueDiffOn htime).congr
  intro z hz
  unfold Function.uncurry aSd
  rw [c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
      _ univ_mem hz.2.1,
    c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
      _ univ_mem hz.2.1,
    c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
      _ (hU.mem_nhds hz.1) hz.2.1,
    c1s (isOpen_extChartAt_target (I := 𝓡 n) x)
      _ (hU.mem_nhds hz.1) hz.2.1]
theorem yYE {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C)
    (ht : T - s ^ 2 ∈ interior J)
    (z : Qa ℝ (Fin n) × Qa ℝ (Fin n))
    (hz : z.1 ∈ (extChartAt (𝓡 n) x).target) :
    aSd F T x C s z = aSd F T x univ s z := by
  have hG := (bdT (isOpen_extChartAt_target (I := 𝓡 n) x)
    (ac9 F T x) (btE F T x htime) hs hz).unique
    (bPA (aTO F T x) _
      (bhO F T x) ⟨ht, hz⟩)
  have hV := (bdT (isOpen_extChartAt_target (I := 𝓡 n) x)
    (ay9 F T x) (cRW F jo T x htime) hs hz).unique
    (bPA (aTO F T x) _
      (cKA F jo T x) ⟨ht, hz⟩)
  unfold aSd
  rw [hG, hV,
    c1s (isOpen_extChartAt_target (I := 𝓡 n) x) _ univ_mem hz,
    c1s (isOpen_extChartAt_target (I := 𝓡 n) x) _ univ_mem hz]
set_option maxHeartbeats 1600000 in
theorem qcn {J U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hU : IsOpen U) (α : ℝ → M)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (htime : ∀ s ∈ U, T - s ^ 2 ∈ interior J)
    (E : agB U α (acy (n := n) α U))
    (hE : ∀ s ∈ U, aTN F T α U E s) :
    bf7 F T α U := by
  refine ⟨hα, ?_⟩
  intro s hs x hx
  let N := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hN : IsOpen N := hα.continuousOn.isOpen_inter_preimage hU
    (chartAt (Qa ℝ (Fin n)) x).open_source
  have hNU : N ⊆ U := inter_subset_left
  have hsN : s ∈ N := ⟨hs, hx⟩
  have hsrc : MapsTo α N (chartAt (Qa ℝ (Fin n)) x).source := fun _ hr ↦ hr.2
  let E' := j1N hU hN hNU α E
  have atM : aTN F T α N E' s := by
    intro W
    rw [qbx F T hU hN hNU α E hsN W]
    exact hE s hs W
  have boN := qbz F jo T hN x α
    ((hα.mono hNU).of_le (by simp)) hsrc E' hsN (htime s hs) atM
  let q := (extChartAt (𝓡 n) x) ∘ α
  have hqd : Qm q (deriv q s) s :=
    (((dGe x α (hα.mono hNU) hsrc) s hsN).contDiffAt
      (hN.mem_nhds hsN)).differentiableAt (by simp) |>.hasDerivAt
  rw [mjr F T x α hx]
  exact hqd.prodMk boN
set_option maxHeartbeats 1000000 in
theorem qcu {J U : Set ℝ} (F : bY n M J) (T : ℝ)
    {α : ℝ → M} (hα : bf7 F T α U) {s : ℝ} (hs : s ∈ U)
    (x : M) (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    Qm (fun r ↦ aPc
        (ac9 F T x (r, extChartAt (𝓡 n) x (α r)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) r))
      (aQC
        (aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s)))
        (aAB (ay9 F T x) (s, extChartAt (𝓡 n) x (α s)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s)) s := by
  have h : Qm (fun r ↦ (b7b F T x α r).2)
      (aSd F T x univ s (b7b F T x α s)).2 s :=
    (hα.phase s hs x hx).snd
  rw [mjr F T x α hx] at h
  exact h
theorem qcp {J U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hU : IsOpen U)
    {α : ℝ → M} (hα : bf7 F T α U)
    (htime : ∀ s ∈ U, T - s ^ 2 ∈ interior J) :
    ∃ E : agB U α (acy (n := n) α U),
      ∀ s ∈ U, aTN F T α U E s := by
  apply qbn F T hU α
  intro s hs
  let x := α s
  let N := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hN : IsOpen N := hα.smooth.continuousOn.isOpen_inter_preimage hU
    (chartAt (Qa ℝ (Fin n)) x).open_source
  have hNU : N ⊆ U := inter_subset_left
  have hsrc : MapsTo α N (chartAt (Qa ℝ (Fin n)) x).source := fun _ hr ↦ hr.2
  refine ⟨N, hN, ⟨hs, mem_chart_source _ _⟩, hNU,
    cKy hN x α (hα.smooth.mono hNU) hsrc, ?_⟩
  intro r hr
  exact mhM F jo T hN x α
    (hα.smooth.mono hNU) hsrc hr (htime r hr.1)
    (qcu F T hα hr.1 x hr.2)
set_option maxHeartbeats 1800000 in
theorem yYF {J U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) (hU : IsOpen U)
    (htime : ∀ s ∈ U, T - s ^ 2 ∈ interior J) {s : ℝ} (hs : s ∈ U)
    (q₀ P₀ : Qa ℝ (Fin n)) (hq₀ : q₀ ∈ (extChartAt (𝓡 n) x).target) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ → M,
      Ioo (s - 2 * ε) (s + 2 * ε) ⊆ U ∧
      bf7 F T α (Ioo (s - 2 * ε) (s + 2 * ε)) ∧
      b7b F T x α s = (q₀, P₀) ∧
      MapsTo α (Ioo (s - 2 * ε) (s + 2 * ε))
        (chartAt (Qa ℝ (Fin n)) x).source := by
  let e := extChartAt (𝓡 n) x
  obtain ⟨ε, hε, z, hz₀, hWU, hzT, hzs, hzd⟩ := yYG hU
    ((isOpen_extChartAt_target (I := 𝓡 n) x).prod isOpen_univ)
    (aSd F T x univ)
    (mjt F jo T x hU (fun r hr ↦ interior_subset (htime r hr)))
    hs (show (q₀, P₀) ∈ e.target ×ˢ univ from ⟨hq₀, mem_univ _⟩)
  let W := Ioo (s - 2 * ε) (s + 2 * ε)
  let q := fun r ↦ (z r).1
  let α := e.symm ∘ q
  have hW : IsOpen W := isOpen_Ioo
  have hsW : s ∈ W := ⟨by linarith, by linarith⟩
  have hqT : MapsTo q W e.target := fun r hr ↦ (hzT hr).1
  have hαs : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α W :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp hzs.fst.contMDiffOn hqT
  have hsrc : MapsTo α W (chartAt (Qa ℝ (Fin n)) x).source := by
    intro r hr
    simpa only [α, Function.comp_apply, e, extChartAt_source] using e.map_target (hqT hr)
  have hqeq : EqOn (e ∘ α) q W := fun r hr ↦ e.right_inv (hqT hr)
  have zW (r : ℝ) (hr : r ∈ W) : b7b F T x α r = z r := by
    have fO : Qm q
        (Ring.inverse (aGl F T x (r, q r)) (z r).2) r := (hzd r hr).fst
    have hdiff : deriv (e ∘ α) r = deriv q r :=
      (Filter.eventuallyEq_of_mem (hW.mem_nhds hr) hqeq).deriv_eq
    apply Prod.ext
    · exact hqeq hr
    · change aGl F T x (r, e (α r)) (deriv (e ∘ α) r) = (z r).2
      rw [show e (α r) = q r from hqeq hr, hdiff, fO.deriv]
      exact congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) ↦ A (z r).2)
        (Ring.mul_inverse_cancel _ (dbL F T x (hqT hr)))
  let E := cKy hW x α hαs hsrc
  have aCz (r : ℝ) (hr : r ∈ W) : aTN F T α W E r := by
    have iJ : b7b F T x α =ᶠ[𝓝 r] z :=
      Filter.eventuallyEq_of_mem (hW.mem_nhds hr) zW
    have hp : Qm (b7b F T x α)
        (aSd F T x univ r (b7b F T x α r)) r := by
      rw [zW r hr]
      exact (hzd r hr).congr_of_eventuallyEq iJ
    have hm : Qm (fun t ↦ (b7b F T x α t).2)
        (aSd F T x univ r (b7b F T x α r)).2 r := hp.snd
    have hm' : Qm (fun t ↦ aPc
          (ac9 F T x (t, e (α t))) (deriv (e ∘ α) t))
        (aQC
          (aAB (ac9 F T x) (r, e (α r)))
          (aAB (ay9 F T x) (r, e (α r)))
          (deriv (e ∘ α) r)) r := by
      rw [mjr F T x α (hsrc hr)] at hm
      exact hm
    exact mhM F jo T hW x α hαs hsrc hr
      (htime r (hWU hr)) hm'
  exact ⟨ε, hε, α, hWU,
    qcn F jo T hW α hαs
      (fun r hr ↦ htime r (hWU hr)) E aCz, (zW s hsW).trans hz₀, hsrc⟩
set_option maxHeartbeats 1000000 in
theorem yYH {J U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, T - s ^ 2 ∈ J) {α β : ℝ → M}
    (hα : bf7 F T α U) (hβ : bf7 F T β U)
    {s : ℝ} (hs : s ∈ U) (x : M)
    (hαx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hβx : β s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (heq : b7b F T x α s = b7b F T x β s) :
    α =ᶠ[𝓝 s] β := by
  let e := extChartAt (𝓡 n) x
  let z := b7b F T x α
  let w := b7b F T x β
  have htarget : (z s).1 ∈ e.target := e.map_source (by
    simpa only [e, extChartAt_source] using hαx)
  have hdom : (s, z s) ∈ U ×ˢ (e.target ×ˢ univ) := ⟨hs, htarget, mem_univ _⟩
  have aaL : ContDiffAt ℝ 1
      (Function.uncurry (aSd F T x univ)) (s, z s) :=
    (((mjt F jo T x hU htime) _ hdom).contDiffAt
      ((hU.prod ((isOpen_extChartAt_target (I := 𝓡 n) x).prod isOpen_univ)).mem_nhds
        hdom)).of_le (by simp)
  have hαc := ((hα.smooth s hs).contMDiffAt (hU.mem_nhds hs)).continuousAt
  have hβc := ((hβ.smooth s hs).contMDiffAt (hU.mem_nhds hs)).continuousAt
  have qcw := hαc ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hαx)
  have qcx := hβc ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hβx)
  have hz : ∀ᶠ r in 𝓝 s, Qm z (aSd F T x univ r (z r)) r := by
    filter_upwards [hU.mem_nhds hs, qcw] with r hr hx
    exact hα.phase r hr x hx
  have hw : ∀ᶠ r in 𝓝 s, Qm w (aSd F T x univ r (w r)) r := by
    filter_upwards [hU.mem_nhds hs, qcx] with r hr hx
    exact hβ.phase r hr x hx
  have zW := yYI _ aaL hz hw heq
  filter_upwards [zW, qcw, qcx] with r hr hαr hβr
  have hq : e (α r) = e (β r) := congrArg Prod.fst hr
  have yYJ : α r ∈ e.source := by
    simpa only [e, extChartAt_source] using
      (show α r ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source from hαr)
  have yYK : β r ∈ e.source := by
    simpa only [e, extChartAt_source] using
      (show β r ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source from hβr)
  calc
    α r = e.symm (e (α r)) := (e.left_inv yYJ).symm
    _ = e.symm (e (β r)) := congrArg e.symm hq
    _ = β r := e.left_inv yYK
set_option maxHeartbeats 1000000 in
theorem qcv [T2Space M] {J U : Set ℝ}
    (F : bY n M J) (jo : kD.{u}) (T : ℝ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (htime : ∀ s ∈ U, T - s ^ 2 ∈ J)
    {α β : ℝ → M} (hα : bf7 F T α U) (hβ : bf7 F T β U)
    {s : ℝ} (hs : s ∈ U) (aqD : α =ᶠ[𝓝 s] β) : EqOn α β U := by
  let S := {r : ℝ | α =ᶠ[𝓝 r] β}
  have hS : IsOpen S := isOpen_setOf_eventually_nhds
  have hcl : closure S ∩ U ⊆ S := by
    intro r hr
    haveI : NeBot (𝓝[S] r) := mem_closure_iff_nhdsWithin_neBot.mp hr.1
    have hαc := ((hα.smooth r hr.2).contMDiffAt (hU.mem_nhds hr.2)).continuousAt
    have hβc := ((hβ.smooth r hr.2).contMDiffAt (hU.mem_nhds hr.2)).continuousAt
    have yYL : α =ᶠ[𝓝[S] r] β := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ht.self_of_nhds
    have hbase : α r = β r := tendsto_nhds_unique
      ((hαc.tendsto.mono_left nhdsWithin_le_nhds).congr' yYL)
      (hβc.tendsto.mono_left nhdsWithin_le_nhds)
    let x := α r
    have hxα : α r ∈ (chartAt (Qa ℝ (Fin n)) x).source := mem_chart_source _ _
    have hxβ : β r ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by rwa [← hbase]
    have jK9 : b7b F T x α =ᶠ[𝓝[S] r]
        b7b F T x β := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (mjs F T x ht).self_of_nhds
    have hp : b7b F T x α r = b7b F T x β r :=
      tendsto_nhds_unique
        (((hα.phase r hr.2 x hxα).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' jK9)
        ((hβ.phase r hr.2 x hxβ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact yYH F jo T hU htime hα hβ hr.2 x hxα hxβ hp
  have hUS : U ⊆ S := hUc.subset_of_closure_inter_subset hS ⟨s, hs, aqD⟩ hcl
  exact fun r hr ↦ (hUS hr).self_of_nhds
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
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem mjC {C D : Set ℝ} (α : ℝ → M) {s : ℝ}
    (hC : UniqueDiffWithinAt ℝ C s) (hD : UniqueDiffWithinAt ℝ D s)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    acy (n := n) α C s = acy (n := n) α D s := by
  unfold acy
  rw [mfderivWithin_eq_mfderiv hC.uniqueMDiffWithinAt hα,
    mfderivWithin_eq_mfderiv hD.uniqueMDiffWithinAt hα]
theorem f1s {J C D : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α : ℝ → M}
    {Y : ∀ s, Qc (𝓡 n) (α s)} (hDC : D ⊆ C)
    (E : agB C α Y) {s : ℝ}
    (hC : UniqueDiffWithinAt ℝ C s) (hD : UniqueDiffWithinAt ℝ D s)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y C E s =
      ajM F time α Y D (deE hDC E) s := by
  unfold ajM deE
  rw [mjC α hC hD hα]
theorem f1y {x y : M} (h : x = y) (v : Qc (𝓡 n) x) :
    ((h ▸ v) : Qc (𝓡 n) y) = v := by
  cases h
  rfl
variable {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ}
  {p : adA F T τ₁ τ₂}
theorem f1t (R R' : a1F p) :
    EqOn R.curve R'.curve (abF τ₁ τ₂) :=
  fun s hs ↦ (R.agrees s hs).trans (R'.agrees s hs).symm
theorem miI (R : a1F p) {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂) :
    Qi (𝓘(ℝ, ℝ)) (𝓡 n) R.curve s :=
  ((R.smooth s (R.adn hs)).contMDiffAt
    (R.acq.mem_nhds (R.adn hs))).mdifferentiableAt (by simp)
theorem qcK {R R' : a1F p}
    {Y : ∀ τ, Qc (𝓡 n) (p.curve τ)}
    (Q : bJJ R Y) (Q' : bJJ R' Y) {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂) : Q.field s = Q'.field s := by
  have hQ := (Q.agrees s hs).trans
    (f1y (n := n) (R.agrees s hs).symm (Y (s ^ 2)))
  have hQ' := (Q'.agrees s hs).trans
    (f1y (n := n) (R'.agrees s hs).symm (Y (s ^ 2)))
  exact hQ.trans hQ'.symm
theorem mjB {R R' : a1F p}
    {Y : ∀ τ, Qc (𝓡 n) (p.curve τ)}
    (Q : bJJ R Y) (Q' : bJJ R' Y) {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂) : Q.cCV s = Q'.cCV s := by
  exact f1u F (fun r ↦ T - r ^ 2)
    (f1t R R') (fun r hr ↦ qcK Q Q' hr)
      Q.extension Q'.extension hs
      (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hs)
      (miI R' hs)
theorem yZg {R R' : a1F p}
    {Y : ∀ τ, Qc (𝓡 n) (p.curve τ)}
    (Q : bJJ R Y) (Q' : bJJ R' Y) {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂) : Q.eyX s = Q'.eyX s := by
  exact f1u F (fun r ↦ T - r ^ 2)
    (f1t R R') (fun r hr ↦ mjB Q Q' hr)
      Q.bCX Q'.bCX hs
      (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hs)
      (miI R' hs)
def yZh {R : a1F p}
    {Y : ∀ τ, Qc (𝓡 n) (p.curve τ)}
    (Q : bJJ R Y) (R' : a1F p) : bJJ R' Y := by
  let E := dGh (f1t R R') (fun _ _ ↦ rfl) Q.extension
  have fO : ∀ s ∈ abF τ₁ τ₂, Q.cCV s =
      ajM F (fun r ↦ T - r ^ 2) R'.curve Q.field
        (abF τ₁ τ₂) E s := by
    intro s hs
    exact gMl F (fun r ↦ T - r ^ 2)
      (f1t R R') (fun _ _ ↦ rfl) Q.extension hs
  exact {
    field := Q.field
    agrees := fun s hs ↦ ((Q.agrees s hs).trans
      (f1y (n := n) (R.agrees s hs).symm (Y (s ^ 2)))).trans
        (f1y (n := n) (R'.agrees s hs).symm (Y (s ^ 2))).symm
    extension := E
    bCX := dGh (f1t R R')
      fO Q.bCX }
theorem qcL
    (R R' : bGh p)
    {Y : ∀ τ, Qc (𝓡 n) (p.curve τ)}
    (Q : bJJ R.path Y) (Q' : bJJ R'.path Y) {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂)
    (W : Qc (𝓡 n) (R.path.curve s)) :
    fpP R Q s W = fpP R' Q' s W := by
  have aak := f1t R.path R'.path
  have aaL := qcK Q Q' hs
  have fO := mjB Q Q' hs
  have kJ := yZg Q Q' hs
  have aev := drx (n := n) aak hs
  unfold fpP
  rw [aak hs, aaL, fO, kJ, aev]
theorem yY3
    {Y : ∀ τ, Qc (𝓡 n) (p.curve τ)}
    (hY : dVO F T τ₁ τ₂ p Y) (R : bGh p) :
    ∃ Q : bJJ R.path Y, Y τ₁ = 0 ∧
      ∀ s ∈ abF τ₁ τ₂,
        ∀ W : Qc (𝓡 n) (R.path.curve s), fpP R Q s W = 0 := by
  obtain ⟨R₀, Q₀, hzero, hres⟩ := hY
  let Q := yZh Q₀ R.path
  refine ⟨Q, hzero, ?_⟩
  intro s hs W
  rw [← qcL R₀ R Q₀ Q hs W]
  exact hres s hs W
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def j1L {C U : Set ℝ} (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : UniqueDiffOn ℝ C) (α : ℝ → M)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (E : agB U α (acy (n := n) α U)) :
    agB C α (acy (n := n) α C) where
  extension := E.extension
  domain := E.domain
  acq := E.acq
  arY s hs := E.arY s (hCU hs)
  smooth := E.smooth
  agrees s hs := (E.agrees s (hCU hs)).trans
    (iD2 hU hCU hC α hα hs).symm
theorem qbu {J C U : Set ℝ}
    (F : bY n M J) (T : ℝ) (hU : IsOpen U)
    (hCU : C ⊆ U) (hC : UniqueDiffOn ℝ C) (α : ℝ → M)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (E : agB U α (acy (n := n) α U))
    {s : ℝ} (hs : s ∈ C) (heq : aTN F T α U E s) :
    aTN F T α C
      (j1L hU hCU hC α hα E) s := by
  intro W
  unfold aUN ajM j1L
  rw [iD2 hU hCU hC α hα hs]
  exact heq W
theorem yWi {U : Set ℝ} (hU : IsOpen U)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U) {s : ℝ} (hs : s ∈ U) :
    ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧
      Nonempty (agB V α (acy (n := n) α V)) := by
  let x := α s
  let V := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hV : IsOpen V := hα.continuousOn.isOpen_inter_preimage hU
    (chartAt (Qa ℝ (Fin n)) x).open_source
  exact ⟨V, hV, ⟨hs, mem_chart_source _ _⟩, inter_subset_left,
    ⟨cKy hV x α (hα.mono inter_subset_left) (fun _ hr ↦ hr.2)⟩⟩
variable {ι : Type v}
theorem yWj {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i)) (α : ℝ → M)
    (E : ∀ i, agB (U i) α
      (acy (n := n) α (U i)))
    (hρ : ρ.IsSubordinate (fun i ↦ (Subtype.val : I → ℝ) ⁻¹' U i))
    (s : I) (heq : ∀ i ∈ ρ.fintsupport s,
      aTN F T α (U i) (E i) s) :
    aTN F T α I
      (ey0 I ρ U hU α E hρ) s := by
  intro W
  let G := (F.metric (T - (s : ℝ) ^ 2)).inner (α s)
  let V (i : ι) := ajM F (fun r ↦ T - r ^ 2) α
    (acy (n := n) α (U i)) (U i) (E i) s
  let R := cJL F (fun r ↦ T - r ^ 2) α s W
  let C := 4 * (s : ℝ) * (F.connection (T - (s : ℝ) ^ 2)).e4 (α s)
    (acy (n := n) α I s) W
  let B := 2 * (s : ℝ) ^ 2 * R - C
  have hS := (ey1 I ρ s).self_of_nhds
  have mhR : ∀ i ∈ ρ.fintsupport s, G (V i) W = B := by
    intro i hi
    have hsU : (s : ℝ) ∈ U i := hρ i ((ρ.mem_fintsupport_iff s i).mp hi)
    have h := heq i hi W
    unfold aUN at h
    rw [← j1M I.isOpen (hU i) s.property hsU] at h
    change G (V i) W - 2 * (s : ℝ) ^ 2 * R + C = 0 at h
    dsimp only [B]
    linarith
  have d7 : G (∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) • V i) W =
      ∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) * G (V i) W := by
    rw [map_sum]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [G.map_smul]
    rfl
  have hinner : G (ajM F (fun r ↦ T - r ^ 2) α
      (acy (n := n) α I) I
      (ey0 I ρ U hU α E hρ) s) W = B := by
    rw [qbw F (fun r ↦ T - r ^ 2) I ρ U hU α E hρ s]
    change G (∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) • V i) W = B
    rw [d7]
    calc
      (∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) * G (V i) W) =
          ∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ) * B :=
        Finset.sum_congr rfl (fun i hi ↦ congrArg
          (fun r ↦ aJP I ρ i (s : ℝ) * r) (mhR i hi))
      _ = (∑ i ∈ ρ.fintsupport s, aJP I ρ i (s : ℝ)) * B :=
        (Finset.sum_mul ..).symm
      _ = B := by rw [f1o I ρ s hS, one_mul]
  change G (ajM F (fun r ↦ T - r ^ 2) α
      (acy (n := n) α I) I
      (ey0 I ρ U hU α E hρ) s) W - 2 * (s : ℝ) ^ 2 * R + C = 0
  rw [hinner]
  dsimp only [B]
  ring
theorem yWk {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {C U : Set ℝ} (bSD : IsClosed C) (hC : UniqueDiffOn ℝ C)
    (hU : IsOpen U) (hCU : C ⊆ U) (α : ℝ → M)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hloc : ∀ s ∈ C, ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧
      ∃ E : agB V α (acy (n := n) α V),
        ∀ r ∈ V, r ∈ C → aTN F T α V E r) :
    ∃ E : agB C α (acy (n := n) α C),
      ∀ s ∈ C, aTN F T α C E s := by
  classical
  have hlocal (s : ℝ) (hs : s ∈ U) :
      ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧
        ∃ E : agB V α (acy (n := n) α V),
          ∀ r ∈ V, r ∈ C → aTN F T α V E r := by
    by_cases hsC : s ∈ C
    · exact hloc s hsC
    · obtain ⟨V, hV, hsV, hVU, ⟨E⟩⟩ := yWi
        (hU.sdiff bSD) α (hα.mono sdiff_subset) ⟨hs, hsC⟩
      exact ⟨V, hV, hsV, hVU.trans sdiff_subset, E,
        fun r hr hrC ↦ False.elim ((hVU hr).2 hrC)⟩
  let O : TopologicalSpace.Opens ℝ := ⟨U, hU⟩
  let : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  choose V hV hsV _hsub E heq using fun s : O ↦ hlocal s s.property
  have hcover : (univ : Set O) ⊆ ⋃ i : O, (Subtype.val : O → ℝ) ⁻¹' V i := by
    intro s _
    exact mem_iUnion.mpr ⟨s, hsV s⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : SmoothPartitionOfUnity O (𝓘(ℝ, ℝ)) O univ,
      ρ.IsSubordinate (fun i ↦ (Subtype.val : O → ℝ) ⁻¹' V i) :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ)) isClosed_univ _
      (fun i ↦ (hV i).preimage continuous_subtype_val) hcover
  let Eg := ey0 O ρ V hV α E hρ
  refine ⟨j1L hU hCU hC α hα Eg, ?_⟩
  intro s hs
  apply qbu F T hU hCU hC α hα Eg hs
  apply yWj F T O ρ V hV α E hρ ⟨s, hCU hs⟩
  intro i hi
  exact heq i s (hρ i ((ρ.mem_fintsupport_iff ⟨s, hCU hs⟩ i).mp hi)) hs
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
section Coefficient
variable {E : Type*} [Qh E] [Qw ℝ E] [CompleteSpace E]
local instance afpT : Qh (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpU : Qs ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afpV : Qh (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpW : Qs ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def iEv (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (DG v w + DG w v - (DG.flip v).flip w)
theorem jFu (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (v w z : E) : iEv DG v w z =
      (DG v w z + DG w v z - DG z v w) / 2 := by
  simp only [iEv, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring
theorem yXd :
    Qp ℝ ∞ (fun z : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E × E) ↦
      iEv z.1 z.2.1 z.2.2) := by
  have hD : Qp ℝ ∞
      (fun z : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × (E × E) ↦ z.1) := contDiff_fst
  have hDf := (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp hD
  have hDu := hDf.clm_apply contDiff_snd.fst
  have yXe := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.contDiff.comp hDu
  have yXf := yXe.clm_apply contDiff_snd.snd
  exact (contDiff_const (c := (1 / 2 : ℝ))).smul
    (((hD.clm_apply contDiff_snd.fst).clm_apply contDiff_snd.snd).add
      ((hD.clm_apply contDiff_snd.snd).clm_apply contDiff_snd.fst) |>.sub yXf)
end Coefficient
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local instance afpX : Qh (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpY : Qs ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afpZ :
    Qh (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afp0 :
    Qs ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def aVN {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (C : Set ℝ) (z : ℝ × Qa ℝ (Fin n))
    (v w : Qa ℝ (Fin n)) : Qa ℝ (Fin n) :=
  Ring.inverse (aGl F T x z)
    ((InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm
      (iEv
        (auF C (extChartAt (𝓡 n) x).target (ac9 F T x) z) v w))
theorem qb2 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {z : ℝ × Qa ℝ (Fin n)}
    (hz : z.2 ∈ (extChartAt (𝓡 n) x).target)
    (η : Qa ℝ (Fin n) →L[ℝ] ℝ) (w : Qa ℝ (Fin n)) :
    ac9 F T x z
        (Ring.inverse (aGl F T x z)
          ((InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm η)) w = η w := by
  let v := (InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm η
  have hinv : aGl F T x z (Ring.inverse (aGl F T x z) v) = v :=
    congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) ↦ A v)
      (Ring.mul_inverse_cancel _ (dbL F T x hz))
  calc
    _ = inner ℝ (aGl F T x z (Ring.inverse (aGl F T x z) v)) w :=
      (InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _).symm
    _ = η w := by rw [hinv, InnerProductSpace.toDual_symm_apply]
theorem jFt {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (C : Set ℝ) {z : ℝ × Qa ℝ (Fin n)}
    (hz : z.2 ∈ (extChartAt (𝓡 n) x).target) (v w q : Qa ℝ (Fin n)) :
    ac9 F T x z (aVN F T x C z v w) q =
      iEv
        (auF C (extChartAt (𝓡 n) x).target (ac9 F T x) z) v w q :=
  qb2 F T x hz _ q
set_option maxHeartbeats 1000000 in
theorem gMh {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (hC : UniqueDiffOn ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    Ql ℝ ∞
      (fun z : (ℝ × Qa ℝ (Fin n)) ×
          (Qa ℝ (Fin n) × Qa ℝ (Fin n)) ↦
        aVN F T x C z.1 z.2.1 z.2.2)
      ((C ×ˢ (extChartAt (𝓡 n) x).target) ×ˢ univ) := by
  let Ω := (C ×ˢ (extChartAt (𝓡 n) x).target) ×ˢ
    (univ : Set (Qa ℝ (Fin n) × Qa ℝ (Fin n)))
  have hfst : Ql ℝ ∞
      (Prod.fst : (ℝ × Qa ℝ (Fin n)) ×
        (Qa ℝ (Fin n) × Qa ℝ (Fin n)) →
          ℝ × Qa ℝ (Fin n)) Ω := contDiffOn_fst
  have hmap : MapsTo Prod.fst Ω (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    fun z hz ↦ hz.1
  have hB := (j1K F T x htime).comp hfst hmap
  have hD := (btF hC
    (isOpen_extChartAt_target (I := 𝓡 n) x) _
    (btE F T x htime)).comp hfst hmap
  have aUT := (yXd (E := Qa ℝ (Fin n))).comp_contDiffOn
    (hD.prodMk (contDiffOn_snd.fst.prodMk contDiffOn_snd.snd))
  exact hB.clm_apply
    ((InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      aUT)
set_option maxHeartbeats 1000000 in
theorem doz {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).connection (oX x w) y (oX x v y) =
      oX x (aVN F T x C (s, extChartAt (𝓡 n) x y) v w) y := by
  let g := F.metric (T - s ^ 2)
  let a := (F.connection (T - s ^ 2)).connection (oX x w) y (oX x v y)
  let b := oX x (aVN F T x C (s, extChartAt (𝓡 n) x y) v w) y
  have ht : extChartAt (𝓡 n) x y ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hy)
  have hp (q : Qa ℝ (Fin n)) :
      g.inner y a (oX x q y) = g.inner y b (oX x q y) := by
    dsimp only [a, b, g]
    rw [miB _ _ hy,
      ← f1n F T htime hy hs v w q,
      ← f1n F T htime hy hs w v q,
      ← f1n F T htime hy hs q v w,
      ← a5H F T hy s, jFt F T x C ht,
      jFu]
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  have hw : oX x (e.continuousLinearMapAt ℝ y (a - b)) y = a - b :=
    e.symmL_continuousLinearMapAt hy _
  have heq := hp (e.continuousLinearMapAt ℝ y (a - b))
  rw [hw] at heq
  have hz : g.inner y (a - b) (a - b) = 0 := by
    calc
      _ = g.inner y a (a - b) - g.inner y b (a - b) :=
        congrArg (fun L : Qc (𝓡 n) y →L[ℝ] ℝ ↦ L (a - b))
          ((g.inner y).map_sub a b)
      _ = 0 := sub_eq_zero.mpr heq
  by_contra hne
  exact (ne_of_gt (g.pos y (a - b) (sub_ne_zero.mpr hne))) hz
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
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem eXh {I C : Set ℝ} (hI : IsOpen I)
    (hIC : I ⊆ C) (α : ℝ → M) {s : ℝ} (hs : s ∈ I) :
    acy (n := n) α I s = acy (n := n) α C s := by
  unfold acy
  rw [mfderivWithin_of_mem_nhds (hI.mem_nhds hs),
    mfderivWithin_of_mem_nhds (mem_of_superset (hI.mem_nhds hs) hIC)]
def eXi {I C : Set ℝ} (hI : IsOpen I)
    (hIC : I ⊆ C) (α : ℝ → M)
    (E : agB C α (acy (n := n) α C)) :
    agB I α (acy (n := n) α I) where
  extension := E.extension
  domain := E.domain
  acq := E.acq
  arY s hs := E.arY s (hIC hs)
  smooth := E.smooth
  agrees s hs := (E.agrees s (hIC hs)).trans
    (eXh hI hIC α hs).symm
theorem fQn {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) (s : ℝ) :
    ay9 F T x (s, extChartAt (𝓡 n) x y) =
      2 * s ^ 2 * (F.connection (T - s ^ 2)).aF y := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  simp only [ay9, (extChartAt (𝓡 n) x).left_inv hy']
theorem mih {J : Set ℝ} (F : bY n M J) (T : ℝ)
    {α : ℝ → M} {x : M} {s : ℝ}
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    axb F T α s =
      ac9 F T x (s, extChartAt (𝓡 n) x (α s))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s) / 2 +
      ay9 F T x (s, extChartAt (𝓡 n) x (α s)) := by
  rw [a5H F T hx, fQn F T hx,
    deD hx hα]
  unfold axb
  ring
set_option maxHeartbeats 2000000 in
theorem gz0 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J) (hτ₂ : τ₂ ≤ iE)
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    a2O (abF τ₁ τ₂) V.afZ
        (aME V) (s, 0) =
      derivWithin (cA7 V) (abF τ₁ τ₂) s -
        aUN F T V.ac1 (abF τ₁ τ₂)
          D.aNZ s (atq V s) := by
  let C := abF τ₁ τ₂
  let I := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)
  let α := V.ac1
  let H := fun z : ℝ × ℝ ↦ V.wJ z.1 z.2
  let x := α s
  let e := extChartAt (𝓡 n) x
  let z := fun a : ℝ × ℝ ↦ e (H a)
  let Ω := V.awH ∩ H ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  let q := fun r ↦ deriv (fun t ↦ z (t, 0)) r
  let w := fun r ↦ deriv (fun u ↦ z (r, u)) 0
  let qv := fun u ↦ deriv (fun r ↦ z (r, u)) s
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hΩ : IsOpen Ω := V.azM.continuousOn.isOpen_inter_preimage
    V.aKW (chartAt (Qa ℝ (Fin n)) x).open_source
  have hsΩ : (s, (0 : ℝ)) ∈ Ω :=
    ⟨V.aA2 ⟨hsC, hzero⟩, mem_chart_source _ _⟩
  have hH (a : ℝ × ℝ) (ha : a ∈ Ω) :
      Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H a :=
    ((V.azM a ha.1).contMDiffAt (V.aKW.mem_nhds ha.1)).mdifferentiableAt
      (by simp)
  have hz : Ql ℝ ∞ z Ω := by
    have h := (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp
      (V.azM.mono inter_subset_left) (fun a ha ↦ by
        simpa only [extChartAt_source] using ha.2)
    apply ContMDiffOn.contDiffOn
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  obtain ⟨k, hqv, hw⟩ := gqW hΩ z hz hsΩ
  have hzd : Qx ℝ z (s, 0) :=
    ((hz (s, 0) hsΩ).contDiffAt (hΩ.mem_nhds hsΩ)).differentiableAt (by simp)
  have hzv : Qm (fun u ↦ z (s, u)) (w s) 0 :=
    ((bCn z hzd).differentiableAt).hasDerivAt
  have hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s :=
    (hH (s, 0) hsΩ).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source := mem_chart_source _ _
  have ht := eyZ ko p.nonnegative p.ordered hτ₂ hs
  have hdom : (s, e (α s)) ∈ aVU F T x := by
    refine ⟨ht, e.map_source ?_⟩
    simpa only [e, extChartAt_source] using hx
  have hG := bPA (aTO F T x) _
    (bhO F T x) hdom
  have hV := bPA (aTO F T x) _
    (cKA F jo T x) hdom
  have hsym (v v' : Qa ℝ (Fin n)) :
    ac9 F T x (s, z (s, 0)) v v' =
        ac9 F T x (s, z (s, 0)) v' v := by
    change ac9 F T x (s, extChartAt (𝓡 n) x (α s)) v v' =
      ac9 F T x (s, extChartAt (𝓡 n) x (α s)) v' v
    rw [a5H F T hx, a5H F T hx]
    exact (F.metric (T - s ^ 2)).symm _ _ _
  have z8 := j1T (fun y ↦ ac9 F T x (s, y))
    (fun y ↦ ay9 F T x (s, y)) _ _ hG hV hzv hqv hsym
  have b0m : ∀ᶠ u in 𝓝 (0 : ℝ), (s, u) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hsΩ)
  have dbQ := z8.congr_of_eventuallyEq (show
      (fun u ↦ aME V (s, u)) =ᶠ[𝓝 (0 : ℝ)] _ from by
    filter_upwards [b0m] with u hu
    exact mih F T hu.2
      ((hH (s, u) hu).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const)))
  have mij := czC isOpen_Ioo (aME V)
    (b6e jo V) hsC hzero
  have iEm := mij.unique dbQ
  change a2O C V.afZ (aME V) (s, 0) = _
    at iEm
  let E := eXi isOpen_Ioo Ioo_subset_Icc_self α D.aNZ
  have hB := mh7 F T isOpen_Ioo E hs hx hα ht hw
  have iEn (r : ℝ) (hr : (r, (0 : ℝ)) ∈ Ω) :
      oX x (w r) (α r) = atq V r :=
    deD hr.2
      ((hH (r, 0) hr).comp 0 (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  have dCw : ∀ᶠ r in 𝓝 s, (r, (0 : ℝ)) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hsΩ)
  have hB' := hB.congr_of_eventuallyEq (show cA7 V =ᶠ[𝓝 s] _ from by
    filter_upwards [dCw, isOpen_Ioo.mem_nhds hs] with r hr hrI
    rw [E.agrees r hrI, iEn r hr,
      eXh isOpen_Ioo Ioo_subset_Icc_self α hrI]
    rfl)
  have iEo := hB'.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hsC)
  have hR (W : Qc (𝓡 n) (α s)) :
      aUN F T α I E s W =
        aUN F T α C D.aNZ s W := by
    unfold aUN ajM E eXi
    rw [eXh isOpen_Ioo Ioo_subset_Icc_self α hs]
    rfl
  have aQh := f1l F jo T hx ht (w s)
  change a2O C V.afZ (aME V) (s, 0) =
    derivWithin (cA7 V) C s -
      aUN F T α C D.aNZ s (atq V s)
  change derivWithin (cA7 V) C s = _ at iEo
  rw [iEm, iEo, ← hR]
  unfold aUN cJL
  rw [← iEn s hsΩ, ← aQh]
  dsimp only [q, w, qv, α, z, H, e, I, aqx.ac1, Function.comp_def]
  ring
end PoincareMT.acL
end
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (qbN j1j qax qbO)
end PoincareMT.acL
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (cKB qbP qbQ qbR)
end PoincareMT.acL
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [Qt M] [Qk M] [Qo M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem gMB
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b τ : ℝ} (hb : 0 < b) (hbmax : b < iE) (hτ : 0 < τ) (hτb : τ ≤ b)
    (heq : bjB F T p b = bFY n) :
    bjB F T p τ = bFY n := by
  apply le_antisymm
    (qcZ hL akk G hmax hT ko acn
      hτ (hτb.trans_lt hbmax))
  rw [← heq]
  exact qc0 hL akk G hmax hT ko acn
    ⟨hτ, hτb.trans_lt hbmax⟩ ⟨hb, hbmax⟩ hτb
theorem qc4
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE)
    (heq : bjB F T p τ = bFY n) :
    bUr G τ =ᵐ[volume]
      (fun x : Qa ℝ (Fin n) ↦ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2)) := by
  apply (integral_eq_iff_of_ae_le
    (f1T hL akk G hmax hT ko acn hτ aaJ)
    (gAu n)
    (ae_of_all _ (j2I hL akk G hmax hT
      ko acn τ))).mp
  rw [← iFd hL akk G hmax hT ko
    acn hτ aaJ, ijw, heq]
omit [T3Space M] [Qt M] [Qk M] [Qo M] in
theorem qc6
    (G : alj F T iE p) {τ : ℝ}
    (heq : bUr G τ =ᵐ[volume]
      (fun x : Qa ℝ (Fin n) ↦ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2))) :
    ∀ᵐ x, x ∈ (aym G τ).source := by
  classical
  filter_upwards [heq] with x hx
  by_contra hmem
  have hz : bUr G τ x = 0 := indicator_of_notMem hmem _
  exact (j2H n x).ne' (hz ▸ hx).symm
omit [T3Space M] [Qt M] [Qk M] [Qo M] in
theorem qc5
    (G : alj F T iE p) {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE)
    (heq : bUr G τ =ᵐ[volume]
      (fun x : Qa ℝ (Fin n) ↦ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2))) :
    bQo G τ =
      (fun x : Qa ℝ (Fin n) ↦ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2)) := by
  have hmem := qc6 G heq
  have hg : Continuous (fun x : Qa ℝ (Fin n) ↦
      (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2)) := by fun_prop
  apply Measure.eq_of_ae_eq (μ := volume) ?_
    (mjF G hτ aaJ) hg
  filter_upwards [heq, hmem] with x hx hxs
  simpa only [bUr, indicator_of_mem hxs] using hx
theorem mj5
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ < iE)
    (heq : bjB F T p τ = bFY n) :
    bQo G τ =
      (fun x : Qa ℝ (Fin n) ↦ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2)) :=
  qc5 G hτ aaJ
    (qc4 hL akk G hmax hT
      ko acn hτ aaJ heq)
omit [T3Space M] [Qt M] [Qk M] [Qo M] in
theorem y0u
    (G : alj F T iE p) {τ : ℝ} (hτ : 0 < τ)
    (heq : bQo G τ =
      (fun x : Qa ℝ (Fin n) ↦ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2)))
    (x : Qa ℝ (Fin n)) : 0 < deI G τ x := by
  have hw : 0 < bQo G τ x := by
    rw [heq]
    exact j2H n x
  exact pos_of_mul_pos_right hw
    (mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _)).le
end PoincareMT.abG
end
section
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1600000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Q" => E →L[ℝ] ℝ
local notation "T" => E →L[ℝ] Q
local instance : Qh Q := inferInstance
local instance : Qs ℝ Q := inferInstance
local instance : Qh T := inferInstance
local instance : Qs ℝ T := inferInstance
local instance : Qh (E →L[ℝ] T) := inferInstance
local instance : Qs ℝ (E →L[ℝ] T) := inferInstance
local instance : Qh (Q →L[ℝ] T) := inferInstance
local instance : Qs ℝ (Q →L[ℝ] T) := inferInstance
def f2i (J : T × (E →L[ℝ] T)) : Q →L[ℝ] T :=
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  let K := (2⁻¹ : ℝ) • (J.2 + (flipL.comp J.2).flip - flipL.comp J.2.flip)
  let Γ := (ContinuousLinearMap.compL ℝ E Q E J.1.inverse).comp K
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) Q).flip Γ).comp
    (ContinuousLinearMap.compL ℝ E E ℝ)
theorem zfP
    (B : E → T) (x : E) (a : Q) (v w : E) :
    f2i (B x, fderiv ℝ B x) a v w =
      a (abq.aaZ B x v w) := by
  rfl
theorem qiH :
    Ql ℝ ∞ (f2i (n := n))
      {J : T × (E →L[ℝ] T) | J.1.IsInvertible} := by
  intro J hJ
  apply ContDiffAt.contDiffWithinAt
  have hi : ContDiffAt ℝ ∞ (fun K : T × (E →L[ℝ] T) => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  have hf : Qp ℝ ∞ (fun A : T => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  have hf' : Qp ℝ ∞ (fun A : E →L[ℝ] T => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E Q).contDiff
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  let K := fun J : T × (E →L[ℝ] T) =>
    (2⁻¹ : ℝ) • (J.2 + (flipL.comp J.2).flip - flipL.comp J.2.flip)
  have hK : ContDiffAt ℝ ∞ K J := by
    exact ((contDiffAt_snd.add
      (hf'.contDiffAt.comp J (contDiffAt_const.clm_comp contDiffAt_snd))).sub
        (contDiffAt_const.clm_comp (hf'.contDiffAt.comp J contDiffAt_snd))).const_smul _
  have hc := (ContinuousLinearMap.compL ℝ E Q E).contDiff.contDiffAt.comp J hi
  have hΓ := hc.clm_comp hK
  exact (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) Q).flip).contDiff.contDiffAt.comp J hΓ).clm_comp
    contDiffAt_const
open Poincare.Analysis.Calculus
theorem zfQ
    {Ω : Set E} (hΩ : IsOpen Ω) {B : ℕ → E → T} {B₀ : E → T}
    (hs : a2s Ω B) (hB₀ : Ql ℝ ∞ B₀ Ω)
    (hi : ∀ x ∈ Ω, (B₀ x).IsInvertible)
    (nQ : ∀ m K, Qq K → K ⊆ Ω → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (B k)) (iteratedFDeriv ℝ m B₀) atTop K) :
    a2s Ω
      (fun k x => f2i (B k x, fderiv ℝ (B k) x)) ∧
    ax4 Ω
      (fun k x => f2i (B k x, fderiv ℝ (B k) x)) := by
  have hb := eaI hΩ hB₀ nQ
  have hpair := hs.prodMk hs.fderiv
  have zfR := hb.prodMk hb.fderiv hs hs.fderiv
  have djI : Ql ℝ ∞ (fun x => (B₀ x, fderiv ℝ B₀ x)) Ω :=
    hB₀.prodMk (hB₀.fderiv_of_isOpen hΩ (by simp))
  have qiI (K : Set E) (hK : Qq K) (hKΩ : K ⊆ Ω) :
      TendstoUniformlyOn (fun k x => (B k x, fderiv ℝ (B k) x))
        (fun x => (B₀ x, fderiv ℝ B₀ x)) atTop K := by
    have hv := qiA (nQ 0 K hK hKΩ)
    have hd := qiA
      (dj5 0 (nQ 1 K hK hKΩ))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv ε hε,
      Metric.tendstoUniformlyOn_iff.mp hd ε hε] with k hkv hkd x hx
    rw [Prod.dist_eq]
    exact max_lt (hkv x hx) (hkd x hx)
  have hU : IsOpen {J : T × (E →L[ℝ] T) | J.1.IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage continuous_fst
  have hmap : MapsTo (fun x => (B₀ x, fderiv ℝ B₀ x)) Ω
      {J : T × (E →L[ℝ] T) | J.1.IsInvertible} := fun _ hx => hi _ hx
  constructor
  · exact a2s.ev6
      (f := fun k x => (B k x, fderiv ℝ (B k) x))
      (f₀ := fun x => (B₀ x, fderiv ℝ B₀ x))
      (g := f2i (n := n))
      hpair djI.continuousOn hU (qiH (n := n))
      hmap qiI
  · exact ax4.ev6
      (f := fun k x => (B k x, fderiv ℝ (B k) x))
      (f₀ := fun x => (B₀ x, fderiv ℝ B₀ x))
      (g := f2i (n := n))
      zfR hpair djI.continuousOn hU (qiH (n := n))
      hmap qiI
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.je
theorem xx3
    {K : agd} (p : afC K)
    (Q : cbO.{u} p)
    (hno : ¬ Nonempty (bMu p Q))
    {r delta : ℝ} (hr : 0 < r) (akr : r ≤ p.r (Fin.last p.i))
    (hdelta : 0 < delta) (aix : delta ≤ Q.cutoff r) :
    ∃ (F : kW.{u}) (O : adG F),
      bMw p O ∧ apF p F O ∧
      ayj F ∧ ai7 F ∧
      aIo F (abg O) ∧
      aJk p F O r delta ∧
      (∀ t ∈ abg O ∩
        Ico (wO (p.i - 1)) O.H, F.parameters.delta t ≤ delta) ∧
      ¬ apl F (abg O) r := by
  classical
  by_contra hnone
  apply hno
  refine ⟨{
    nO := r
    bo1 := delta
    r_pos := hr
    evT := akr
    avI := hdelta
    jTT := aix
    canonical := ?_ }⟩
  intro F O hnext old admissible amQ policy scales overlap
  by_contra hbad
  exact hnone ⟨F, O, hnext, old, admissible, amQ, policy, scales, overlap, hbad⟩
theorem ivg {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < r / ((n : ℝ) + 1) ∧ r / ((n : ℝ) + 1) ≤ r := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨div_pos hr hn, (div_le_iff₀ hn).mpr ?_⟩
  nlinarith only [Nat.cast_nonneg (α := ℝ) n, hr]
theorem xx4 (r : ℝ) :
    Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [mul_one_div, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
theorem xx5 {r : ℝ} (hr : 0 < r)
    {Q : ℕ → ℝ} (hQ : ∀ n : ℕ, (r / ((n : ℝ) + 1))⁻¹ ^ 2 ≤ Q n) :
    Tendsto Q atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdiv : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r) atTop atTop :=
    hn.atTop_div_const hr
  have aek := (tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0)).comp hdiv
  apply tendsto_atTop_mono _ aek
  intro n
  simpa only [inv_div, Function.comp_apply] using hQ n
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aKp
section ibw
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem xn7 (D : aO g)
    (hD : D.adt) (x : M)
    (hR : 0 < D.aF x)
    (hS : D.z6 x ≤ D.aF x ^ 2) :
    g.inner x (D.gradient D.aF x) (D.gradient D.z6 x) ≤
      D.aF x *
        ((∑ k, ∑ i, ∑ j, (D.j7 D.v9 x
          ![g.orthonormalBasis x k, g.orthonormalBasis x i, g.orthonormalBasis x j]) ^ 2) +
          g.inner x (D.gradient D.aF x) (D.gradient D.aF x)) := by
  let R := D.aF x
  let S := D.z6 x
  let A := ∑ k, ∑ i, ∑ j, (D.j7 D.v9 x
    ![g.orthonormalBasis x k, g.orthonormalBasis x i, g.orthonormalBasis x j]) ^ 2
  let v := D.gradient D.aF x
  let w := D.gradient D.z6 x
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : g.aHk D.v9 D.v9 = D.z6 := by
    funext y
    simp only [RiemannianMetric.aHk, aO.z6,
      aO.v9, Matrix.cons_val_zero, Matrix.cons_val_one, pow_two]
  have hK := D.jkz hD.2.1 x
  dsimp only at hK
  rw [hpair] at hK
  have hK' : g.inner x w w ≤ 4 * S * A := by
    simpa only [RiemannianMetric.aZr, ← pow_two] using hK
  have hSA := mul_le_mul_of_nonneg_right hS hA
  have hsq : 0 ≤ g.inner x (w - (2 * R) • v) (w - (2 * R) • v) := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change 0 ≤ inner ℝ (w - (2 * R) • v) (w - (2 * R) • v)
    exact real_inner_self_nonneg
  have hid : g.inner x (w - (2 * R) • v) (w - (2 * R) • v) =
      g.inner x w w - 4 * R * g.inner x v w + 4 * R ^ 2 * g.inner x v v := by
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x w v]
    ring
  rw [hid] at hsq
  have hmul : (4 * R) * (g.inner x v w - R * (A + g.inner x v v)) ≤ 0 := by
    change S * A ≤ R ^ 2 * A at hSA
    nlinarith only [hK', hSA, hsq]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul (mul_pos (by norm_num) hR))
end ibw
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
theorem jSW (D : aO g)
    (hD : D.adt) (x : M)
    (m5 : ∀ v : Qc (𝓡 3) x, g.inner x v v = 1 → 0 ≤ D.e4 x v v) :
    D.aF x ^ 2 / 3 ≤ D.z6 x ∧
      D.z6 x ≤ D.aF x ^ 2 := by
  obtain ⟨a, b, c, hab, hbc, hc, hscalar, hnorm, _⟩ :=
    lV0 D hD x (delta := 0) (by simpa using m5)
  have hc0 : 0 ≤ c := by simpa using hc
  have hb0 : 0 ≤ b := hc0.trans hbc
  have ha0 : 0 ≤ a := hb0.trans hab
  rw [hscalar, hnorm]
  constructor
  · exact sub_nonneg.mp (Poincare.cJQ.fmP a b c)
  · nlinarith only [mul_nonneg ha0 hb0, mul_nonneg ha0 hc0, mul_nonneg hb0 hc0]
theorem xoa (D : aO g)
    (hD : D.adt) (x : M) (hR : 0 < D.aF x)
    (m5 : ∀ v : Qc (𝓡 3) x, g.inner x v v = 1 → 0 ≤ D.e4 x v v) :
    4 * (∑ i, ∑ j, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
      (∑ a, ∑ c, D.jW x (g.orthonormalBasis x i)
        (g.orthonormalBasis x a) (g.orthonormalBasis x j) (g.orthonormalBasis x c) *
        D.e4 x (g.orthonormalBasis x a) (g.orthonormalBasis x c))) -
      (4 / 3) * D.aF x * D.z6 x ≤
        4 * D.aF x * (D.z6 x - D.aF x ^ 2 / 3) := by
  have hnorm := jSW D hD x m5
  have hP := pEU D hD x (delta := 0) (epsilon := 0)
    (by norm_num) hR (by simpa using m5) (by norm_num)
  simp only [zero_mul, zero_sub, neg_nonpos] at hP
  have hprod := mul_le_mul_of_nonneg_right hnorm.2 (sub_nonneg.mpr hnorm.1)
  apply (mul_le_mul_iff_right₀ hR).mp
  nlinarith only [hP, hprod]
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.je
noncomputable def cTm (V : aew.{u}) :
    ℝ≥0∞ := sSup (fXm V)
theorem xtJ (V : aew.{u}) :
    cTm V ∈ fXm V := by
  intro T hT hTH
  obtain ⟨H, hH, xtK⟩ := lt_sSup_iff.mp hTH
  exact hH T hT xtK
theorem xtL
    {V : aew.{u}} {delta : ℝ} (hdelta : 0 < delta)
    (abC : cu5 V delta) :
    0 < cTm V := by
  have hmem : ENNReal.ofReal delta ∈ fXm V := by
    intro T _hT hTd
    exact lW5 abC
      ((ENNReal.ofReal_lt_ofReal_iff hdelta).mp hTd).le
  exact (ENNReal.ofReal_pos.mpr hdelta).trans_le (le_sSup hmem)
theorem xtM
    {V : aew.{u}} (hdec : fmS V)
    {sigma : ℕ → ℕ} (oO : StrictMono sigma) :
    cTm (bJA V sigma oO) =
      cTm V := by
  unfold cTm
  rw [pGT hdec oO]
theorem xqV
    (V : aew.{u}) {delta : ℝ} (hdelta : 0 < delta)
    (abC : cu5 V delta)
    (hcompact : bT0 V)
    (z9 : ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal (v / (Real.sqrt (V.scale k)) ^ 3) ≤
        m7 ((V.flow k).metric (V.base k).1) (V.aj2 k rho)) :
    ddw V (cTm V) := {
  cSP := xtL hdelta abC
  bXL := hcompact
  lW6 := z9
  cylinders := xtJ V }
theorem xqW
    {V : aew.{u}} (hdec : fmS V)
    {sigma : ℕ → ℕ} (oO : StrictMono sigma) {H : ℝ≥0∞}
    (C : ddw (bJA V sigma oO) H) :
    H ≤ cTm V := by
  have hmem : H ∈ fXm
      (bJA V sigma oO) := C.cylinders
  rw [pGT hdec oO] at hmem
  exact le_sSup hmem
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem ywU : d7E.{u} := by
  constructor
  intro P G39
  obtain ⟨epsilon, hepsilon, _⟩ := G39.comparison
  refine ⟨epsilon, hepsilon, ?_⟩
  intro g₀ D _ K _
  refine ⟨{ transport := ?_ }⟩
  intro T hT _ input hdelta hh
  let Q := Classical.choice
    (K.comparison T hT input.todVw hdelta hh)
  exact ⟨⟨au6.Transport.ywL P Q
    (au6.Transport.yvt Q), rfl⟩⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
universe u
namespace PoincareMT.bPT
noncomputable def flow (F : kW.{u}) {a : ℝ}
    (ha : a ∈ F.vO) [IsEmpty (F.slice a).carrier] : kW.{u} where
  n5 := F.n5
  aj5 := F.aj5
  parameters := F.parameters
  vO := Ici 0
  aJc := ordConnected_Ici
  ao7 := Subset.rfl
  zero_mem := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  slice := slice F a
  metric := metric F a
  connection := connection F a
  aLV := fun t ht => F.aLV _ (jM9 F a ha ht)
  cJs := fun t ht =>
    F.cJs _ (jM9 F a ha ht)
  daV := by
    have ha0 : 0 ≤ a := F.ao7 ha
    simpa only [slice, min_eq_left ha0] using F.daV
  cJt := by
    have ha0 : 0 ≤ a := F.ao7 ha
    change ∀ x : (F.slice (min 0 a)).carrier,
      (F.connection (min 0 a)).iQ x ≤ 1 ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 →
          ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
            m7 (F.metric (min 0 a)) ((F.metric (min 0 a)).ball x r)
    rw [min_eq_left ha0]
    exact F.cJt
  lG := F.lG
  aiI := fun _ ht => F.ao7 (F.aiI ht)
  cAv := F.cAv
  eTc := fun _ _ =>
    ⟨1, by norm_num, (F.pmY ha).subset inter_subset_left⟩
  am3 := bAT F ha
  clT := wBT F ha
  event := event F ha
  aPe := bTM F ha
  cH5 := cH5 F ha
  eTd := eTd F ha
  cSO := fun p q hp hstart hpq _ hfree _ j6 =>
    maximality F ha p q hp hstart hpq hfree j6
  bMs := fun s t hs _ hst he => lJP F a ha hs hst he
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
@[simp] theorem ae7o : (flow F ha).vO = Ici 0 := rfl
@[simp] theorem ae7p : (flow F ha).parameters = F.parameters := rfl
@[simp] theorem ae7q : (flow F ha).lG = F.lG := rfl
theorem lJQ {t : ℝ} (ht : a ≤ t) : IsEmpty ((flow F ha).slice t).carrier :=
  jNa F a ht
theorem pmX : (flow F ha).lG.Finite :=
  F.pmY ha
end PoincareMT.bPT
end
section
universe u
namespace PoincareMT
namespace byd
variable {K : agd} (S : byd K)
noncomputable def parameters (delta : ℝ → ℝ)
    (hmono : AntitoneOn delta (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < delta t) : aEX where
  epsilon := S.setup.epsilon
  C := S.setup.C
  epsilon_pos := S.setup.epsilon_pos
  a3g := S.setup.a3g.trans (min_le_left _ _)
  C_pos := S.setup.C_pos
  r := fun t => S.r (auj.bJl t)
  delta := delta
  h := fun t => S.setup.selector.h (delta t * S.r (auj.bJl t)) (delta t)
  kappa := fun t => S.kappa (auj.bJl t)
  r_pos := fun t _ => S.r_pos _
  avI := hpos
  h_pos := fun t ht => S.setup.selector.h_pos _ _
    (mul_pos (hpos t ht) (S.r_pos _)) (hpos t ht)
  aqS := fun t _ => S.aqS _
  che := fun _ _ _ _ hst => S.che (auj.lJ4 hst)
  fT2 := hmono
  jMW := by
    intro s hs t ht hst
    have hd := hmono hs ht hst
    have hr := S.che (auj.lJ4 hst)
    have hprod := mul_le_mul hd hr (S.r_pos _).le (hpos s hs).le
    exact (S.setup.selector.fT4 _ (mul_pos (hpos t ht) (S.r_pos _)).le
      (hpos t ht).le (hpos s hs).le hd).trans
      (S.setup.selector.fT5 _ (hpos s hs).le
        (mul_pos (hpos t ht) (S.r_pos _)).le
        (mul_pos (hpos s hs) (S.r_pos _)).le hprod)
  c2n := fun _ _ _ _ hst =>
    S.c2n (auj.lJ4 hst)
  bd5 := fun t _ => S.bd5 _
  h_le := by
    intro t ht
    simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      S.setup.selector.h_le (delta t * S.r (auj.bJl t)) (delta t)
        (mul_pos (hpos t ht) (S.r_pos _)) (hpos t ht)
variable (delta : ℝ → ℝ) (hmono : AntitoneOn delta (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < delta t)
@[simp] theorem ae7A :
    (S.parameters delta hmono hpos).epsilon = S.setup.epsilon := rfl
@[simp] theorem ae7B : (S.parameters delta hmono hpos).C = S.setup.C := rfl
@[simp] theorem ae7C : (S.parameters delta hmono hpos).delta = delta := rfl
theorem lJ5 {t : ℝ} {j : ℕ} (ht : t ∈ auk j) :
    (S.parameters delta hmono hpos).r t = S.r j := by
  change S.r (auj.bJl t) = S.r j
  rw [auj.pm7 ht]
theorem lJ6 {t : ℝ} {j : ℕ} (ht : t ∈ auk j) :
    (S.parameters delta hmono hpos).kappa t = S.kappa j := by
  change S.kappa (auj.bJl t) = S.kappa j
  rw [auj.pm7 ht]
@[simp] theorem ae7D :
    (S.parameters delta hmono hpos).r 0 = S.setup.epsilon := by
  change S.r (auj.bJl 0) = S.setup.epsilon
  rw [auj.wCh, S.r_zero]
end byd
namespace auj
end auj
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure btn : Prop where
  m11 : dQ5.{u} 3
  m12 : aaM.{u} 3
  m13 : avd.{u} 3
  m31 : eVw.{u}
  m32 : fnM.{u}
  m33 : l6I.{u}
  m36 : eOx.{u}
  m43 : gwV.{u}
structure ff3 : Prop where
  l86 : btn.{u} →
    ∀ S : afB.{u},
    bfZ S →
    ∀ N : aKm.{u} S,
      ∀ C : a0R S N,
        Nonempty (lKz S N C)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem l9W
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain)
    (hfinite : btD G T 0 tau x
      (aL4 E tau kB.le q0 Z).val) :
    aMx G T 0 tau x (aL4 E tau kB.le q0 Z).val ≤
      E.action Z (Real.sqrt tau) := by
  have cyb : btD G T 0 ((Real.sqrt tau) ^ 2) x
      (E.gamma Z (Real.sqrt tau)) := by
    rw [Real.sq_sqrt kB.le, ← c3l E kB.le q0 hZ]
    exact hfinite
  have h := k6.fP0 cyb
    (E.path Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB))
  rw [← E.bPp Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB),
    Real.sq_sqrt kB.le, ← c3l E kB.le q0 hZ] at h
  exact h
theorem l9V
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain)
    (hmin : ajV (E.path Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB))) :
    E.action Z (Real.sqrt tau) =
      aMx G T 0 tau x (aL4 E tau kB.le q0 Z).val := by
  have h := E.ltN Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB) hmin
  rwa [Real.sq_sqrt kB.le, ← c3l E kB.le q0 hZ] at h
theorem ymY
    (LG : bmH G)
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {A : Set (G.slices (T - tau)).Point} (hA : IsOpen A)
    (cek : ∀ q ∈ A, ∃ p : zH G T 0 tau x q.val,
      ajV p)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain)
    (hcenter : aL4 E tau kB.le q0 Z ∈ A)
    (hmin : ajV (E.path Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)))
    (uj : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q : (G.slices (T - tau)).Point => aMx G T 0 tau x q.val)
      (aL4 E tau kB.le q0 Z)) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨metric⟩
    mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ))
      (fun W => E.action W (Real.sqrt tau)) Z =
      (mfderiv (𝓡 n) (𝓘(ℝ, ℝ))
        (fun q : (G.slices (T - tau)).Point => aMx G T 0 tau x q.val)
        (aL4 E tau kB.le q0 Z)).comp
          (mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n)
            (aL4 E tau kB.le q0) Z) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let f := aL4 E tau kB.le q0
  let L := fun q : (G.slices (T - tau)).Point => aMx G T 0 tau x q.val
  have hf := (eyp E kB.le q0 hZ).mdifferentiableAt (by simp)
  have ha := (LG.exponential.dRW T x E).2 Z (Real.sqrt tau) hZ
    (Real.sqrt_pos.mpr kB) |>.1
  have etq := uj.comp Z hf
  have heq : E.action Z (Real.sqrt tau) = L (f Z) :=
    l9V E kB q0 hZ hmin
  have hlocal : IsLocalMin
      (fun W => E.action W (Real.sqrt tau) - L (f W)) Z := by
    filter_upwards [(gKm E (Real.sqrt tau)).mem_nhds hZ,
      hf.continuousAt.preimage_mem_nhds (hA.mem_nhds hcenter)] with W hW hWA
    change E.action Z (Real.sqrt tau) - L (f Z) ≤ _
    rw [heq, sub_self]
    obtain ⟨p, hp⟩ := cek (f W) hWA
    exact sub_nonneg.mpr (l9W E kB q0 hW
      (k6.gzB p hp))
  have hzero := hlocal.hasFDerivAt_eq_zero
    (ha.hasMFDerivAt.hasFDerivAt.sub etq.hasMFDerivAt.hasFDerivAt)
  exact (sub_eq_zero.mp hzero).trans (mfderiv_comp Z uj hf)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem ynh
    (E : acB G T x) (kB : 0 ≤ tau)
    (q0 : (G.slices (T - tau)).Point) :
    m7 (G.slices (T - tau)).abN
      (aL4 E tau kB q0 ''
        {Z | ∃ hZ : (Z, Real.sqrt tau) ∈ E.domain,
          ¬ Function.Bijective (E.differential Z (Real.sqrt tau) hZ)}) = 0 := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qh (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : Qw ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let e : Qa ℝ (Fin n) ≃L[ℝ] G.Horizontal x :=
    (G.slices T).aoE ⟨x, E.a0H⟩
  let f := aL4 E tau kB q0
  let D : Set (Qa ℝ (Fin n)) :=
    {v | (e v, Real.sqrt tau) ∈ E.domain}
  have hf (v : Qa ℝ (Fin n)) (hv : v ∈ D) :
      Qi (𝓘(ℝ, G.Horizontal x)) (𝓡 n) f (e v) :=
    (eyp E kB q0 hv).mdifferentiableAt (by simp)
  have hcomp (v : Qa ℝ (Fin n)) (hv : v ∈ D) :
      Qi (𝓡 n) (𝓡 n) (f ∘ e) v :=
    (hf v hv).comp v e.mdifferentiableAt
  have aag := yni (G.slices (T - tau)).abN D hcomp
  apply measure_mono_null _ aag
  rintro q ⟨Z, ⟨hZ, aFj⟩, rfl⟩
  have hv : e.symm Z ∈ D := by simpa only [D, mem_ofPred_eq, e.apply_symm_apply] using hZ
  refine ⟨e.symm Z, ⟨hv, ?_⟩, by simp only [Function.comp_apply, e.apply_symm_apply, f]⟩
  intro hbij
  apply aFj
  apply (jYK E kB q0 hZ).mp
  have hchain := mfderiv_comp (e.symm Z) (hf (e.symm Z) hv) e.mdifferentiableAt
  rw [ContinuousLinearEquiv.mfderiv_eq, e.apply_symm_apply] at hchain
  rw [hchain] at hbij
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp hbij
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem l9n
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : 0 < s) (hZ : (Z, s) ∈ E.domain)
    (htime : T - s ^ 2 ∈ interior I.domain) :
    ∃ b : ℝ, s < b ∧ (Z, b) ∈ E.domain := by
  obtain ⟨U, hU, hZU, hUD⟩ := E.d8W (Z, s) hZ
  have jqG : {r : ℝ | (Z, r) ∈ U} ∈ 𝓝 s :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hZU)
  have aar : {r : ℝ | T - r ^ 2 ∈ interior I.domain} ∈ 𝓝 s :=
    (continuous_const.sub (continuous_id.pow 2)).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds htime)
  have cIb : {r : ℝ | (Z, r) ∈ E.domain} ∈ 𝓝 s := by
    filter_upwards [jqG, Ioi_mem_nhds hs, aar] with r hrU hrpos hrtime
    exact hUD ⟨hrU, hrpos.le, interior_subset hrtime⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp cIb
  refine ⟨s + r / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
  linarith
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M09
export PoincareMT.xT (fiE)
end PoincareMT.M09
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem ym3
    (E : acB G T x) (kB : 0 ≤ tau)
    (q0 : (G.slices (T - tau)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain)
    (hbij : Function.Bijective (E.differential Z (Real.sqrt tau) hZ)) :
    ∃ e : Qf (G.Horizontal x) (G.slices (T - tau)).Point,
      Z ∈ e.source ∧
      (∀ W ∈ e.source, (W, Real.sqrt tau) ∈ E.domain) ∧
      EqOn e (aL4 E tau kB q0) e.source := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qh (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : Qw ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) G.Horizontal x
  let : T2Space (G.Horizontal x) :=
    FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
  let D := {W : G.Horizontal x | (W, Real.sqrt tau) ∈ E.domain}
  have hsm : Qe (𝓘(ℝ, G.Horizontal x)) (𝓡 n) ∞
      (aL4 E tau kB q0) D := fun W hW =>
    (eyp E kB q0 hW).contMDiffWithinAt
  obtain ⟨e, hZe, heD, hef, _, _⟩ := M09.fiE
    (aL4 E tau kB q0) D (gKm E _) hsm Z hZ
    ((jYK E kB q0 hZ).mpr hbij)
  exact ⟨e, hZe, fun _ hW => heD hW, hef⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem ymS
    (E : acB G T x) (kB : 0 ≤ tau)
    (q0 : (G.slices (T - tau)).Point)
    {B U : Set (G.Horizontal x)} (hB : Qq B)
    (hBD : ∀ Z ∈ B, (Z, Real.sqrt tau) ∈ E.domain)
    (hU : IsOpen U) {Z0 : G.Horizontal x} (hZU : Z0 ∈ U)
    (aiS : ∀ Z ∈ B,
      aL4 E tau kB q0 Z = aL4 E tau kB q0 Z0 → Z = Z0) :
    ∃ V : Set (G.slices (T - tau)).Point, IsOpen V ∧
      aL4 E tau kB q0 Z0 ∈ V ∧
      ∀ Z ∈ B, aL4 E tau kB q0 Z ∈ V → Z ∈ U := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qh (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : Qw ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨metric⟩
  let f := aL4 E tau kB q0
  have hf : Qr f B := fun Z hZ =>
    (eyp E kB q0 (hBD Z hZ)).continuousAt.continuousWithinAt
  have hclosed : IsClosed (f '' (B \ U)) :=
    ((hB.diff hU).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  refine ⟨(f '' (B \ U))ᶜ, hclosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨Z, hZ, heq⟩
    exact hZ.2 (aiS Z hZ.1 heq ▸ hZU)
  · intro Z hZ hV
    by_contra hnot
    exact hV ⟨Z, ⟨hZ, hnot⟩, rfl⟩
theorem ymT
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {A : Set (G.slices (T - tau)).Point} (hA : IsOpen A)
    {B : Set (G.Horizontal x)} (hB : Qq B)
    (hBD : ∀ Z ∈ B, (Z, Real.sqrt tau) ∈ E.domain)
    (hmin : ∀ q ∈ A, ∃ p : zH G T 0 tau x q.val,
      ajV p)
    (w7 : ∀ q ∈ A, ∀ p : zH G T 0 tau x q.val,
      ajV p → ∃ Z ∈ B,
        EqOn p.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 tau) ∧
        aL4 E tau kB.le q0 Z = q)
    {Z0 : G.Horizontal x} (hZ0 : (Z0, Real.sqrt tau) ∈ E.domain)
    (hcenter : aL4 E tau kB.le q0 Z0 ∈ A)
    (aiS : ∀ Z ∈ B,
      aL4 E tau kB.le q0 Z = aL4 E tau kB.le q0 Z0 →
        Z = Z0)
    (hbij : Function.Bijective (E.differential Z0 (Real.sqrt tau) hZ0))
    (e : Qf (G.Horizontal x) (G.slices (T - tau)).Point)
    (hZe : Z0 ∈ e.source)
    (heD : ∀ Z ∈ e.source, (Z, Real.sqrt tau) ∈ E.domain)
    (hef : EqOn e (aL4 E tau kB.le q0) e.source) :
    c1m G T tau x E Z0 := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qh (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : Qw ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨metric⟩
  let f := aL4 E tau kB.le q0
  obtain ⟨V, hV, hZV, hlocal⟩ := ymS
    E kB.le q0 hB hBD e.open_source hZe aiS
  let U := e.source ∩ f ⁻¹' (A ∩ V)
  have hf : Qr f e.source := fun Z hZ =>
    (eyp E kB.le q0 (heD Z hZ)).continuousAt.continuousWithinAt
  have hU : IsOpen U := hf.isOpen_inter_preimage e.open_source (hA.inter hV)
  refine ⟨hZ0, hbij, U, hU, ⟨hZe, hcenter, hZV⟩, ?_⟩
  intro W hW
  have hWD : (W, Real.sqrt tau) ∈ E.domain := heD W hW.1
  have l9T (p : zH G T 0 tau x (f W).val)
      (hp : ajV p) :
      EqOn p.curve (fun s => E.gamma W (Real.sqrt s)) (Icc 0 tau) := by
    obtain ⟨Z, hZB, htrace, ao4⟩ := w7 (f W) hW.2.1 p hp
    have pZV : Z ∈ e.source := hlocal Z hZB (ao4 ▸ hW.2.2)
    have hZW : Z = W := e.injOn pZV hW.1
      ((hef pZV).trans (ao4.trans (hef hW.1).symm))
    simpa only [hZW] using htrace
  obtain ⟨p, hp⟩ := hmin (f W) hW.2.1
  have abf : ∃ p : zH G T 0 tau x (f W).val,
      EqOn p.curve (fun s => E.gamma W (Real.sqrt s)) (Icc 0 tau) ∧
      ajV p ∧
      ∀ q : zH G T 0 tau x (f W).val,
        ajV q → EqOn q.curve p.curve (Icc 0 tau) := by
    refine ⟨p, l9T p hp, hp, ?_⟩
    intro q hq s hs
    exact (l9T q hq hs).trans (l9T p hp hs).symm
  refine ⟨hWD, ?_⟩
  rw [← c3l E kB.le q0 hWD]
  exact abf
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M45
theorem yrv
    (h31 : eVw.{u})
    (h32 : fnM.{u})
    (A : aKf.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ anJ * l8 ≤ A.l8 ∧
      2 * l8 ≤ 1 / 200 ∧
      (∀ {M : Type u} [Qb M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qk M] [Qo M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ},
        ∀ H : zX F T M,
          H.epsilon ≤ l8 → Nonempty (bjx H)) ∧
      (∀ epsilon C a1Z : ℝ,
        0 < epsilon → epsilon ≤ l8 → 0 < C → 0 < a1Z →
        Nonempty (c2Z.{u} epsilon C a1Z)) := by
  obtain ⟨l8, hpos, hA, abE, l2J⟩ :=
    yrg h31 h32 A
  have htwo : 2 * l8 ≤ anJ * l8 :=
    mul_le_mul_of_nonneg_right gIN hpos.le
  exact ⟨l8, hpos, hA, htwo.trans (hA.trans A.b2j),
    abE, l2J⟩
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
abbrev aoH (g₀ : k5) : ℝ :=
  g₀.s9.radius + 4
noncomputable abbrev apN (g₀ : k5) (epsilon : ℝ) : ℝ :=
  aoH g₀ + epsilon⁻¹
theorem eb5 (g₀ : k5) : 0 < aoH g₀ := by
  linarith [g₀.s9.radius_pos]
theorem cCd (g₀ : k5) (N : d9 g) :
    0 < apN g₀ N.epsilon :=
  add_pos (eb5 g₀) (inv_pos.mpr N.epsilon_pos)
noncomputable instance afdA (g₀ : k5)
    (N : d9 g) :
    Nonempty (azR.{u} g₀ (apN g₀ N.epsilon)) :=
  ⟨chF g₀ (cCd g₀ N)⟩
theorem dUx (g₀ : k5) (S : ℝ)
    (z : amy) (hz : z.2 < S) :
    bf4 g₀ S z = blg g₀ (z.1, S - z.2) :=
  pCr g₀ S _ hz
theorem xhK (g₀ : k5) (S : ℝ)
    (x : cZ) :
    bf4 g₀ S
      ((bcG g₀ x).1, S - (bcG g₀ x).2) = x := by
  have hR : 0 ≤ acJ g₀ ‖x‖ := by
    simpa only [aXq] using
      (aRr g₀).monotone (norm_nonneg x)
  have heq : bf4 g₀ S
      ((bcG g₀ x).1, S - (bcG g₀ x).2) =
      blg g₀ (bcG g₀ x) := by
    simp only [bf4, eUF, blg,
      bcG, sub_sub_cancel, max_eq_left hR]
  rw [heq]
  by_cases hx : x = 0
  · subst x
    simp [blg, bcG, aXq,
      pCp]
  · exact pCv g₀ x hx
noncomputable def aC9 (g₀ : k5) (N : d9 g) :
    M → azR.{u} g₀ (apN g₀ N.epsilon) :=
  fun x => bcF g₀ (apN g₀ N.epsilon)
    (bf4 g₀ (aoH g₀) (N.dD x))
noncomputable def aHX (g₀ : k5) (N : d9 g) :
    azR.{u} g₀ (apN g₀ N.epsilon) → M :=
  fun y => N.cO
    ((bcG g₀
      (asw g₀ (apN g₀ N.epsilon) y)).1,
      aoH g₀ - (bcG g₀
        (asw g₀ (apN g₀ N.epsilon) y)).2)
theorem jSn (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) :
    bf4 g₀ (aoH g₀) (N.dD x) ∈
      Metric.ball 0 (auy g₀ (apN g₀ N.epsilon)) := by
  rw [Metric.mem_ball, dist_zero_right]
  apply (aRr g₀).lt_iff_lt.mp
  rw [pCw, cS0]
  apply max_lt
  · have hs := (N.aa3 x hx).2.1
    dsimp [apN]
    linarith
  · exact cCd g₀ N
theorem dEO (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) :
    asw g₀ (apN g₀ N.epsilon) (aC9 g₀ N x) =
      bf4 g₀ (aoH g₀) (N.dD x) :=
  dUt g₀ _ (jSn g₀ N hx)
theorem pBm (g₀ : k5) (N : d9 g) :
    Qr (aC9 g₀ N) N.carrier :=
  (dEP g₀ _).continuousOn.comp
    ((xhs g₀ _).comp_continuousOn
      N.afX.continuousOn)
    (fun _ hx => jSn g₀ N hx)
theorem jRX (g₀ : k5) (N : d9 g) :
    Qe (𝓡 3) (𝓡 3) ∞ (aC9 g₀ N)
      (N.region (-N.epsilon⁻¹) 1) := by
  apply (dEP g₀ _).comp
    ((fWK g₀ _).comp
      (N.afX.mono (jOe N _ _)) ?_) ?_
  · intro x hx
    exact lt_trans hx.2.2 (by dsimp [aoH]; linarith [g₀.s9.radius_pos])
  · intro x hx
    exact jSn g₀ N hx.1
theorem fWA (g₀ : k5) (N : d9 g) :
    Set.LeftInvOn (aHX g₀ N) (aC9 g₀ N)
      (N.region (-N.epsilon⁻¹) 1) := by
  intro x hx
  have hs : (N.dD x).2 < aoH g₀ :=
    lt_trans hx.2.2 (by dsimp [aoH]; linarith [g₀.s9.radius_pos])
  unfold aHX
  rw [dEO g₀ N hx.1, dUx g₀ _ _ hs,
    pCt g₀ _ (sub_pos.mpr hs)]
  simp only [sub_sub_cancel]
  exact bk7 N hx.1
theorem iuG (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (y : azR.{u} g₀ (apN g₀ N.epsilon)) :
    ((bcG g₀
      (asw g₀ (apN g₀ N.epsilon) y)).1,
      aoH g₀ - (bcG g₀
        (asw g₀ (apN g₀ N.epsilon) y)).2) ∈
      Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
  have hR := xhL g₀ _ y
  have hnonneg : 0 ≤ acJ g₀
      ‖asw g₀ (apN g₀ N.epsilon) y‖ := by
    simpa only [aXq] using
      (aRr g₀).monotone (norm_nonneg _)
  refine ⟨Set.mem_univ _, ?_, ?_⟩ <;> dsimp [bcG] <;>
    dsimp [apN] at hR <;> linarith
theorem dUv (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹)
    (y : azR.{u} g₀ (apN g₀ N.epsilon)) :
    aHX g₀ N y ∈ N.carrier :=
  b6y N _ (iuG g₀ N j8 y)
theorem fmB (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) :
    Function.RightInverse (aHX g₀ N) (aC9 g₀ N) := by
  intro y
  apply (dUz g₀ _).injective
  rw [dEO g₀ N (dUv g₀ N j8 y)]
  unfold aHX
  rw [bPV N _ (iuG g₀ N j8 y),
    xhK]
theorem jSq (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) :
    acJ g₀
      ‖asw g₀ (apN g₀ N.epsilon) (aC9 g₀ N x)‖ =
      max (aoH g₀ - (N.dD x).2) 0 := by
  rw [dEO g₀ N hx, pCw]
theorem pCF (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.carrier)
    (hs : aoH g₀ ≤ (N.dD x).2) :
    aC9 g₀ N x = chF g₀ (cCd g₀ N) := by
  apply (dUz g₀ _).injective
  rw [dEO g₀ N hx, xht g₀ _ _ hs]
  rfl
theorem jSp (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.region (-N.epsilon⁻¹) 1) :
    asw g₀ (apN g₀ N.epsilon) (aC9 g₀ N x) ≠ 0 := by
  have hs : (N.dD x).2 < aoH g₀ :=
    lt_trans hx.2.2 (by dsimp [aoH]; linarith [g₀.s9.radius_pos])
  rw [dEO g₀ N hx.1, dUx g₀ _ _ hs]
  exact lUv g₀ _ (sub_pos.mpr hs)
theorem xeZ (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) :
    Qe (𝓡 3) (𝓡 3) ∞ (aHX g₀ N)
      (aC9 g₀ N '' N.region (-N.epsilon⁻¹) 1) := by
  have hQ := (gGV g₀).comp
    (cbZ g₀ (apN g₀ N.epsilon)).contMDiffOn
    (show Set.MapsTo (asw g₀ (apN g₀ N.epsilon))
        (aC9 g₀ N '' N.region (-N.epsilon⁻¹) 1) {0}ᶜ from by
      rintro _ ⟨x, hx, rfl⟩
      simpa using jSp g₀ N hx)
  exact N.acz.comp
    ((contMDiff_fst.comp_contMDiffOn hQ).prodMk
      (contMDiffOn_const.sub (contMDiff_snd.comp_contMDiffOn hQ)))
    (fun y _ => iuG g₀ N j8 y)
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => cZ
local notation "C" => ea8
local notation "I" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
noncomputable def chJ (g₀ : k5)
    (theta : aZ) : E₃ := (cCf g₀ theta).1
theorem pCA (g₀ : k5) :
    Qj (𝓡 2) (𝓡 3) ∞ (chJ g₀) := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  exact (contMDiff_coe_sphere (E := E₃) (n := 2)).comp
    (iuC g₀)
theorem xhx (g₀ : k5)
    (theta : aZ) (v : E₂) :
    inner ℝ (chJ g₀ theta)
      (mvfderiv (𝓡 2) (chJ g₀) theta v) = 0 := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  let q := cCf g₀ theta
  have hmem : mvfderiv (𝓡 2) (fun p : aZ => p.1) q
      (mfderiv (𝓡 2) (𝓡 2) (cCf g₀) theta v) ∈ (ℝ ∙ q.1)ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 2) q]
    exact ⟨_, rfl⟩
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
  have hc := mfderiv_comp theta
    ((contMDiff_coe_sphere (n := 2) (m := ∞) q).mdifferentiableAt (by simp))
    ((iuC g₀ theta).mdifferentiableAt (by simp))
  have hv : mvfderiv (𝓡 2) (chJ g₀) theta v =
      mvfderiv (𝓡 2) (fun p : aZ => p.1) q
        (mfderiv (𝓡 2) (𝓡 2) (cCf g₀) theta v) := by
    exact congrArg (fun L => L v) hc
  rw [hv]
  exact h
theorem xhy (g₀ : k5)
    (z : amy) (v : C) :
    mvfderiv I (blg g₀) z v =
      auy g₀ z.2 •
        mvfderiv (𝓡 2) (chJ g₀) z.1 v.1 +
      ((aEe g₀ (auy g₀ z.2))⁻¹ * v.2) •
        chJ g₀ z.1 := by
  have hr : Qi I 𝓘(ℝ, ℝ)
      (fun w : amy => auy g₀ w.2) z :=
    (((gES g₀).contMDiff.comp contMDiff_snd) z).mdifferentiableAt
      (by simp)
  have ha : Qi I (𝓡 3)
      (fun w : amy => chJ g₀ w.1) z :=
    (((pCA g₀).comp contMDiff_fst) z).mdifferentiableAt
      (by simp)
  have hR : mvfderiv I (fun w : amy => auy g₀ w.2) z v =
      (aEe g₀ (auy g₀ z.2))⁻¹ * v.2 := by
    change mvfderiv I (auy g₀ ∘ Prod.snd) z v = _
    erw [mvfderiv_comp z
      (((gES g₀).contMDiff z.2).mdifferentiableAt (by simp))
      mdifferentiableAt_snd, mfderiv_snd]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (auy g₀) z.2 v.2 = _
    rw [mfderiv_eq_fderiv, (lLH g₀ z.2).hasFDerivAt.fderiv]
    change v.2 * (aEe g₀ (auy g₀ z.2))⁻¹ = _
    ring
  have hA : mvfderiv I (fun w : amy => chJ g₀ w.1) z v =
      mvfderiv (𝓡 2) (chJ g₀) z.1 v.1 := by
    have hf : Qi I (𝓡 2) (Prod.fst : amy → aZ) z :=
      mdifferentiableAt_fst
    have hc := mfderiv_comp z
      ((pCA g₀ z.1).mdifferentiableAt (by simp))
      hf
    rw [mfderiv_fst] at hc
    exact congrArg (fun L => L v) hc
  change mvfderiv I (fun w : amy =>
    auy g₀ w.2 • chJ g₀ w.1) z v = _
  rw [mvfderiv_fun_smul hr ha]
  change auy g₀ z.2 •
      mvfderiv I (fun w : amy => chJ g₀ w.1) z v +
    (mvfderiv I (fun w : amy => auy g₀ w.2) z v) •
      chJ g₀ z.1 = _
  rw [hA, hR]
theorem xhz (g₀ : k5)
    {r : ℝ} (hr : 0 < r) (theta : aZ) (w : E₃)
    (hw : inner ℝ theta.1 w = 0) (a : ℝ) :
    g₀.metric.inner (r • theta.1) (r • w + a • theta.1) (r • w + a • theta.1) =
      bf5 g₀ r ^ 2 * inner ℝ w w + aEe g₀ r ^ 2 * a ^ 2 := by
  have hn : ‖r • theta.1‖ = r := by simp [norm_smul, abs_of_pos hr]
  have hx : r • theta.1 ≠ 0 := by
    intro heq
    rw [heq, norm_zero] at hn
    exact hr.ne hn
  have hdir : ‖r • theta.1‖⁻¹ • (r • theta.1) = theta.1 := by
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hu : inner ℝ theta.1 theta.1 = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  have hwu : inner ℝ w theta.1 = 0 := by rw [real_inner_comm, hw]
  rw [iuF g₀ _ hx, hdir, hn]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hw, hwu, hu, mul_zero, add_zero, zero_add, mul_one]
  rw [bf5, mul_pow, aEe,
    Real.sq_sqrt (brm g₀ r).le,
    Real.sq_sqrt (az8 g₀ r).le]
  ring
theorem pCB (g₀ : k5)
    (z : amy) (hz : 0 < z.2) (v : C) :
    g₀.metric.inner (blg g₀ z)
      (mfderiv I (𝓡 3) (blg g₀) z v)
      (mfderiv I (𝓡 3) (blg g₀) z v) =
      bf5 g₀ (auy g₀ z.2) ^ 2 *
        inner ℝ (mvfderiv (𝓡 2) (chJ g₀) z.1 v.1)
          (mvfderiv (𝓡 2) (chJ g₀) z.1 v.1) + v.2 ^ 2 := by
  change g₀.metric.inner (blg g₀ z)
    (mvfderiv I (blg g₀) z v)
    (mvfderiv I (blg g₀) z v) = _
  rw [xhy]
  change g₀.metric.inner
    (auy g₀ z.2 • (cCf g₀ z.1).1)
    (auy g₀ z.2 •
        mvfderiv (𝓡 2) (chJ g₀) z.1 v.1 +
      ((aEe g₀ (auy g₀ z.2))⁻¹ * v.2) •
        (cCf g₀ z.1).1)
    (auy g₀ z.2 •
        mvfderiv (𝓡 2) (chJ g₀) z.1 v.1 +
      ((aEe g₀ (auy g₀ z.2))⁻¹ * v.2) •
        (cCf g₀ z.1).1) = _
  rw [xhz g₀ ((bPU g₀ _).mpr hz) _ _
    (xhx g₀ z.1 v.1)]
  field_simp [(bDh g₀ (auy g₀ z.2)).ne']
theorem jSj (g₀ : k5)
    (z : amy) (hz : g₀.s9.radius ≤ z.2) :
    blg g₀ z =
      g₀.s9.coordinate (z.1, z.2 - g₀.s9.radius) := by
  rw [xhA g₀ _ (sub_nonneg.mpr hz)]
  change auy g₀ z.2 • chJ g₀ z.1 =
    auy g₀ (g₀.s9.radius +
      (z.2 - g₀.s9.radius)) • chJ g₀ z.1
  congr 2
  ring
end PoincareMT.adY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {I : mO} {g : ℝ → RiemannianMetric n M}
theorem irh (R : aYX g I)
    (t : I.domain) :
    ame (g t.val) (R.slices t.val).abN (R.ag2 t) 1 := by
  intro x v w
  simpa only [one_mul] using R.dBx t x v w
variable [T3Space M] [Qk M] [Qo M]
  (R : aYX g I) (t : I.domain)
  (C : aI5 (g t.val) (R.slices t.val).abN
    (R.ag2 t) 1)
include C
theorem jO8 (p : M) (r : ℝ) :
    R.ag2 t '' (g t.val).ball p r =
      (R.slices t.val).abN.ball (R.ag2 t p) r := by
  simpa only [Real.sqrt_one, one_mul] using C.ceW p r
theorem lM5 (p : M) (r : ℝ) :
    m7 (R.slices t.val).abN
        ((R.slices t.val).abN.ball (R.ag2 t p) r) =
      m7 (g t.val) ((g t.val).ball p r) := by
  rw [← jO8 R t C]
  simpa only [Real.rpow_eq_pow, Real.one_rpow, ENNReal.ofReal_one, one_mul] using
    C.b4V ((g t.val).ball p r)
theorem psT [Qt M]
    (hcomplete : mC (g t.val)) (p : M) (r : ℝ) :
    Qq (closure ((R.slices t.val).abN.ball (R.ag2 t p) r)) := by
  have h := (Proofs.M09.bri (g t.val) hcomplete p r).image
    (R.ag2 t).continuous
  have he : R.ag2 t '' closure ((g t.val).ball p r) =
      closure (R.ag2 t '' (g t.val).ball p r) :=
    (R.ag2 t).toHomeomorph.image_closure _
  rwa [he, jO8 R t C] at h
end PoincareMT.nD
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (cPb)
end PoincareMT.Proofs.M03
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
noncomputable section
variable {n : ℕ} {I : mO}
  {g : ℝ → RiemannianMetric n (Qa ℝ (Fin n))}
set_option backward.isDefEq.respectTransparency false in
theorem pxi
    (R : aYX g I) (z : R.e9.Point)
    {a : ℝ → Qa ℝ (Fin n)} {s : ℝ} {v : Qa ℝ (Fin n)}
    (ha : Qm a v s) :
    Qm (fun r => b6P R z (a r))
      (b6P R z v) s := by
  let : Qh (Qc (gI n) z) :=
    inferInstanceAs (Qh (ahC n))
  let : Qs ℝ (Qc (gI n) z) :=
    inferInstanceAs (Qs ℝ (ahC n))
  have hd : HasFDerivAt (b6P R z)
      (b6P R z) (a s) :=
    (b6P R z).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (F := Qa ℝ (Fin n))
    (E := R.e9.Horizontal z) (f := a)
    (l := b6P R z) (l' := b6P R z) s hd ha
set_option backward.isDefEq.respectTransparency false in
noncomputable def w1i
    (R : asF g I)
    (asq : a0G R.aIM)
    (gamma : ℝ → (aY6 R asq).Point)
    (a : ℝ → Qa ℝ (Fin n)) (K O : Set ℝ)
    (hO : IsOpen O) (hKO : K ⊆ O) (ha : Ql ℝ ∞ a O) :
    ahK (aY6 R asq) gamma K
      (fun s => b6P R.product (gamma s) (a s)) where
  extension := fun r z => b6P R.product z (a r)
  domain := univ
  aHN := isOpen_univ
  arY := fun _ _ => mem_univ _
  wA_smooth := fun r => pud R.product (a r)
  aoa := by
    refine ⟨O ×ˢ univ, hO.prod isOpen_univ, fun s hs => ⟨hKO hs, mem_univ _⟩, ?_⟩
    exact wSo R.product contMDiffOn_snd
      (ha.contMDiffOn.comp contMDiffOn_fst (fun _ hs => hs.1))
  agrees := fun _ _ => rfl
  b5X := by
    intro s hs
    refine ⟨b6P R.product (gamma s) (deriv a s), ?_⟩
    exact pxi R.product (gamma s)
      ((ha.contDiffAt (hO.mem_nhds (hKO hs))).differentiableAt (by simp)).hasDerivAt
end
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {I : mO} {g : ℝ → RiemannianMetric n M}
theorem lQX (R : aYX g I)
    (t : (R.oZ.interval I).Point) (x : M) (v w : Qc (𝓡 n) x) :
    (g t.val).inner x v w = R.e9.q8.inner
      (R.amx.tol9 (t, x))
      (R.aGg.abS t x v) (R.aGg.abS t x w) := by
  have h := R.aGg.ahN t x v w
  rw [R.dQ4] at h
  exact h
theorem jQE (R : asF g I)
    (c : a82 g) (t : (R.product.oZ.interval I).Point) (x : M) :
    (c t.val).aF x = afA R.aIM
      (R.product.amx.tol9 (t, x)) := by
  have h : ∀ (h : ℝ → RiemannianMetric n M) (c' : a82 h),
      R.product.aGg.metric = h → (c' t.val).aF x =
        afA R.aIM
          (R.product.amx.tol9 (t, x)) := by
    intro h c' hh
    subst h
    exact (jAv R.aIM
      R.product.amx.toaFv
      R.product.aGg.toaX3 c').scalar_eq t x
  exact h g c R.product.dQ4
theorem w1u (R : asF g I)
    (c : a82 g) (t : (R.product.oZ.interval I).Point) (x : M)
    (v w : Qc (𝓡 n) x) :
    (c t.val).e4 x v w = arB R.aIM
      (R.product.amx.tol9 (t, x))
      (R.product.aGg.abS t x v)
      (R.product.aGg.abS t x w) := by
  have h : ∀ (h : ℝ → RiemannianMetric n M) (c' : a82 h),
      R.product.aGg.metric = h → (c' t.val).e4 x v w =
        arB R.aIM (R.product.amx.tol9 (t, x))
          (R.product.aGg.abS t x v)
          (R.product.aGg.abS t x w) := by
    intro h c' hh
    subst h
    exact (jAv R.aIM
      R.product.amx.toaFv
      R.product.aGg.toaX3 c').b86 t x v w
  exact h g c R.product.dQ4
theorem w1c (R : asF g I)
    (c : a82 g) (t : (R.product.oZ.interval I).Point) (x : M) :
    (c t.val).iQ x = bfH R.aIM
      (R.product.amx.tol9 (t, x)) := by
  have h : ∀ (h : ℝ → RiemannianMetric n M) (c' : a82 h),
      R.product.aGg.metric = h → (c' t.val).iQ x =
        bfH R.aIM
          (R.product.amx.tol9 (t, x)) := by
    intro h c' hh
    subst h
    exact (jAv R.aIM
      R.product.amx.toaFv
      R.product.aGg.toaX3 c').bEU t x
  exact h g c R.product.dQ4
set_option backward.isDefEq.respectTransparency false in
theorem w1m (R : aYX g I)
    (z : R.e9.Point) (v w : R.e9.Horizontal z) :
    (g z.1.val).inner (bld R z)
      (mfderiv (gI n) (𝓡 n) (bld R) z v.val)
      (mfderiv (gI n) (𝓡 n) (bld R) z w.val) =
      R.e9.q8.inner z v w := by
  have h (t : (R.oZ.interval I).Point) (x : M)
      (v w : R.e9.Horizontal (R.amx.tol9 (t, x))) :
      (g t.val).inner (bld R (R.amx.tol9 (t, x)))
        (mfderiv (gI n) (𝓡 n) (bld R)
          (R.amx.tol9 (t, x)) v.val)
        (mfderiv (gI n) (𝓡 n) (bld R)
          (R.amx.tol9 (t, x)) w.val) =
      R.e9.q8.inner (R.amx.tol9 (t, x)) v w := by
    obtain ⟨v', rfl⟩ := (R.aGg.abS t x).surjective v
    obtain ⟨w', rfl⟩ := (R.aGg.abS t x).surjective w
    rw [pxj, pxj,
      jQH]
    exact lQX R t x v' w'
  have hz := h z.1 z.2
  rw [R.bIM] at hz
  exact hz v w
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wZv
    {g : RiemannianMetric 3 cZ} (e : ahQ g) :
    {x : cZ | ax0 e x ≤ 6} ⊆
      ({x | ax0 e x ≤ 5} ∪ bo5 e 4 (23 / 5)) ∪
        bo5 e (22 / 5) 5 := by
  intro x hx
  change ax0 e x ≤ 6 at hx
  by_cases lP : ax0 e x ≤ 5
  · exact Or.inl (Or.inl lP)
  · obtain ⟨z, _, hzx, hvalue⟩ := fU4 e (by linarith)
    have hl : 4 < z.2 := by linarith
    have hu : z.2 ≤ 5 := by linarith
    by_cases nW : z.2 ≤ 23 / 5
    · exact Or.inl (Or.inr ⟨z, ⟨mem_univ _, hl.le, nW⟩, hzx⟩)
    · exact Or.inr ⟨z, ⟨mem_univ _, by linarith, hu⟩, hzx⟩
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure fM1 : Prop where
  daK : esx →
    eOw →
    eOx.{u} →
    ∀ g₀ : k5,
      Nonempty (bTO.{u} g₀)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped ENNReal BigOperators
universe u
namespace PoincareMT.ahq
theorem p6V
    (c d B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hV₀ : V₀ ≠ ⊤) (eTt : 0 < hMin) :
    ∃ N : ℕ, ∀ (F : kW.{u}) (b : ℝ),
      b ∈ F.vO → b ≤ B →
      (∀ t ∈ Icc 0 b, aUJ (F.connection t) t) →
      (∀ (T : ℝ) (hT : T ∈ F.lG), T ∈ Icc 0 b →
        ∀ [Nonempty (F.slice T).carrier], (F.event T hT).w6 = 0 →
          ∃ x : (F.slice (F.event T hT).kQ).carrier,
            connectedComponent x ⊆ (F.event T hT).acuᶜ) →
      m7 (F.metric 0) univ ≤ V₀ →
      (∀ T ∈ F.lG ∩ Icc 0 b,
        F.parameters.delta T ≤ d ∧ hMin ≤ F.parameters.h T) →
      (∀ (T : ℝ) (hT : T ∈ F.lG), T ∈ Icc 0 b →
        ∀ [Nonempty (F.slice T).carrier],
          m7 (F.metric T) univ +
              ((F.event T hT).w6 : ℝ≥0∞) *
                ENNReal.ofReal (c * (F.parameters.h T ^ 3 / F.parameters.delta T)) ≤
            m7 (F.event T hT).ani univ) →
      ∀ S : Finset ℝ, (S : Set ℝ) ⊆ F.lG ∩ Icc 0 b → S.card ≤ N := by
  classical
  obtain ⟨Nc, hNc⟩ := yJG c d B V₀ hMin hc hd hV₀ eTt
  obtain ⟨N₀, hN₀⟩ := yJw V₀ hV₀
  refine ⟨N₀ + 2 * Nc, ?_⟩
  intro F b hb hbB aLl d6V hvol jg bqZ S hS
  have hfinite : (F.lG ∩ Ioc 0 b).Finite :=
    (mey F F.zero_mem hb).subset
      (inter_subset_inter_right _ Ioc_subset_Icc_self)
  let A := hfinite.toFinset
  have hA : (A : Set ℝ) = F.lG ∩ Ioc 0 b := hfinite.coe_toFinset
  have hAI : (A : Set ℝ) ⊆ F.lG ∩ Icc 0 b := by
    rw [hA]
    exact inter_subset_inter_right _ Ioc_subset_Icc_self
  have hSA : S ⊆ A := by
    intro T hTS
    have hT := hS hTS
    change T ∈ (A : Set ℝ)
    rw [hA]
    exact ⟨hT.1, j0v F hT.1, hT.2.2⟩
  have hcap := hNc F b hb hbB aLl hvol jg bqZ A hAI
  have xO := yJE F hb d6V A hA
  have z5 := hN₀ F hvol
  have hcard := Finset.card_le_card hSA
  omega
end PoincareMT.ahq
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.abq
variable {E : Type*} [Qh E] [Qs ℝ E]
theorem djO
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qx ℝ B x) (hinv : (B x).IsInvertible)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ u v, B y u v = B y v u) (a b c : E) :
    fderiv ℝ B x c a b =
      B x (ajp B x c a) b +
        B x a (ajp B x c b) := by
  have hD (u v d : E) :
      fderiv ℝ (fun y => B y u v) x d = fderiv ℝ B x d u v := by
    have h := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
      (hasFDerivAt_const v x)
    simpa using congrArg (fun L => L d) h.fderiv
  have hK (u v w : E) :
      B x (ajp B x u v) w =
        (2⁻¹ : ℝ) * (fderiv ℝ B x u v w + fderiv ℝ B x v w u -
          fderiv ℝ B x w u v) := by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L w)
      (hinv.self_apply_inverse (asL (fderiv ℝ B x) u v))
    simpa [ajp, asL] using h
  have hf5 (u v w : E) : fderiv ℝ B x u v w = fderiv ℝ B x u w v := by
    rw [← hD v w u, ← hD w v u]
    have heq : (fun y => B y v w) =ᶠ[𝓝 x] (fun y => B y w v) :=
      hsymm.mono (fun y hy => hy v w)
    exact congrArg (fun L : E →L[ℝ] ℝ => L u) heq.fderiv_eq
  rw [hsymm.self_of_nhds a (ajp B x c b),
    hK c a b, hK c b a, hf5 c b a, hf5 a b c, hf5 b a c]
  ring
theorem n12
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {q V W : ℝ → E} {S : Set ℝ} {t : ℝ}
    (hB : Qx ℝ B (q t)) (hinv : (B (q t)).IsInvertible)
    (hsymm : ∀ᶠ y in 𝓝 (q t), ∀ u v, B y u v = B y v u)
    (hq : Qx ℝ q t)
    (hV : Qy V
      (-ajp B (q t) (deriv q t) (V t)) S t)
    (hW : Qy W
      (-ajp B (q t) (deriv q t) (W t)) S t) :
    Qy (fun s => B (q s) (V s) (W s)) 0 S t := by
  have d7 : Qy (fun s => B (q s))
      (fderiv ℝ B (q t) (deriv q t)) S t :=
    HasFDerivAt.comp_hasDerivWithinAt (l := B) (f := q) t
      hB.hasFDerivAt hq.hasDerivAt.hasDerivWithinAt
  have hleft : Qy (fun s => B (q s) (V s))
      (B (q t) (-ajp B (q t) (deriv q t) (V t)) +
        fderiv ℝ B (q t) (deriv q t) (V t)) S t := by
    simpa only [add_comm] using d7.clm_apply hV
  have hd : Qy (fun s => B (q s) (V s) (W s))
      (B (q t) (V t) (-ajp B (q t) (deriv q t) (W t)) +
        (B (q t) (-ajp B (q t) (deriv q t) (V t)) +
          fderiv ℝ B (q t) (deriv q t) (V t)) (W t)) S t := by
    simpa only [add_comm] using hleft.clm_apply hW
  convert hd using 1
  simp only [add_apply, map_neg, neg_apply]
  rw [djO hB hinv hsymm]
  ring
end PoincareMT.abq
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open PoincareMT Filter Set
open Poincare.Geometry.avP.aIX
open scoped ContDiff Topology Manifold Bundle
namespace Poincare.Geometry.Riemannian.Convexity
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem sH8 (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (l7 : g.inner x (D.gradient f x) (D.gradient f x) ≠ 0) :
    Qx ℝ (fDL D f) x := by
  have hs := (n9h D hf l7).mdifferentiableAt
    (by simp)
  rw [mdifferentiableAt_totalSpace] at hs
  exact mdifferentiableAt_iff_differentiableAt.mp (by simpa using hs.2)
theorem nSk
    (D : aO g)
    {q : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hq : ContDiffAt ℝ ∞ q (t, x))
    (hX : DifferentiableAt ℝ X (q (t, x)))
    (htime : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => q (s, y)) (X (q (t, y))) t)
    (v : EuclideanSpace ℝ (Fin n)) :
    let w := fderiv ℝ (fun y => q (t, y)) x v
    HasDerivAt (fun s => g.inner (q (s, x))
      (fderiv ℝ (fun y => q (s, y)) x v)
      (fderiv ℝ (fun y => q (s, y)) x v))
      (2 * g.inner (q (t, x)) (D.connection X (q (t, x)) w) w) t := by
  dsimp only
  let w := fderiv ℝ (fun y => q (t, y)) x v
  have hqx : DifferentiableAt ℝ (fun y => q (t, y)) x :=
    (hq.differentiableAt (by simp)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hcomp := (hX.hasFDerivAt.comp x hqx.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hcomp
  have hv := abq.fEV hq htime v
  rw [hcomp] at hv
  have hB := (g.afL (q (t, x))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hBq := hB.hasFDerivAt.comp_hasDerivAt t htime.self_of_nhds
  have hm := (hBq.clm_apply hv).clm_apply hv
  apply hm.congr_deriv
  simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply]
  change fderiv ℝ g.jd (q (t, x)) (X (q (t, x))) w w +
    g.inner (q (t, x)) (fderiv ℝ X (q (t, x)) w) w +
      g.inner (q (t, x)) w (fderiv ℝ X (q (t, x)) w) =
        2 * g.inner (q (t, x)) (D.connection X (q (t, x)) w) w
  rw [D.fC2]
  rw [D.buP hX]
  have hs := e85 D (q (t, x)) (X (q (t, x))) w
  change D.connection (fun _ => w) (q (t, x)) (X (q (t, x))) =
    D.aeZ w (X (q (t, x))) (q (t, x)) at hs
  rw [hs]
  simp only [map_add, add_apply]
  rw [g.symm (q (t, x)) w (fderiv ℝ X (q (t, x)) w),
    g.symm (q (t, x)) w (D.aeZ w (X (q (t, x))) (q (t, x)))]
  ring
end Poincare.Geometry.Riemannian.Convexity
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {E : Type*} [Qh E] [Qw ℝ E]
private def jjV :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  let d4a :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toLinearIsometry.toContinuousLinearMap
  let C := ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ)
    (E →L[ℝ] E →L[ℝ] ℝ) flipL
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + d4a.comp C - C.comp d4a)
private def nZv :
    ((E →L[ℝ] ℝ) →L[ℝ] E) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E)).comp
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E)
private theorem sZN
    (A : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    abq.aaZ A x =
      nZv (A x).inverse (jjV (fderiv ℝ A x)) := by
  rfl
variable [FiniteDimensional ℝ E]
theorem nYp
    {ι : Type*} {U : Set E} (hU : IsOpen U)
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hA : ∀ i, Ql ℝ ∞ (A i) U) {a : ℝ} (ha : 0 < a)
    (hell : ∀ i x, x ∈ U → ∀ v, a * ‖v‖ ^ 2 ≤ A i x v v) (i : ι) :
    Ql ℝ ∞ (abq.aaZ (A i)) U := by
  intro x hx
  exact (abq.aOg
    ((hA i x hx).contDiffAt (hU.mem_nhds hx))
    (bu6 (A := A i x) ha (hell i x hx))).contDiffWithinAt
theorem nYo
    {ι : Type*} {U : Set E} (hU : IsOpen U)
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hA : ∀ i, Ql ℝ ∞ (A i) U)
    (qO : ∀ n, aOZ n U A) {a : ℝ} (ha : 0 < a)
    (hell : ∀ i x, x ∈ U → ∀ v, a * ‖v‖ ^ 2 ≤ A i x v v) (n : ℕ) :
    aOZ n U
      (fun i => abq.aaZ (A i)) := by
  have hD : ∀ i, Ql ℝ ∞ (fderiv ℝ (A i)) U :=
    fun i => (hA i).fderiv_of_isOpen hU (by simp)
  have hK : ∀ i, Ql ℝ ∞
      (fun x => jjV (fderiv ℝ (A i) x)) U :=
    fun i => jjV.contDiff.comp_contDiffOn (hD i)
  have hjK := (qO (n + 1)).fderiv.clm hU hD jjV
  have hjI := sZO hU hA qO ha hell n
  have hjC := hjI.bilinear hU hjK
    (sZP hU hA ha hell) hK nZv
  exact hjC.congr hU fun i x _ =>
    (sZN (A i) x).symm
end PoincareMT.aF4
end
end
section
set_option maxSynthPendingDepth 8
namespace PoincareMT.abq
variable {E : Type*} [Qh E] [Qw ℝ E]
  [FiniteDimensional ℝ E]
lemma hhS {B : E →L[ℝ] E →L[ℝ] ℝ}
    {a : ℝ} (ha : 0 < a) (hell : ∀ v, a * ‖v‖ ^ 2 ≤ B v v)
    (ξ : E →L[ℝ] ℝ) : ‖B.inverse ξ‖ ≤ ‖ξ‖ / a := by
  have hinv := aF4.bu6 ha hell
  have h := hell (B.inverse ξ)
  rw [hinv.self_apply_inverse] at h
  have hbound := h.trans ((le_abs_self _).trans (ξ.le_opNorm (B.inverse ξ)))
  apply (le_div_iff₀ ha).mpr
  by_cases hz : ‖B.inverse ξ‖ = 0
  · simp [hz]
  · have hp : 0 < ‖B.inverse ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith
omit [FiniteDimensional ℝ E] in
lemma jjU (B : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (v w : E) : ‖asL B v w‖ ≤ (3 / 2 : ℝ) * ‖B‖ * ‖v‖ * ‖w‖ := by
  have h₁ := B.le_opNorm₂ v w
  have h₂ : ‖(B w).flip v‖ ≤ ‖B‖ * ‖v‖ * ‖w‖ := by
    calc
      _ ≤ ‖(B w).flip‖ * ‖v‖ := (B w).flip.le_opNorm v
      _ = ‖B w‖ * ‖v‖ := by rw [ContinuousLinearMap.opNorm_flip]
      _ ≤ (‖B‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm w) (norm_nonneg v)
      _ = _ := by ring
  have h₃ : ‖(B.flip v).flip w‖ ≤ ‖B‖ * ‖v‖ * ‖w‖ := by
    calc
      _ ≤ ‖(B.flip v).flip‖ * ‖w‖ := (B.flip v).flip.le_opNorm w
      _ = ‖B.flip v‖ * ‖w‖ := by rw [ContinuousLinearMap.opNorm_flip]
      _ ≤ (‖B.flip‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (B.flip.le_opNorm v) (norm_nonneg w)
      _ = _ := by rw [ContinuousLinearMap.opNorm_flip]
  have hsum := (norm_sub_le (B v w + (B w).flip v) ((B.flip v).flip w)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rw [asL, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith
lemma nSy
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) {a : ℝ}
    (ha : 0 < a) (hell : ∀ v, a * ‖v‖ ^ 2 ≤ B x v v) :
    ‖aaZ B x‖ ≤ (3 / (2 * a)) * ‖fderiv ℝ B x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro v w
  change ‖(B x).inverse (asL (fderiv ℝ B x) v w)‖ ≤ _
  calc
    _ ≤ ‖asL (fderiv ℝ B x) v w‖ / a :=
      hhS ha hell _
    _ ≤ ((3 / 2 : ℝ) * ‖fderiv ℝ B x‖ * ‖v‖ * ‖w‖) / a :=
      div_le_div_of_nonneg_right (jjU _ v w) ha.le
    _ = _ := by ring
end PoincareMT.abq
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M]
theorem sYl
    (g : RiemannianMetric n M) (p : M)
    (e : Qf (Qa ℝ (Fin n)) M)
    (he0 : (0 : Qa ℝ (Fin n)) ∈ e.source) (_hep : e 0 = p)
    (_hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v))
      (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) 0)
    (Γ : Qa ℝ (Fin n) → ℝ → M)
    (hcmp : ∀ᶠ v in 𝓝 (0 : Qa ℝ (Fin n)), ∃ η : ℝ → M,
      g.og η (Icc (0 : ℝ) 1) ∧ η 0 = p ∧ η 1 = e v ∧
      Qm (fun t => extChartAt (𝓡 n) p (η t)) v 0)
    (ow : ∀ᶠ v in 𝓝 (0 : Qa ℝ (Fin n)),
      g.og (Γ v) (Icc (0 : ℝ) 1))
    (oC : ∀ᶠ v in 𝓝 (0 : Qa ℝ (Fin n)), Γ v 0 = p)
    (abx : ∀ᶠ v in 𝓝 (0 : Qa ℝ (Fin n)),
      Qm (fun t => extChartAt (𝓡 n) p (Γ v t)) v 0) :
    (fun v => Γ v 1) =ᶠ[𝓝 (0 : Qa ℝ (Fin n))] e := by
  filter_upwards [hcmp, ow, oC, abx, e.open_source.mem_nhds he0]
    with v ⟨η, hη, hη0, hη1, hηv⟩ hΓ hΓ0 hΓv hv
  have hsource : Γ v 0 ∈ (extChartAt (𝓡 n) p).source := by
    rw [hΓ0]
    exact mem_extChartAt_source p
  have hlocal : Γ v =ᶠ[𝓝 (0 : ℝ)] η :=
    og.dNj (g := g) (γ := Γ v) (η := η)
      (s := Icc (0 : ℝ) 1) hΓ hη (t₀ := 0) (by norm_num) p
      hsource (hΓ0.trans hη0.symm) (hΓv.deriv.trans hηv.deriv.symm)
  have j6 : Γ v 1 = η 1 := by
    exact hΓ.eok hη
      (convex_Icc (0 : ℝ) 1).isPreconnected (t₀ := 0) (by norm_num) hlocal
      ⟨by norm_num, by norm_num⟩
  exact j6.trans hη1
theorem nYA
    (g : RiemannianMetric n M) (p : M)
    (Γ : Qa ℝ (Fin n) → ℝ → M)
    (ow : ∀ᶠ v in 𝓝 0, g.og (Γ v) (Icc (0 : ℝ) 1))
    (oC : ∀ᶠ v in 𝓝 0, Γ v 0 = p)
    (abx : ∀ᶠ v in 𝓝 0,
      Qm (fun t => extChartAt (𝓡 n) p (Γ v t)) v 0) :
    ∃ e : Qf (Qa ℝ (Fin n)) M,
      (0 : Qa ℝ (Fin n)) ∈ e.source ∧ e 0 = p ∧
      Qe (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v))
        (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) 0 ∧
      (fun v => Γ v 1) =ᶠ[𝓝 0] e := by
  let c := extChartAt (𝓡 n) p
  obtain ⟨e, he0, hep, dkA, eJd, cyD, Φ, hΦ, aak⟩ :=
    g.nYl p
  refine ⟨e, he0, hep, dkA, eJd, cyD, ?_⟩
  apply sYl g p e he0 hep cyD Γ ?_ ow oC abx
  filter_upwards [e.open_source.mem_nhds he0] with v hv
  let η : ℝ → M := fun t => c.symm (Φ (v, t)).1
  have hc := aak v hv
  have g7v : g.og η (Ioo (-2 : ℝ) 2) := by
    exact g.dx6 p isOpen_Ioo
      (q := fun t => (Φ (v, t)).1) (w := fun t => (Φ (v, t)).2)
      (fun t ht => ⟨(hc.2.2.2 t ht).1, (hc.2.2.2 t ht).2.1.fst,
        (hc.2.2.2 t ht).2.1.snd⟩)
  have hη0 : η 0 = p := by
    dsimp [η]
    rw [hc.1]
    exact c.left_inv (mem_extChartAt_source p)
  have hηv : Qm (fun t => c (η t)) v 0 := by
    have hq : (fun t => c (η t)) =ᶠ[𝓝 (0 : ℝ)] fun t => (Φ (v, t)).1 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 2)] with t ht
      exact c.right_inv (hc.2.2.2 t ht).1
    have hd : Qm (fun t => (Φ (v, t)).1) (Φ (v, 0)).2 0 :=
      (hc.2.2.2 0 (by norm_num)).2.1.fst
    have hd' : Qm (fun t => (Φ (v, t)).1) v 0 := by
      simpa only [hc.1] using hd
    exact hd'.congr_of_eventuallyEq hq
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-2 : ℝ) 2 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  exact ⟨η, fun t ht => g7v t (hI ht), hη0, hc.2.1, hηv⟩
theorem jjz
    (g : RiemannianMetric n M) (p : M)
    (Γ : Qa ℝ (Fin n) → ℝ → M)
    (ow : ∀ᶠ v in 𝓝 0, g.og (Γ v) (Icc (0 : ℝ) 1))
    (oC : ∀ᶠ v in 𝓝 0, Γ v 0 = p)
    (abx : ∀ᶠ v in 𝓝 0,
      Qm (fun t => extChartAt (𝓡 n) p (Γ v t)) v 0) :
    Γ 0 1 = p ∧
      HasFDerivAt (fun v => extChartAt (𝓡 n) p (Γ v 1))
        (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) 0 := by
  obtain ⟨e, _, hep, _, _, cyD, heq⟩ :=
    g.nYA p Γ ow oC abx
  exact ⟨heq.self_of_nhds.trans hep,
    cyD.congr_of_eventuallyEq (heq.fun_comp (extChartAt (𝓡 n) p))⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
variable {E : Type*} [Qh E] [Qs ℝ E]
theorem sZz
    [CompleteSpace E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {S I : Set ℝ}
    (hU : IsOpen U) (hB : Ql ℝ ∞ B U)
    (hinv : ∀ x ∈ U, (B x).IsInvertible)
    (hsymm : ∀ x ∈ U, ∀ u v, B x u v = B x v u)
    (hS : IsOpen S) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ S)
    (Γ : crq B S I)
    (hmem : ∀ s ∈ S, ∀ t ∈ I, (Γ.phase (s, t)).1 ∈ U) :
    ∀ t ∈ I,
      dkC B
          (fun τ => (Γ.phase (0, τ)).1)
          (dkC B
            (fun τ => (Γ.phase (0, τ)).1) (aTj Γ) ·) t +
      be2 B (Γ.phase (0, t)).1
          (aTj Γ t) (Γ.phase (0, t)).2 (Γ.phase (0, t)).2 = 0 := by
  have hA (p : ℝ × ℝ) (hp : p ∈ S ×ˢ I) :
      ContDiffAt ℝ ∞ (aaZ B) (Γ.phase p).1 := by
    have hx := hmem p.1 hp.1 p.2 hp.2
    exact aOg (hB.contDiffAt (hU.mem_nhds hx)) (hinv _ hx)
  have sZE (p : ℝ × ℝ) (hp : p ∈ S ×ˢ I) (u v : E) :
      aaZ B (Γ.phase p).1 u v =
        aaZ B (Γ.phase p).1 v u := by
    have hx := hmem p.1 hp.1 p.2 hp.2
    exact cqW
      ((hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => hsymm y hy) u v
  intro t ht
  rw [dxM
    ((hA (0, t) ⟨h0, ht⟩).differentiableAt (by simp))]
  exact Γ.sZC hS hI (aaZ B)
    hA sZE (cem B) t ht
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology Bundle
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qk M] [Qo M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem ji7
    (hΩ : IsOpen Ω) {U : M → ℝ}
    (hUs : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω)
    (aaj : ∀ f : aep D Ω,
      (∫ x, U x * D.laplacian f x ∂g.e6) = 0) :
    ∀ x ∈ Ω, D.laplacian U x = 0 := by
  intro x hx
  obtain ⟨V, hVs, hVc, -, hVU⟩ := dMM hΩ hUs hx
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (inter_mem (hΩ.mem_nhds hx) hVU)
  let R : M → ℝ := D.laplacian V
  have hRs : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ R := D.bBM hVs
  let f : aep D Ω := ⟨fun y => b y * R y,
    b.contMDiff.mul hRs, b.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans (fun y hy => (hb hy).1)⟩
  have af3 : (∫ y, V y * D.laplacian f y ∂g.e6) = 0 := by
    rw [← aaj f]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport (D.laplacian f)
    · rw [(hb (tsupport_mul_subset_left (D.cyq f hy))).2]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have alh := g8A (D := D)
    f.smooth hVs f.hasCompactSupport hVc
  have hzero : (∫ y, b y * (R y * R y) ∂g.e6) = 0 := by
    calc
      _ = ∫ y, f y * D.laplacian V y ∂g.e6 := by
        congr 1
        funext y
        change b y * (R y * R y) = (b y * R y) * R y
        ring
      _ = 0 := alh.trans af3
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
  exact (D.aUf hVU).symm.trans hRx
theorem s0d
    (hΩ : IsOpen Ω) (q : Lp ℝ 2 g.e6) (w : aeI D Ω)
    (aaj : gos q w) {U : M → ℝ}
    (hUs : Qe (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω)
    (hU : U =ᵐ[g.e6.restrict Ω] (q + toL2 D Ω w : Lp ℝ 2 g.e6)) :
    ∀ x ∈ Ω, D.laplacian U x = 0 := by
  apply ji7 hΩ hUs
  intro f
  have heq := e9R hΩ hU
    ((D.cyq f).trans f.support_subset)
  have h := aaj f
  rw [kO0] at h
  simpa only [mul_comm] using heq.trans (by simpa only [mul_comm] using h)
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qk M] [Qo M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω₁ Ω₂ : Set M}
@[simp] theorem nZ0 (hΩ : Ω₁ ⊆ Ω₂) (v w : aeI D Ω₁) :
    aIA D Ω₂ (inclusion hΩ v) (inclusion hΩ w) =
      aIA D Ω₁ v w := by
  simp only [gou, s1d, toL2_inclusion]
theorem s1e [PreconnectedSpace M]
    (hΩ : Ω₁ ⊆ Ω₂) (q : aep D Ω₂) (v : aeI D Ω₁) :
    aIA D Ω₂ (q : aeI D Ω₂) (inclusion hΩ v) =
      -⟪q.bSc, toL2 D Ω₁ v⟫_ℝ := by
  rw [nZ2, kO6,
    toL2_inclusion, real_inner_comm]
theorem nZY [PreconnectedSpace M]
    (hΩ : Ω₁ ⊆ Ω₂) {P : ℝ} (hP0 : 0 ≤ P) (hP : ckw D Ω₁ P)
    (q : aep D Ω₂) (v : aeI D Ω₁) :
    aIA D Ω₂
      ((q : aeI D Ω₂) + inclusion hΩ (c8a D Ω₁ hP0 hP q.bSc))
      (inclusion hΩ v) = 0 := by
  simp only [map_add, add_apply, s1e,
    nZ0, nZ4, neg_add_cancel]
end PoincareMT.aO.Dirichlet
namespace PoincareMT.atf
open aO.Dirichlet
end PoincareMT.atf
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem kPq (x u : Qa ℝ (Fin n)) :
    0 ≤ g.inner x u u := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (g.pos x _ hu).le
theorem nZR (D : aO g)
    (X : (x : Qa ℝ (Fin n)) → Qc (𝓡 n) x)
    (x : Qa ℝ (Fin n)) {a L : ℝ} (ha : 0 < a)
    (jG : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (hdir : ∀ w : Qa ℝ (Fin n),
      g.cV x (D.connection X x w) ≤ L * ‖w‖) :
    (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
      (D.connection X x (g.orthonormalBasis x i))) ≤ (n : ℝ) * L ^ 2 / a := by
  let e := g.orthonormalBasis x
  let eE : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) →
      Qa ℝ (Fin n) := fun i => e i
  have he (i) : g.inner x (e i) (e i) = 1 := by
    let : Bundle.RiemannianBundle
        (Qc (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change inner ℝ (e i) (e i) = 1
    rw [real_inner_self_eq_norm_sq, e.norm_eq_one]
    norm_num
  have hnorm (i) : ‖eE i‖ ^ 2 ≤ 1 / a := by
    apply (le_div_iff₀ ha).mpr
    have h := jG (eE i)
    rw [he i] at h
    nlinarith
  have hterm (i) : g.inner x (D.connection X x (e i))
      (D.connection X x (e i)) ≤ L ^ 2 / a := by
    have hnn : 0 ≤ g.cV x (D.connection X x (e i)) := Real.sqrt_nonneg _
    have hsq := (sq_le_sq₀ hnn (hnn.trans (hdir (eE i)))).mpr (hdir (eE i))
    rw [RiemannianMetric.cV,
      Real.sq_sqrt (kPq x _), mul_pow] at hsq
    calc
      _ ≤ L ^ 2 * ‖eE i‖ ^ 2 := hsq
      _ ≤ L ^ 2 * (1 / a) := mul_le_mul_of_nonneg_left (hnorm i) (sq_nonneg L)
      _ = _ := by ring
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qc (𝓡 n) x)), L ^ 2 / a :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
      ring
theorem s2r (D : aO g)
    {f q : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qx ℝ f x) (hq : Qx ℝ q x)
    (X : Qc (𝓡 n) x) {a δ : ℝ} (ha : 0 < a)
    (jG : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (aZq : g.cV x (D.gradient q x - X) ≤ δ) :
    g.inner x (D.gradient f x - X) (D.gradient f x - X) ≤
      (2 / a) * ‖fderiv ℝ (fun y => f y - q y) x‖ ^ 2 + 2 * δ ^ 2 := by
  have oR : D.gradient (fun y => f y - q y) x = D.gradient f x - D.gradient q x := by
    apply (g.akx x).injective
    ext v
    rw [D.aha, mvfderiv_fun_sub hf.mdifferentiableAt hq.mdifferentiableAt]
    simp only [map_sub, sub_apply, D.aha]
  have hsum : D.gradient f x - X =
      D.gradient (fun y => f y - q y) x + (D.gradient q x - X) := by
    rw [oR]
    abel
  have hdelta : g.inner x (D.gradient q x - X) (D.gradient q x - X) ≤ δ ^ 2 := by
    have hnn : 0 ≤ g.cV x (D.gradient q x - X) := Real.sqrt_nonneg _
    have h := (sq_le_sq₀ hnn (hnn.trans aZq)).mpr aZq
    simpa only [RiemannianMetric.cV,
      Real.sq_sqrt (kPq x _)] using h
  have hadd (u v : Qa ℝ (Fin n)) :
      g.inner x (u + v) (u + v) ≤ 2 * g.inner x u u + 2 * g.inner x v v := by
    have h := kPq (g := g) x (u - v)
    simp only [map_sub, sub_apply] at h
    simp only [map_add, add_apply]
    rw [g.symm x v u] at h ⊢
    linarith
  rw [hsum]
  calc
    _ ≤ 2 * g.inner x (D.gradient (fun y => f y - q y) x)
        (D.gradient (fun y => f y - q y) x) +
        2 * g.inner x (D.gradient q x - X) (D.gradient q x - X) := hadd _ _
    _ ≤ 2 * (‖fderiv ℝ (fun y => f y - q y) x‖ ^ 2 / a) + 2 * δ ^ 2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (atf.kOT D _ x ha jG) (by norm_num))
        (mul_le_mul_of_nonneg_left hdelta (by norm_num))
    _ = _ := by ring
theorem s2q (D : aO g)
    {f q : Qa ℝ (Fin n) → ℝ} {X : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hf : Qp ℝ ∞ f) (hq : Qp ℝ ∞ q) (hX : Qp ℝ ∞ X)
    {S : Set (Qa ℝ (Fin n))} (hS : Qq S)
    {a δ : ℝ} (ha : 0 < a)
    (jG : ∀ x ∈ S, ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (aZq : ∀ x ∈ S, g.cV x
      ((show EuclideanSpace ℝ (Fin n) from D.gradient q x) - X x) ≤ δ) :
    (∫ x in S, g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x)
      ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x)) ≤
      (2 / a) * (∫ x in S, ‖fderiv ℝ (fun y => f y - q y) x‖ ^ 2) +
        2 * δ ^ 2 * (volume S).toReal := by
  have hfs := contMDiff_iff_contDiff.mpr hf
  have hV : Qp ℝ ∞ (fun x =>
      (show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x) :=
    (contMDiff_vectorSpace_iff_contDiff.mp (D.bp1 hfs)).sub hX
  have hVi : IntegrableOn
      (fun x => g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x)
        ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x)) S volume :=
    (hj4 (contMDiff_vectorSpace_iff_contDiff.mpr hV)).continuous.continuousOn.integrableOn_compact hS
  have hDi : IntegrableOn (fun x => ‖fderiv ℝ (fun y => f y - q y) x‖ ^ 2) S volume :=
    (((hf.sub hq).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact hS
  have hCi : IntegrableOn (fun _ : Qa ℝ (Fin n) => 2 * δ ^ 2) S volume :=
    continuousOn_const.integrableOn_compact hS
  calc
    _ ≤ ∫ x in S, (2 / a) * ‖fderiv ℝ (fun y => f y - q y) x‖ ^ 2 + 2 * δ ^ 2 := by
      apply integral_mono_ae hVi ((hDi.const_mul (2 / a)).add hCi)
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      exact D.s2r
        (hf.differentiable (by simp) x) (hq.differentiable (by simp) x)
        (X x) ha (jG x hx) (aZq x hx)
    _ = _ := by
      rw [integral_add (hDi.const_mul (2 / a)) hCi, integral_const_mul, integral_const]
      simp only [Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
      ring
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
variable [Qk M] [Qo M] [T3Space M]
theorem n0d (D : aO g)
    {η f : M → ℝ} (hη : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hηc : Qv η) :
    Integrable (fun x => η x ^ 2 * ∑ i, ∑ j, (D.k8 f x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) g.e6 := by
  apply ((hη.pow 2).continuous.mul
    (D.g8z hf).continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hηc
  intro x hx
  by_contra hx'
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hx'])
variable [PreconnectedSpace M]
theorem s1w (D : aO g)
    {η f : M → ℝ} (hη : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hηc : Qv η)
    {κ : ℝ} (ai3 : ∀ x ∈ tsupport η, D.laplacian f =ᶠ[𝓝 x] fun _ => 0)
    (m5 : ∀ x ∈ tsupport η,
      -κ * g.inner x (D.gradient f x) (D.gradient f x) ≤
        D.e4 x (D.gradient f x) (D.gradient f x)) :
    (∫ x, η x ^ 2 * ∑ i, ∑ j, (D.k8 f x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2 ∂g.e6) ≤
      2 * κ * (∫ x, η x ^ 2 *
        g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6) +
      4 * ∫ x, g.inner x (D.gradient η x) (D.gradient η x) *
        g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6 := by
  let q := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  let H := fun x => ∑ i, ∑ j, (D.k8 f x
    (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2
  let t := fun x => g.inner x (D.gradient η x) (D.gradient η x)
  let c := fun x => g.inner x (D.gradient η x) (D.gradient q x)
  have hq : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ q := D.bBL hf hf
  have b9m : Qv (fun x => η x ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact hηc
    intro x hx
    by_contra hx'
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hx'])
  have al5 : Integrable (fun x => η x ^ 2 * q x) g.e6 :=
    ((hη.pow 2).continuous.mul hq.continuous).integrable_of_hasCompactSupport b9m.mul_right
  have j8 : Integrable (fun x => t x * q x) g.e6 :=
    ((D.bsj hη hη).mul hq.continuous).integrable_of_hasCompactSupport
      (D.cXZ hηc η).mul_right
  have mD := D.c66 (hη.pow 2) hq b9m
  have ab7 := D.c67 (hη.pow 2) hq b9m
  have hpoint (x : M) : η x ^ 2 * H x ≤
      η x ^ 2 * D.laplacian q x +
        g.inner x (D.gradient (fun y => η y ^ 2) x) (D.gradient q x) +
        2 * κ * (η x ^ 2 * q x) + 4 * (t x * q x) := by
    have hnonneg (v : Qc (𝓡 n) x) : 0 ≤ g.inner x v v := by
      by_cases hz : v = 0
      · simp [hz]
      · exact (g.pos x v hz).le
    have hH : 0 ≤ H x :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have ht : 0 ≤ t x := hnonneg _
    have hqx : 0 ≤ q x := hnonneg _
    have oR : g.inner x (D.gradient (fun y => η y ^ 2) x) (D.gradient q x) =
        2 * η x * c x := by
      have hηd := (hη x).mdifferentiableAt (by simp)
      have h := D.biq hηd hηd
      simp only [← pow_two] at h
      rw [h]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      dsimp only [c]
      ring
    rw [oR]
    by_cases hx : x ∈ tsupport η
    · have hzero : mvfderiv (𝓡 n) (D.laplacian f) x (D.gradient f x) = 0 := by
        rw [Poincare.aMc (ai3 x hx), mvfderiv_const]
        rfl
      have hb := D.d2w hf x
      rw [hzero] at hb
      change D.laplacian q x = 2 * H x + 2 * 0 + _ at hb
      have cGC : 2 * (η x ^ 2 * H x) ≤
          η x ^ 2 * D.laplacian q x + 2 * κ * (η x ^ 2 * q x) := by
        have hr := mul_le_mul_of_nonneg_left (m5 x hx) (sq_nonneg (η x))
        have he := congrArg (fun z : ℝ => η x ^ 2 * z) hb
        change η x ^ 2 * (-κ * q x) ≤ _ at hr
        nlinarith only [hr, he]
      have hcs : c x ^ 2 ≤ t x *
          g.inner x (D.gradient q x) (D.gradient q x) := by
        let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
        have h := real_inner_mul_inner_self_le (D.gradient η x) (D.gradient q x)
        change g.inner x (D.gradient η x) (D.gradient q x) *
            g.inner x (D.gradient η x) (D.gradient q x) ≤
          g.inner x (D.gradient η x) (D.gradient η x) *
            g.inner x (D.gradient q x) (D.gradient q x) at h
        simpa only [c, t, pow_two] using h
      have n0e := D.n0f (hf x)
      change g.inner x (D.gradient q x) (D.gradient q x) ≤ 4 * q x * H x at n0e
      have hcs' : c x ^ 2 ≤ 4 * (t x * q x) * H x := by
        have hm := hcs.trans (mul_le_mul_of_nonneg_left n0e ht)
        nlinarith only [hm]
      have abK : (-2 * η x * c x) ^ 2 ≤
          4 * (η x ^ 2 * H x) * (4 * (t x * q x)) := by
        have hm := mul_le_mul_of_nonneg_left hcs' (show 0 ≤ 4 * η x ^ 2 by positivity)
        nlinarith only [hm]
      have hsum : 0 ≤ η x ^ 2 * H x + 4 * (t x * q x) := by positivity
      have aRM : -2 * η x * c x ≤ η x ^ 2 * H x + 4 * (t x * q x) := by
        nlinarith only [abK, hsum, sq_nonneg (η x ^ 2 * H x - 4 * (t x * q x))]
      linarith
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        zero_mul, mul_zero, zero_add]
      positivity
  have hint := integral_mono (D.n0d hη hf hηc)
    (((ab7.add mD).add (al5.const_mul (2 * κ))).add (j8.const_mul 4)) hpoint
  simp only [Pi.add_apply] at hint
  have jj7 := integral_add ((ab7.add mD).add (al5.const_mul (2 * κ))) (j8.const_mul 4)
  have jj8 := integral_add (ab7.add mD) (al5.const_mul (2 * κ))
  have n0g := integral_add ab7 mD
  simp only [Pi.add_apply] at jj7 jj8 n0g
  rw [jj7, jj8, n0g, integral_const_mul, integral_const_mul,
    D.dkE (hη.pow 2) hq b9m] at hint
  simpa only [neg_add_cancel, zero_add, H, t, q] using hint
end PoincareMT.aO
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qg (𝓡 n) ∞ M] in
theorem d3P {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (p : ℝ) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => f x ^ p) := by
  intro x
  exact (Real.contDiffAt_rpow_const_of_ne (hpos x).ne').contMDiffAt.comp x (hf x)
theorem faD (D : aO g) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (p : ℝ) (x : M) :
    D.gradient (fun y => f y ^ p) x = (p * f x ^ (p - 1)) • D.gradient f x := by
  simpa only [Real.deriv_rpow_const, Function.comp_def] using
    D.cx0 ((hf x).mdifferentiableAt (by simp))
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos x).ne')).differentiableAt
end PoincareMT.aO
namespace PoincareMT.atf
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal NNReal Manifold
namespace PoincareMT.atf
variable {n : ℕ}
theorem s2e (hn : 2 ≤ n) :
    ∃ q : ℝ≥0, (q : ℝ) = 2 * n / (n - 1) ∧ 2 < q ∧
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
        ∀ f : Qa ℝ (Fin n) → ℝ, Qp ℝ ∞ f →
          tsupport f ⊆ Metric.ball 0 R →
          (eLpNorm f q volume).toReal ^ 2 ≤
            C * R * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let p : ℝ≥0 := ⟨2 * n / (n + 1), by positivity⟩
  let q : ℝ≥0 := ⟨2 * n / (n - 1), div_nonneg (by positivity) (by linarith)⟩
  have hp : (1 : ℝ≥0) ≤ p := by
    change (1 : ℝ) ≤ 2 * n / (n + 1)
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hp2 : p ≤ 2 := by
    change 2 * (n : ℝ) / (n + 1) ≤ 2
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hq : 2 < q := by
    change (2 : ℝ) < 2 * n / (n - 1)
    exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hinv : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ -
      (Module.finrank ℝ (Qa ℝ (Fin n)) : ℝ)⁻¹ := by
    rw [hdim]
    change (2 * (n : ℝ) / (n - 1))⁻¹ = (2 * (n : ℝ) / (n + 1))⁻¹ - (n : ℝ)⁻¹
    field_simp [hn0.ne']
    ring
  let G := eLpNormLESNormFDerivOfEqInnerConst
    (volume : Measure (Qa ℝ (Fin n))) p
  let α : ℝ := 1 / (p : ℝ) - 1 / 2
  have hα : 0 ≤ α := by
    dsimp [α]
    have hpR : (0 : ℝ) < p := (by norm_num : (0 : ℝ) < 1).trans_le
      (by exact_mod_cast hp)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpR (by exact_mod_cast hp2))
  have hα2 : α * 2 = (n : ℝ)⁻¹ := by
    change (1 / (2 * (n : ℝ) / (n + 1)) - 1 / 2) * 2 = (n : ℝ)⁻¹
    field_simp [hn0.ne']
    ring
  let A : ℝ := (volume (Metric.ball (0 : Qa ℝ (Fin n)) 1)).toReal ^
    (n : ℝ)⁻¹
  have hA : 0 ≤ A := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨q, rfl, hq, (G : ℝ) ^ 2 * A + 1, by positivity,
    fun R hR f hf hs => ?_⟩
  let S := Metric.ball (0 : Qa ℝ (Fin n)) R
  let V : ℝ≥0 := (volume S).toNNReal ^ α
  have hV : (V : ℝ≥0∞) = volume S ^ α := by
    dsimp only [V]
    rw [ENNReal.coe_rpow_of_nonneg _ hα,
      ENNReal.coe_toNNReal Metric.isBounded_ball.measure_lt_top.ne]
  have hvol : (volume S).toReal =
      R ^ n * (volume (Metric.ball (0 : Qa ℝ (Fin n)) 1)).toReal := by
    dsimp only [S]
    rw [Measure.addHaar_ball_of_pos volume _ hR,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [finrank_euclideanSpace_fin]
  have hV2 : (V : ℝ) ^ 2 = R * A := by
    change ((volume S).toReal ^ α) ^ 2 = R * A
    rw [← Real.rpow_mul_natCast ENNReal.toReal_nonneg α 2]
    norm_num only [Nat.cast_ofNat]
    rw [hα2, hvol, Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      Real.pow_rpow_inv_natCast hR.le (by omega)]
  have hfc : Qv f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Qa ℝ (Fin n)) R)
    ((subset_tsupport f).trans (hs.trans Metric.ball_subset_closedBall))
  have hdS : Function.support (fderiv ℝ f) ⊆ S :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans hs)
  have hderiv : eLpNorm (fderiv ℝ f) p volume ≤
      eLpNorm (fderiv ℝ f) 2 volume * V := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict S) (f := fderiv ℝ f)
      (show (p : ℝ≥0∞) ≤ 2 by exact_mod_cast hp2)
      (hf.continuous_fderiv (by simp)).aestronglyMeasurable
    simpa only [eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ f) hdS,
      Measure.restrict_apply_univ, ENNReal.coe_toReal, ENNReal.toReal_ofNat,
      ← hV, α] using h
  have eoq : eLpNorm f q volume ≤ (G * V : ℝ≥0) * eLpNorm (fderiv ℝ f) 2 volume := by
    calc
      _ ≤ (G : ℝ≥0∞) * eLpNorm (fderiv ℝ f) p volume :=
        eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (hf.of_le (by simp)) hfc hp
          (by rw [hdim]; omega) hinv
      _ ≤ G * (eLpNorm (fderiv ℝ f) 2 volume * V) := by gcongr
      _ = _ := by rw [ENNReal.coe_mul]; ac_rfl
  have hd : MemLp (fun x => ‖fderiv ℝ f x‖) 2 volume :=
    (hf.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport (hfc.fderiv ℝ).norm
  rw [← eLpNorm_norm (f := fderiv ℝ f)] at eoq
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hd.eLpNorm_lt_top.ne) eoq
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
  have aek := (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hreal
  rw [mul_pow, Poincare.Analysis.Sobolev.cYk hd,
    NNReal.coe_mul, mul_pow, hV2] at aek
  calc
    _ ≤ (G : ℝ) ^ 2 * (R * A) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := aek
    _ ≤ ((G : ℝ) ^ 2 * A + 1) * R * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
      have hi : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
      nlinarith [mul_nonneg hR.le hi]
theorem s1s (hn : 2 ≤ n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ q : ℝ≥0, (q : ℝ) = 2 * n / (n - 1) ∧ 2 < q ∧
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
        ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
          (∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
            a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
              g.jd x v v ≤ b * ‖v‖ ^ 2) →
          ∀ f : Qa ℝ (Fin n) → ℝ, Qp ℝ ∞ f →
            Qv f → tsupport f ⊆ Metric.ball 0 R →
            (eLpNorm f q volume).toReal ^ 2 ≤ C * R *
              ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6 := by
  obtain ⟨q, hqeq, hq, C, hC, eoq⟩ := s2e hn
  refine ⟨q, hqeq, hq, C * (b / Real.sqrt (a ^ n)) + 1, by positivity,
    fun R hR g D hell f hf hfc hfs => ?_⟩
  have zQ : 0 ≤ ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6 := by
    apply integral_nonneg
    intro x
    by_cases hx : D.gradient f x = 0
    · simp [hx]
    · exact (g.pos x _ hx).le
  calc
    _ ≤ C * R * ∫ x, ‖fderiv ℝ f x‖ ^ 2 := eoq R hR f hf hfs
    _ ≤ C * R * ((b / Real.sqrt (a ^ n)) *
        ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6) :=
      mul_le_mul_of_nonneg_left
        (nZS D ha hb hell hf hfc hfs)
        (mul_nonneg hC.le hR.le)
    _ ≤ (C * (b / Real.sqrt (a ^ n)) + 1) * R *
        ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6 := by
      nlinarith [mul_nonneg hR.le zQ]
end PoincareMT.atf
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def as3 (g : RiemannianMetric n M)
    (e : Qf (Qa ℝ (Fin n)) M)
    (x : Qa ℝ (Fin n)) (i j : Fin n) : ℝ :=
  g.zR e x *
    EuclideanSpace.proj i ((g.c7 e x).inverse (EuclideanSpace.proj j))
theorem b4z
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target) (i j : Fin n) :
    Ql ℝ ∞ (fun x => as3 g e x i j) e.source := by
  intro x hx
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hef := he.contMDiffAt (e.open_source.mem_nhds hx)
  have hinv := g.aVi (hD.mfderiv_injective hx)
  have hI := hinv.contDiffAt_map_inverse.comp x (g.aii hef)
  have hentry := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x
    (hI.clm_apply (contDiffAt_const (c := EuclideanSpace.proj (𝕜 := ℝ) j)))
  exact ((g.aFq hef (hD.mfderiv_injective hx)).1.mul
    hentry).contDiffWithinAt
theorem eIf
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) (i j : Fin n) :
    as3 g e x i j = as3 g e x j i := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv := g.aVi (hD.mfderiv_injective hx)
  let B := g.c7 e x
  have hsymm : B (B.inverse (EuclideanSpace.proj i)) (B.inverse (EuclideanSpace.proj j)) =
      B (B.inverse (EuclideanSpace.proj j)) (B.inverse (EuclideanSpace.proj i)) :=
    g.symm (e x) _ _
  rw [hinv.self_apply_inverse, hinv.self_apply_inverse] at hsymm
  exact congrArg (g.zR e x * ·) hsymm
private theorem nSN
    (L : Qa ℝ (Fin n) →L[ℝ] ℝ) (v : Qa ℝ (Fin n)) :
    L v = ∑ i, L (EuclideanSpace.single i 1) * v i := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, mul_comm] using h.symm
private theorem g8B (L : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    L = ∑ i, L (EuclideanSpace.single i 1) • EuclideanSpace.proj i := by
  ext v
  simpa using nSN L v
theorem cYh
    (e : Qf (Qa ℝ (Fin n)) M)
    (x : Qa ℝ (Fin n))
    (F H : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    (∑ i, ∑ j, as3 g e x i j *
      F (EuclideanSpace.single j 1) * H (EuclideanSpace.single i 1)) =
      g.zR e x * H ((g.c7 e x).inverse F) := by
  rw [nSN H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  nth_rw 2 [g8B F]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, as3, PiLp.proj_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem eIg
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, as3 g e x i j * v i * v j := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinj := hD.mfderiv_injective hx
  have hinv := g.aVi hinj
  let B := g.c7 e x
  let w := B.inverse (innerSL ℝ v)
  have hw : w ≠ 0 := by
    intro hzero
    have h := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L v)
      (hinv.self_apply_inverse (innerSL ℝ v))
    change B w v = inner ℝ v v at h
    rw [hzero, map_zero, zero_apply] at h
    exact hv (inner_self_eq_zero.mp h.symm)
  have hAw : mfderiv (𝓡 n) (𝓡 n) e x w ≠ 0 := by
    intro hzero
    exact hw (hinj (by simpa using hzero))
  have hpos : 0 < B w w := g.pos (e x) _ hAw
  rw [show B w = innerSL ℝ v from hinv.self_apply_inverse (innerSL ℝ v)] at hpos
  have hsum := cYh (g := g) e x
    (innerSL ℝ v) (innerSL ℝ v)
  simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, starRingEnd_apply,
    star_trivial, one_mul]
    at hsum
  rw [show (∑ i, ∑ j, as3 g e x i j * v i * v j) =
      ∑ i, ∑ j, as3 g e x i j * v j * v i by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring, hsum]
  exact mul_pos (g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) hinj).2 hpos
theorem jg5
    {D : aO g} {Ω : Set M}
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (f h : aep D Ω) {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    g.zR e x *
      g.inner (e x) (D.gradient f (e x)) (D.gradient h (e x)) =
      ∑ i, ∑ j, as3 g e x i j *
        fderiv ℝ (fun y => f (e y)) x (EuclideanSpace.single j 1) *
        fderiv ℝ (fun y => h (e y)) x (EuclideanSpace.single i 1) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv := g.aVi (hD.mfderiv_injective hx)
  obtain ⟨w, hw⟩ := hD.mfderiv_surjective hx (D.gradient f (e x))
  have hF : g.c7 e x w = fderiv ℝ (fun y => f (e y)) x := by
    ext v
    rw [kKQ e he f hx]
    change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x w)
      (mfderiv (𝓡 n) (𝓡 n) e x v) = _
    rw [hw]
  rw [cYh, ← hF, hinv.inverse_apply_self,
    kKQ e he h hx, hw, g.symm]
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qk M] [Qo M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
namespace aep
omit [Qk M] [Qo M] [T3Space M] in
theorem jg3
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    {K : Set (Qa ℝ (Fin n))} (hK : Qq K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) (f : aep D Ω) :
    MemLp (fun x => fderiv ℝ (fun y => f (e y)) x v) 2 (volume.restrict K) := by
  have hF : Ql ℝ ∞ (fun y => f (e y)) e.source :=
    (f.smooth.comp_contMDiffOn he).contDiffOn
  have hd : Qr (fun x => fderiv ℝ (fun y => f (e y)) x v) K :=
    ((hF.continuousOn_fderiv_of_isOpen e.open_source (by simp)).clm_apply
      continuousOn_const).mono hKs
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd
  exact MemLp.of_bound (hd.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx)
def e9S
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    {K : Set (Qa ℝ (Fin n))} (hK : Qq K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) (f : aep D Ω) :
    Lp ℝ 2 (volume.restrict K) :=
  (jg3 e he hK hKs v f).toLp _
omit [Qk M] [Qo M] [T3Space M] in
theorem d3u
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    {K : Set (Qa ℝ (Fin n))} (hK : Qq K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) (f : aep D Ω) :
    (e9S e he hK hKs v f : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict K] fun x => fderiv ℝ (fun y => f (e y)) x v :=
  (jg3 e he hK hKs v f).coeFn_toLp
def nSK
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    {K : Set (Qa ℝ (Fin n))} (hK : Qq K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) :
    aep D Ω →ₗ[ℝ] Lp ℝ 2 (volume.restrict K) where
  toFun := e9S e he hK hKs v
  map_add' f h := by
    apply Lp.ext
    filter_upwards [d3u e he hK hKs v (f + h),
      d3u e he hK hKs v f,
      d3u e he hK hKs v h,
      Lp.coeFn_add (e9S e he hK hKs v f)
        (e9S e he hK hKs v h),
      ae_restrict_mem hK.measurableSet] with x hsum hf hh hadd hx
    rw [hsum, hadd, Pi.add_apply, hf, hh]
    have hf' := ((f.smooth.comp_contMDiffOn he).contDiffOn.contDiffAt
      (e.open_source.mem_nhds (hKs hx))).differentiableAt (by simp)
    have hh' := ((h.smooth.comp_contMDiffOn he).contDiffOn.contDiffAt
      (e.open_source.mem_nhds (hKs hx))).differentiableAt (by simp)
    simp only [coe_add]
    exact congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L v)
      (fderiv_add hf' hh')
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [d3u e he hK hKs v (c • f),
      d3u e he hK hKs v f,
      Lp.coeFn_smul c (e9S e he hK hKs v f),
      ae_restrict_mem hK.measurableSet] with x hsmul hf hmul hx
    simp only [RingHom.id_apply]
    rw [hsmul, hmul, Pi.smul_apply, hf]
    have hf' := ((f.smooth.comp_contMDiffOn he).contDiffOn.contDiffAt
      (e.open_source.mem_nhds (hKs hx))).differentiableAt (by simp)
    simp only [coe_smul, smul_eq_mul]
    exact congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L v)
      (fderiv_const_mul hf' c)
theorem nSL
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qq K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) :
    ∃ C : ℝ, ∀ f : aep D Ω,
      ‖nSK e he hK hKs v f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hbound⟩ := sIB
    (D := D) (Ω := Ω) e he hei hK hKs v
  refine ⟨Real.sqrt C, fun f => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg f))).mp
  change ‖(jg3 e he hK hKs v f).toLp _‖ ^ 2 ≤ _
  rw [Poincare.Analysis.Sobolev.jg4, mul_pow, Real.sq_sqrt hC.le]
  exact hbound f
def nSM
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qq K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) :
    aep D Ω →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
  (nSK e he hK hKs v).mkContinuous
    (nSL e he hei hK hKs v).choose
    (nSL e he hei hK hKs v).choose_spec
end aep
def bl6
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qq K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) :
    aeI D Ω →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
  Poincare.Analysis.Dirichlet.completionMap
    (aep.nSM e he hei hK hKs v)
@[simp] theorem gmo
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qq K) (hKs : K ⊆ e.source)
    (v : Qa ℝ (Fin n)) (f : aep D Ω) :
    bl6 e he hei hK hKs v (f : aeI D Ω) =
      aep.e9S e he hK hKs v f := by
  exact Poincare.Analysis.Dirichlet.completionMap_coe _ _
def bR4
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K S : Set (Qa ℝ (Fin n))} (hK : Qq K)
    (hKs : K ⊆ e.source) (hSK : S ⊆ K) (v : Qa ℝ (Fin n)) :
    aeI D Ω →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_mono hSK (le_refl volume))).comp
      (bl6 e he hei hK hKs v)
theorem sIC
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K S : Set (Qa ℝ (Fin n))} (hK : Qq K)
    (hKs : K ⊆ e.source) (hSK : S ⊆ K) (v : Qa ℝ (Fin n))
    (f : aep D Ω) :
    (bR4 e he hei hK hKs hSK v (f : aeI D Ω) :
      Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict S]
        fun x => fderiv ℝ (fun y => f (e y)) x v := by
  have arT : volume.restrict S ≤ volume.restrict K := Measure.restrict_mono hSK le_rfl
  change (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using arT)
      (bl6 e he hei hK hKs v (f : aeI D Ω)) :
        Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict S] _
  rw [gmo]
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using arT) _).trans
      ((aep.d3u e he hK hKs v f).filter_mono (ae_mono arT))
theorem gmp
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qe (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K O : Set (Qa ℝ (Fin n))} (hK : Qq K)
    (hKs : K ⊆ e.source) (hOK : O ⊆ K) (hO : IsOpen O)
    (u : aeI D Ω) (i : Fin n)
    {φ : Qa ℝ (Fin n) → ℝ} (hφ : Qp ℝ ∞ φ)
    (hc : Qv φ) (hs : tsupport φ ⊆ O) :
    (∫ x in O, (toL2 D Ω u) (e x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -(∫ x in O, bR4 e he hei hK hKs hOK
        (EuclideanSpace.single i 1) u x * φ x) := by
  let P := g.kKN e he hei hK hKs hOK
  let T := bR4 (D := D) (Ω := Ω) e he hei hK hKs hOK
    (EuclideanSpace.single i 1)
  obtain ⟨f, hf, aCX⟩ := gmq u
  have hP : Tendsto (fun k => P (aEN D Ω (f k))) atTop (𝓝 (P (toL2 D Ω u))) :=
    P.continuous.continuousAt.tendsto.comp aCX
  have hT : Tendsto (fun k => T (f k : aeI D Ω)) atTop (𝓝 (T u)) :=
    T.continuous.continuousAt.tendsto.comp hf
  have aaj := Poincare.Analysis.Elliptic.kKO i hP hT
    (fun k ψ hψ hψc hψs => ?_) φ hφ hc hs
  · have hae := g.kKP e he hei hK hKs hOK (toL2 D Ω u)
    have heq : (∫ x in O, P (toL2 D Ω u) x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in O, (toL2 D Ω u) (e x) * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      exact hae.mul (EventuallyEq.rfl)
    exact heq.symm.trans aaj
  · have sID := g.kKP e he hei hK hKs hOK (aEN D Ω (f k))
    have sIE : (fun x => aEN D Ω (f k) (e x)) =ᵐ[volume.restrict O]
        fun x => f k (e x) := by
      apply Filter.EventuallyEq.filter_mono _ (ae_mono (Measure.restrict_mono hOK le_rfl))
      exact g.e9T e he hei hK hKs (f k).memLp.coeFn_toLp
    have sIF := sIC e he hei hK hKs hOK
      (EuclideanSpace.single i 1) (f k)
    calc
      _ = ∫ x in O, f k (e x) * fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
        integral_congr_ae ((sID.trans sIE).mul EventuallyEq.rfl)
      _ = -(∫ x in O, fderiv ℝ (fun y => f k (e y)) x
          (EuclideanSpace.single i 1) * ψ x) :=
        Poincare.Analysis.Elliptic.fDN hO
          (((f k).smooth.comp_contMDiffOn he).contDiffOn.mono (hOK.trans hKs))
          (EuclideanSpace.single i 1) hψ hψc hψs
      _ = _ := congrArg Neg.neg (integral_congr_ae (sIF.mul EventuallyEq.rfl)).symm
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qk M] [Qo M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem sOr (hΩ : Qn Ω)
    (u : aeI D Ω) (φ : aep D Ω) :
    ⟪u, (φ : aeI D Ω)⟫_ℝ =
      ∫ x in Ω, (φ x - D.laplacian φ x) * toDomainL2 D Ω u x ∂g.e6 := by
  rw [real_inner_comm, jg6,
    ← tlO hΩ, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ Ω φ.bZT,
    ae_restrict_of_ae φ.e9U.coeFn_toLp] with x hx hy
  rw [hx, show φ.bZT x = φ x - D.laplacian φ x from hy]
  simp [mul_comm]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qk M] [Qo M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem tmZ (hΩ : IsOpen Ω) (hc : Qq (closure Ω))
    {μ : ℝ} {f : Lp ℝ 2 (g.e6.restrict Ω)} (hf : f ≠ 0)
    (he : buZ D Ω f = μ • f) : 0 < μ := by
  have hpos := tl4 (D := D) hΩ hc hf
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at hpos
  exact (mul_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hf))).mp hpos
theorem tm0
    {μ : ℝ} {f : Lp ℝ 2 (g.e6.restrict Ω)} (hf : f ≠ 0)
    (he : buZ D Ω f = μ • f) : μ ≤ 1 := by
  have hnorm := tl3 (D := D) f
  rw [he, norm_smul, Real.norm_eq_abs] at hnorm
  have h := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hf)).mp
    (show |μ| * ‖f‖ ≤ 1 * ‖f‖ by simpa using hnorm)
  exact (le_abs_self μ).trans h
theorem n8W {μ : ℝ} (hμ : μ ≠ 0)
    {f : Lp ℝ 2 (g.e6.restrict Ω)}
    (he : buZ D Ω f = μ • f) :
    toDomainL2 D Ω (μ⁻¹ • ceE D Ω f) = f := by
  rw [map_smul]
  change μ⁻¹ • buZ D Ω f = f
  rw [he, smul_smul, inv_mul_cancel₀ hμ, one_smul]
theorem tm1 (hΩ : Qn Ω)
    {μ : ℝ} (hμ : μ ≠ 0) {f : Lp ℝ 2 (g.e6.restrict Ω)}
    (he : buZ D Ω f = μ • f) (v : aeI D Ω) :
    ⟪μ⁻¹ • ceE D Ω f, v⟫_ℝ =
      (1 + (1 - μ) / μ) *
        ⟪toL2 D Ω (μ⁻¹ • ceE D Ω f), toL2 D Ω v⟫_ℝ := by
  rw [← enV hΩ, n8W hμ he,
    real_inner_smul_left, gm4]
  congr 1
  field_simp
  ring
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qk M] [Qo M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
omit [Qk M] [Qo M] [T3Space M] in
theorem aep.tnc (f : aep D Ω)
    (χ : M → ℝ) (hχ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (x : M) :
    g.inner x (D.gradient f x) (D.gradient ((f.a2G χ hχ).a2G χ hχ) x) =
      g.inner x (D.gradient (f.a2G χ hχ) x) (D.gradient (f.a2G χ hχ) x) -
        f x ^ 2 * g.inner x (D.gradient χ x) (D.gradient χ x) := by
  have hf := (f.smooth x).mdifferentiableAt (by simp)
  have hc := (hχ x).mdifferentiableAt (by simp)
  have hw := ((f.a2G χ hχ).smooth x).mdifferentiableAt (by simp)
  have h₁ : D.gradient (f.a2G χ hχ) x =
      χ x • D.gradient f x + f x • D.gradient χ x := D.biq hc hf
  have h₂ : D.gradient ((f.a2G χ hχ).a2G χ hχ) x =
      χ x • D.gradient (f.a2G χ hχ) x +
        (χ x * f x) • D.gradient χ x := D.biq hc hw
  rw [h₂, h₁]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm x (D.gradient χ x) (D.gradient f x)]
  ring
theorem aep.kTl (f : aep D Ω)
    (χ : M → ℝ) (hχ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (L : ℝ)
    (oR : ∀ x ∈ Ω,
      g.inner x (D.gradient χ x) (D.gradient χ x) ≤ L ^ 2 * χ x ^ 2) :
    -(L ^ 2) * ‖aEN D Ω (f.a2G χ hχ)‖ ^ 2 ≤
      bHM f ((f.a2G χ hχ).a2G χ hχ) -
        ⟪aEN D Ω f, aEN D Ω ((f.a2G χ hχ).a2G χ hχ)⟫_ℝ := by
  let w := f.a2G χ hχ
  let v := w.a2G χ hχ
  have hp (x : M) : -(L ^ 2) * (w x * w x) ≤
      g.inner x (D.gradient f x) (D.gradient v x) := by
    have hnonneg : 0 ≤ g.inner x (D.gradient w x) (D.gradient w x) := by
      by_cases hz : D.gradient w x = 0
      · simp [hz]
      · exact (g.pos x _ hz).le
    have hb : f x ^ 2 * g.inner x (D.gradient χ x) (D.gradient χ x) ≤
        L ^ 2 * (w x * w x) := by
      by_cases hx : x ∈ Ω
      · have := mul_le_mul_of_nonneg_left (oR x hx) (sq_nonneg (f x))
        dsimp [w]
        nlinarith
      · have hf : f x = 0 := image_eq_zero_of_notMem_tsupport
          (fun hs => hx (f.support_subset hs))
        simp [w, hf]
    have he := f.tnc χ hχ x
    change g.inner x (D.gradient f x) (D.gradient v x) =
      g.inner x (D.gradient w x) (D.gradient w x) - _ at he
    linarith
  have hi := integral_mono ((w.integrable_mul w).const_mul (-(L ^ 2)))
    (f.e9W v) hp
  rw [integral_const_mul, ← d3v w w, real_inner_self_eq_norm_sq] at hi
  simpa only [bHM, d3v, add_sub_cancel_left] using hi
theorem kTl (hΩ : IsOpen Ω) (hc : Qq (closure Ω))
    (χ : M → ℝ) (hχ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (L : ℝ)
    (oR : ∀ x ∈ Ω,
      g.inner x (D.gradient χ x) (D.gradient χ x) ≤ L ^ 2 * χ x ^ 2)
    (u : aeI D Ω) :
    -(L ^ 2) * ‖toDomainL2 D Ω (eo4 D Ω hc χ hχ u)‖ ^ 2 ≤
      ⟪u, eo4 D Ω hc χ hχ (eo4 D Ω hc χ hχ u)⟫_ℝ -
        ⟪toDomainL2 D Ω u,
          toDomainL2 D Ω (eo4 D Ω hc χ hχ (eo4 D Ω hc χ hχ u))⟫_ℝ := by
  induction u using Completion.induction_on with
  | hp =>
    apply isClosed_le
    · fun_prop
    · fun_prop
  | ih f =>
    simpa only [n8Y, enV hΩ.measurableSet,
      kSA hΩ.measurableSet, toL2_coe, Completion.inner_coe,
      aep.inner_eq] using f.kTl χ hχ L oR
omit [Qk M] [Qo M] [T3Space M] in
theorem tna (ψ : M → ℝ)
    (hψ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) {L : ℝ}
    (oR : ∀ x ∈ Ω, g.inner x (D.gradient ψ x) (D.gradient ψ x) ≤ L ^ 2) :
    ∀ x ∈ Ω, g.inner x (D.gradient (fun y => Real.exp (ψ y)) x)
      (D.gradient (fun y => Real.exp (ψ y)) x) ≤ L ^ 2 * Real.exp (ψ x) ^ 2 := by
  intro x hx
  have he : D.gradient (fun y => Real.exp (ψ y)) x =
      Real.exp (ψ x) • D.gradient ψ x := by
    simpa only [Function.comp_def, Real.deriv_exp] using
      D.cx0 ((hψ x).mdifferentiableAt (by simp)) (Real.differentiable_exp (ψ x))
  rw [he]
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (oR x hx) (sq_nonneg (Real.exp (ψ x)))]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace Poincare.acI.Interior
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem tjh
    {lam Λ H : ℝ} (aq3 : 0 < lam) (cY2 : lam ≤ Λ) (hH : 0 ≤ H)
    {r R α β a b : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hα : α < a) (hab : a ≤ b) (hβ : b < β)
    (A : E → E →L[ℝ] E) (hA : Ql ℝ ∞ A (Metric.ball 0 R))
    (hsym : ∀ x ∈ Metric.ball 0 R, ∀ v w,
      inner ℝ (A x v) w = inner ℝ v (A x w))
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ v,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v) ∧ inner ℝ v (A x v) ≤ Λ * ‖v‖ ^ 2)
    (aru : ∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R,
      ‖A x - A y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) (i j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 0 ≤ B → ∀ f : E × ℝ → ℝ,
      Ql ℝ ∞ f (Metric.ball 0 R ×ˢ Ioo α β) →
      (∀ x ∈ Metric.ball 0 R, ∀ t ∈ Ioo α β,
        azY f (x, t) = Kernel.a0t (a8R (A x))
          (ajI (ajI f) (x, t))) →
      (∀ x ∈ Metric.ball 0 R, ∀ t ∈ Ioo α β, |f (x, t)| ≤ B) →
      ∀ x ∈ Metric.closedBall 0 r, ∀ t ∈ Icc a b,
        ‖iteratedFDeriv ℝ i (fun z => ((azY^[j]) f) (z, t)) x‖ ≤ C * B := by
  let s : ℝ := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs : 0 ≤ s := hr.trans hrs.le
  have hclosure : closure (Metric.ball (0 : E) s) ⊆ Metric.closedBall 0 s :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hVc : Qq (closure (Metric.ball (0 : E) s)) :=
    (isCompact_closedBall 0 s).of_isClosed_subset isClosed_closure hclosure
  have hVO : closure (Metric.ball (0 : E) s) ⊆ Metric.ball 0 R :=
    fun x hx => (hclosure hx).trans_lt hsR
  have hKV : Metric.closedBall (0 : E) r ⊆ Metric.ball 0 s :=
    fun x hx => hx.trans_lt hrs
  have hma : ∀ i j, Ql ℝ ∞ (fun x => a8R (A x) i j)
      (Metric.ball 0 R) := by
    intro i j
    simp only [kSC]
    exact ContDiffOn.inner ℝ contDiffOn_const (hA.clm_apply contDiffOn_const)
  obtain ⟨q, C₀, hC₀, oD⟩ := tji
    Metric.isOpen_ball Metric.isOpen_ball hVc hVO (isCompact_closedBall 0 r) hKV
    (fun z => a8R (A z)) (fun _ _ => 0) hma
    (fun x hx => kSH (A x) (hsym x hx) aq3 (fun v => (hell x hx v).1))
    (fun _ => contDiffOn_const) i
  choose T hT htime using fun l : ℕ => ti5
    n (NeZero.pos n) aq3 cY2 hH (j + l) s R α β a b hs hsR hα hab hβ
  let Q : ℝ := ∑ l ∈ Finset.range (q + 1), T l
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun l _ => (hT l).le)
  refine ⟨C₀ * (Q + 1), mul_pos hC₀ (by positivity), ?_⟩
  intro B hB f hf alz hvalue x hx t ht
  have htJ : t ∈ Ioo α β := ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩
  have hiter := n75
    Metric.isOpen_ball isOpen_Ioo hf alz j
  have sO : Ql ℝ ∞ (fun z => ((azY^[j]) f) (z, t)) (Metric.ball 0 R) :=
    hiter.1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, htJ⟩)
  have fGC : ∀ l ≤ q, ∀ z ∈ Metric.ball (0 : E) s,
      |((Analysis.Elliptic.aXR.a3V
          (fun z => a8R (A z)) (fun _ _ => 0))^[l]
        (fun z => ((azY^[j]) f) (z, t))) z| ≤ (Q + 1) * B := by
    intro l hl z hz
    rw [tjj
      Metric.isOpen_ball isOpen_Ioo hf alz j l htJ (hz.trans hsR)]
    have he := htime l A hA hsym hell aru B hB f hf alz hvalue
      z (Metric.ball_subset_closedBall hz) t ht
    apply he.trans
    apply mul_le_mul_of_nonneg_right _ hB
    exact (Finset.single_le_sum (fun l _ => (hT l).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans (le_add_of_nonneg_right zero_le_one)
  simpa only [mul_assoc] using
    oD ((Q + 1) * B) (mul_nonneg (by positivity) hB) sO fGC x hx
theorem tjd
    {lam Λ H : ℝ} (aq3 : 0 < lam) (cY2 : lam ≤ Λ) (hH : 0 ≤ H)
    {r R α β a b : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hα : α < a) (hab : a ≤ b) (hβ : b < β)
    (A : E → E →L[ℝ] E) (hA : Ql ℝ ∞ A (Metric.ball 0 R))
    (hsym : ∀ x ∈ Metric.ball 0 R, ∀ v w,
      inner ℝ (A x v) w = inner ℝ v (A x w))
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ v,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v) ∧ inner ℝ v (A x v) ≤ Λ * ‖v‖ ^ 2)
    (aru : ∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R,
      ‖A x - A y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 0 ≤ B → ∀ f : E × ℝ → ℝ,
      Ql ℝ ∞ f (Metric.ball 0 R ×ˢ Ioo α β) →
      (∀ x ∈ Metric.ball 0 R, ∀ t ∈ Ioo α β,
        azY f (x, t) = Kernel.a0t (a8R (A x))
          (ajI (ajI f) (x, t))) →
      (∀ x ∈ Metric.ball 0 R, ∀ t ∈ Ioo α β, |f (x, t)| ≤ B) →
      ∀ p ∈ Metric.closedBall (0 : E) r ×ˢ Icc a b,
        ‖iteratedFDeriv ℝ m f p‖ ≤ C * B := by
  choose C hC hbound using fun i j : ℕ => tjh
    aq3 cY2 hH hr hrR hα hab hβ A hA hsym hell aru i j
  let Q : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), C i (m - i)
  have hQ : 0 < Q := by
    have hs : 0 ≤ ∑ i ∈ Finset.range (m + 1), C i (m - i) :=
      Finset.sum_nonneg (fun i _ => (hC i (m - i)).le)
    dsimp [Q]
    linarith
  refine ⟨2 ^ m * Q, by positivity, ?_⟩
  intro B hB f hf alz hvalue p hp
  have hpU : p ∈ Metric.ball 0 R ×ˢ Ioo α β :=
    ⟨hp.1.trans_lt hrR, hα.trans_le hp.2.1, hp.2.2.trans_lt hβ⟩
  apply (tjb
    (Metric.isOpen_ball.prod isOpen_Ioo) hf m p hpU (B := Q * B) ?_).trans_eq
      (mul_assoc _ _ _).symm
  intro i j hij
  apply (hbound i j B hB f hf alz hvalue p.1 hp.1 p.2 hp.2).trans
  apply mul_le_mul_of_nonneg_right _ hB
  have hji : j = m - i := by omega
  rw [hji]
  exact (Finset.single_le_sum (fun l _ => (hC l (m - l)).le)
    (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)
end Poincare.acI.Interior
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def aiZ (D : aO g) (f : M → ℝ) (x : M) : ℝ :=
  g.inner x (D.gradient f x) (D.gradient f x)
def aGW (D : aO g) (f : M → ℝ) (x : M) :
    Qc (𝓡 n) x :=
  (Real.sqrt (D.aiZ f x))⁻¹ • D.gradient f x
def dL8 (D : aO g) (f : M → ℝ) (x : M)
    (v : Qc (𝓡 n) x) : Qc (𝓡 n) x :=
  v - (g.inner x (D.aGW f x) v) • D.aGW f x
def ocC (D : aO g) (f : M → ℝ) (x : M)
    (v w : Qc (𝓡 n) x) : ℝ :=
  D.k8 f x (D.dL8 f x v) (D.dL8 f x w) /
    Real.sqrt (D.aiZ f x)
def a3M (D : aO g) (f : M → ℝ) (x : M) : ℝ :=
  ∑ i, D.ocC f x (g.orthonormalBasis x i) (g.orthonormalBasis x i)
def cFX (D : aO g) (f : M → ℝ) (x : M) : ℝ :=
  (D.a3M f x) ^ 2 -
    ∑ i, ∑ j, (D.ocC f x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2
def eHi (D : aO g) (f : M → ℝ) (x : M) : ℝ :=
  D.cFX f x -
    D.e4 x (D.aGW f x) (D.aGW f x)
theorem gkY (D : aO g) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (D.aiZ f) :=
  D.bBL hf hf
theorem tyL (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hreg : 0 < D.aiZ f x) :
    D.cFX f x =
      ((D.laplacian f x) ^ 2 -
        (∑ i, ∑ j, (D.k8 f x
          (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2)) / D.aiZ f x -
        D.laplacian f x * g.inner x (D.gradient (D.aiZ f) x) (D.gradient f x) /
          (D.aiZ f x) ^ 2 +
        g.inner x (D.gradient (D.aiZ f) x) (D.gradient (D.aiZ f) x) /
          (2 * (D.aiZ f x) ^ 2) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := D.connection (D.gradient f) x
  have hA (v w : Qc (𝓡 n) x) : inner ℝ (A v) w = inner ℝ v (A w) := by
    change g.inner x (A v) w = g.inner x v (A w)
    rw [g.symm x v]
    exact (D.aHf (hf x) v w).symm.trans
      ((D.dL0 hf x v w).trans (D.aHf (hf x) w v))
  let q := D.aiZ f
  let r := Real.sqrt (q x)
  let v := D.gradient f x
  let u := r⁻¹ • v
  have hr : 0 < r := Real.sqrt_pos.2 hreg
  have hrq : r ^ 2 = q x := Real.sq_sqrt hreg.le
  have hu : inner ℝ u u = 1 := by
    change g.inner x (r⁻¹ • v) (r⁻¹ • v) = 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    change r⁻¹ * (r⁻¹ * q x) = 1
    rw [← hrq]
    field_simp
  have oR : D.gradient q x = (2 : ℝ) • A v := by
    apply (g.akx x).injective
    ext w
    rw [D.aha]
    change mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x w = _
    rw [D.emE (hf x), D.dL0 hf x w,
      D.aHf (hf x)]
    simp only [map_smul, smul_apply, smul_eq_mul, A, v]
  have afr := Poincare.LinearAlgebra.jek
    (g.orthonormalBasis x) A hA u hu
  have hinner (v w : Qc (𝓡 n) x) : inner ℝ v w = g.inner x v w := rfl
  simp only [hinner, A] at afr
  change
    (∑ i, D.k8 f x
      (g.orthonormalBasis x i - (g.inner x u (g.orthonormalBasis x i)) • u)
      (g.orthonormalBasis x i - (g.inner x u (g.orthonormalBasis x i)) • u) / r) ^ 2 -
      (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i - (g.inner x u (g.orthonormalBasis x i)) • u)
        (g.orthonormalBasis x j - (g.inner x u (g.orthonormalBasis x j)) • u) / r) ^ 2) =
    ((D.laplacian f x) ^ 2 -
      (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2)) / q x -
      D.laplacian f x * g.inner x (D.gradient q x) v / (q x) ^ 2 +
      g.inner x (D.gradient q x) (D.gradient q x) / (2 * (q x) ^ 2)
  simp_rw [div_pow, ← Finset.sum_div]
  rw [div_pow, ← sub_div]
  simp_rw [D.aHf (hf x)]
  rw [afr]
  have ab7 : D.laplacian f x = ∑ i, inner ℝ (A (g.orthonormalBasis x i))
      (g.orthonormalBasis x i) := D.g6h (hf x)
  simp only [hinner, A] at ab7
  rw [ab7, oR]
  simp only [u, map_smul, smul_apply, smul_eq_mul, A]
  rw [← hrq]
  field_simp
theorem jof (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hreg : 0 < D.aiZ f x) :
    D.a3M f x =
      (D.laplacian f x -
        g.inner x (D.gradient (D.aiZ f) x) (D.gradient f x) /
          (2 * D.aiZ f x)) / Real.sqrt (D.aiZ f x) := by
  have aJx := D.jej hf x hreg
  change D.a3M f x =
    (D.laplacian f x - D.k8 f x
      (D.aGW f x) (D.aGW f x)) /
      Real.sqrt (D.aiZ f x) at aJx
  rw [aJx]
  congr 2
  have mD : g.inner x (D.gradient (D.aiZ f) x) (D.gradient f x) =
      2 * D.k8 f x (D.gradient f x) (D.gradient f x) := by
    rw [D.aha]
    exact D.emE (hf x) _
  rw [mD]
  simp_rw [aGW, D.aHf (hf x)]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hs := Real.sq_sqrt hreg.le
  have hr := (Real.sqrt_pos.2 hreg).ne'
  field_simp [hreg.ne']
  rw [hs]
  ring
theorem tyM (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hreg : 0 < D.aiZ f x) :
    D.eHi f x =
      ((D.laplacian f x) ^ 2 +
        g.inner x (D.gradient (D.laplacian f) x) (D.gradient f x) -
        (1 / 2 : ℝ) * D.laplacian (D.aiZ f) x) / D.aiZ f x -
        D.laplacian f x * g.inner x (D.gradient (D.aiZ f) x) (D.gradient f x) /
          (D.aiZ f x) ^ 2 +
        g.inner x (D.gradient (D.aiZ f) x) (D.gradient (D.aiZ f) x) /
          (2 * (D.aiZ f x) ^ 2) := by
  have asQ (c : ℝ) (v : Qc (𝓡 n) x) :
      D.e4 x (c • v) (c • v) = c ^ 2 * D.e4 x v v := by
    unfold e4
    simp_rw [← D.bEt]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  unfold eHi
  rw [D.tyL hf x hreg, aGW, asQ]
  rw [inv_pow, Real.sq_sqrt hreg.le]
  have hb := D.d2w hf x
  change D.laplacian (D.aiZ f) x = _ at hb
  rw [← D.aha] at hb
  rw [hb]
  ring
theorem nNR (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qr (D.a3M f) {x | 0 < D.aiZ f x} := by
  have hq := D.gkY hf
  have hden : ∀ x ∈ {x | 0 < D.aiZ f x}, 2 * D.aiZ f x ≠ 0 :=
    fun x hx => mul_ne_zero (by norm_num) hx.ne'
  have yT : ∀ x ∈ {x | 0 < D.aiZ f x}, Real.sqrt (D.aiZ f x) ≠ 0 :=
    fun x hx => (Real.sqrt_pos.2 hx).ne'
  apply ContinuousOn.congr
    (((D.bir hf).continuousOn.sub
      ((D.bsj hq hf).continuousOn.div
        (continuous_const.mul hq.continuous).continuousOn hden)).div
          hq.continuous.sqrt.continuousOn yT)
  intro x hx
  exact D.jof hf x hx
theorem kG8 (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qr (D.eHi f) {x | 0 < D.aiZ f x} := by
  have hq := D.gkY hf
  have ab7 := D.bBM hf
  have hden : ∀ x ∈ {x | 0 < D.aiZ f x}, D.aiZ f x ≠ 0 :=
    fun x hx => hx.ne'
  have ocD : ∀ x ∈ {x | 0 < D.aiZ f x}, (D.aiZ f x) ^ 2 ≠ 0 :=
    fun x hx => pow_ne_zero _ (hden x hx)
  have tyN : ∀ x ∈ {x | 0 < D.aiZ f x}, 2 * (D.aiZ f x) ^ 2 ≠ 0 :=
    fun x hx => mul_ne_zero (by norm_num) (ocD x hx)
  have hc₁ : Continuous (fun x => (D.laplacian f x) ^ 2 +
      g.inner x (D.gradient (D.laplacian f) x) (D.gradient f x) -
      (1 / 2 : ℝ) * D.laplacian (D.aiZ f) x) :=
    ((ab7.continuous.pow 2).add (D.bsj ab7 hf)).sub
      (continuous_const.mul (D.bir hq))
  have hc₂ := ab7.continuous.mul (D.bsj hq hf)
  have hc₃ := D.bsj hq hq
  refine ContinuousOn.congr
    (((hc₁.continuousOn.div hq.continuous.continuousOn hden).sub
      (hc₂.continuousOn.div (hq.continuous.pow 2).continuousOn ocD)).add
      (hc₃.continuousOn.div
        (continuous_const.mul (hq.continuous.pow 2)).continuousOn tyN)) ?_
  intro x hx
  exact D.tyM hf x hx
end PoincareMT.aO
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [PreconnectedSpace M] [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] (g : RiemannianMetric n M)
theorem kND (D : aO g)
    (hcomplete : mC g) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (hsmooth : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.aiH γ)) (x : M) :
    g.inner x (D.gradient (g.aiH γ) x) (D.gradient (g.aiH γ) x) = 1 := by
  apply D.nXe
    hsmooth (g.gnM hγ)
  exact fun r hr => g.nXi hcomplete hγ x hr
theorem nXq (D : aO g)
    (hcomplete : mC g) (m5 : D.bKS) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (hsmooth : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.aiH γ))
    (ai3 : ∀ x, D.laplacian (g.aiH γ) x = 0)
    (x : M) (v : Qc (𝓡 n) x) :
    D.connection (D.gradient (g.aiH γ)) x v = 0 :=
  D.nXl hsmooth m5 ai3
    (g.kND D hcomplete hγ hsmooth) x v
theorem sVk (D : aO g)
    (hcomplete : mC g) (m5 : D.bKS) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (hsmooth : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.aiH γ))
    (ai3 : ∀ x, D.laplacian (g.aiH γ) x = 0)
    (x : M) (v w : Qc (𝓡 n) x) :
    D.k8 (g.aiH γ) x v w = 0 :=
  D.sVa hsmooth m5 ai3
    (g.kND D hcomplete hγ hsmooth) x v w
end PoincareMT.RiemannianMetric
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
universe u v
open PoincareMT
namespace Poincare.l9.Realization
theorem j4x {n : ℕ} {X : Type u} [Qb X]
    [T2Space X] [SecondCountableTopology X] (A : apE n X) :
    dGw.{u, v} (bYd A) dV5 where
  jZd := qlb A
  mnK := by
    intro C _ K L e f s hsK hsL source he hf t htK htL x
    exact zpO A K L e f s hsK hsL source he hf t htK htL x
  iGh := by
    intro C _ K L h e
    exact ⟨qlc dV5 K L h e, fun _ _ ↦ rfl⟩
  fgq := by
    intro C _ _ _ K L h e
    exact ⟨zpP dV5 K L h e, fun _ _ ↦ rfl⟩
  iGi := by
    intro C C' _ _ K e j hj
    exact ⟨qk7 e j hj, fun _ _ ↦ rfl⟩
  fgr := by
    intro C _ _ _ K e U
    exact ⟨zpE e U, fun _ _ ↦ rfl⟩
  iGj := by
    intro C _ _ _ K B J hsub ho hc e he
    let D : dGz (bYd A) K C := {
      index := B
      interval := J
      subset := hsub
      j4A := ho
      covers := hc
      cylinder := e
      agree := he
    }
    exact ⟨D.glued, D.zpK, D.zpL⟩
  d7P := by
    intro C _ _ _ K e
    exact ⟨mnL e⟩
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M]
theorem qlD (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (b : M) (t : (apO I).Point) (x : byu (n := n) b)
    (v : Qa ℝ (Fin n)) :
    cce (eX0 g I hg) t (aQI b x)
        (mfderiv (𝓡 n) (𝓡 n) (aQI b) x v) =
      cce (ezj (bDF g I hg) b) t x v := by
  apply Subtype.ext
  rw [f0r, f0r]
  have hs := (eX0 g I hg).smooth.comp
    (contMDiff_const.prodMk contMDiff_id : Qj (𝓡 n) (gI n) ∞
      (fun y : M ↦ (t, y)))
  exact (mfderiv_comp_apply x ((hs (aQI b x)).mdifferentiableAt (by simp))
    ((eym b x).mdifferentiableAt (by simp)) v).symm
theorem zqG (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (b : M) (t : (apO I).Point) (x : byu (n := n) b)
    (v w : Qa ℝ (Fin n)) :
    drh (eX0 g I hg) t (aQI b x)
        (mfderiv (𝓡 n) (𝓡 n) (aQI b) x v)
        (mfderiv (𝓡 n) (𝓡 n) (aQI b) x w) =
      (g t.val).inner (aQI b x)
        (mfderiv (𝓡 n) (𝓡 n) (aQI b) x v)
        (mfderiv (𝓡 n) (𝓡 n) (aQI b) x w) := by
  have hc := qkW (bDF g I hg) b t x v w
  change drh (ezj (bDF g I hg) b)
    (gNf I t.val) x v w = _ at hc
  rw [j4z] at hc
  calc
    _ = drh (ezj (bDF g I hg) b) t x v w := by
      rw [mbc, mbc,
        qlD, qlD]
      rfl
    _ = bTp g b (t.val, x.val) v w := hc
    _ = _ := by
      rw [gKE, gKE]
      rfl
theorem qlE (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (t : (apO I).Point) (x : M) (v w : Qa ℝ (Fin n)) :
    drh (eX0 g I hg) t x v w =
      (g t.val).inner x v w := by
  let y : byu (n := n) x :=
    ⟨chartAt (Qa ℝ (Fin n)) x x, mem_chart_target _ x⟩
  have hy : aQI x y = x :=
    (chartAt (Qa ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  let e := (ma7 x y).mfderivToContinuousLinearEquiv (by simp)
  have hv : mfderiv (𝓡 n) (𝓡 n) (aQI x) y (e.symm v) = v :=
    e.apply_symm_apply v
  have hw : mfderiv (𝓡 n) (𝓡 n) (aQI x) y (e.symm w) = w :=
    e.apply_symm_apply w
  have h := zqG g I hg x t y (e.symm v) (e.symm w)
  rw [hv, hw] at h
  exact hy ▸ h
noncomputable def zqH (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain) :
    aPa (eX0 g I hg) where
  metric := g
  smooth := hg
  abS := cce (eX0 g I hg)
  abS_eq := f0r (eX0 g I hg)
  ahN := fun t x v w ↦ (qlE g I hg t x v w).symm
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X]
theorem qlK (A : apE n X) (b : A.alS)
    (t : ℝ) (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA)
    (v : Qa ℝ (Fin n)) :
    c3F A t (cKJ (A.box b) t ht x)
        (ezn A b t ht x v) =
      bQq A b ((A.box b).tol9 (⟨t, ht⟩, x))
        ((arN (A.box b)).map_source (by simp [mnR])) v := by
  apply Subtype.ext
  rw [gNn, qlL,
    iGm, f2o]
theorem qlM (A : apE n X) (b : A.alS)
    (t : ℝ) (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA)
    (v w : Qa ℝ (Fin n)) :
    fqt A t (cKJ (A.box b) t ht x)
        (ezn A b t ht x v) (ezn A b t ht x w) =
      (A.box b).metric (t, x) v w := by
  change dGy A _
    (c3F A t _ (ezn A b t ht x v))
    (c3F A t _ (ezn A b t ht x w)) = _
  rw [qlK, qlK]
  change dGy A ((A.box b).tol9 (⟨t, ht⟩, x)) _ _ = _
  rw [iGo A b ((A.box b).tol9 (⟨t, ht⟩, x))
    ((arN (A.box b)).map_source (by simp [mnR]))]
  rw [fqo, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, f2o]
theorem zpu [T2Space X] [SecondCountableTopology X]
    (A : apE n X) (b : A.alS)
    (t : ℝ) (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA)
    (v w : EuclideanSpace ℝ (Fin n)) :
    letI := bhP A t
    (eXX A t).abN.inner (cKJ (A.box b) t ht x)
        (mfderiv (𝓡 n) (𝓡 n) (cKJ (A.box b) t ht) x v)
        (mfderiv (𝓡 n) (𝓡 n) (cKJ (A.box b) t ht) x w) =
      (A.box b).metric (t, x) v w :=
  qlM A b t ht x v w
end Poincare.l9.Realization
end
section
open Poincare.Manifold.kG.Plane
open Set
open scoped ContDiff BigOperators
namespace PoincareMT.M25.abJ
set_option maxHeartbeats 800000 in
theorem adld
    {E : Type*} [Qh E] [Qs ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (n : ℕ)
    (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    (q : ℝ → Polygon E (n + 2))
    (kx4 : ∀ j, Qp ℝ ∞ (fun t => q t j))
    (g1t : ∀ t, aq8 (q t) ∧ q t 0 = A ∧
      q t (Fin.last (n + 1)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
        X A < X (q t j) ∧ X (q t j) < X B)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    (dlH : ∀ t, |t| < ε → ∀ j, q t j ∈ segment ℝ A B)
    (gM1 : ∀ t, |t - 1| < ε → ∀ j, q t j ∈ segment ℝ A B) :
    ∃ ν : ℝ, 0 < ν ∧ ν < ε ∧ ∃ Q : ℝ × ℝ → Polygon E (n + 2),
      (∀ j, Qp ℝ ∞ (fun z => Q z j)) ∧
      (∀ s t, aq8 (Q (s, t)) ∧ Q (s, t) 0 = A ∧
        Q (s, t) (Fin.last (n + 1)) = B ∧
        ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
          X A < X (Q (s, t) j) ∧ X (Q (s, t) j) < X B) ∧
      (∀ s t, s ≤ 0 → Q (s, t) = q t) ∧
      (∀ s t, 1 ≤ s → Q (s, t) = Q (1, t)) ∧
      (∀ s t, t ≤ ν ∨ 1 - ν ≤ t → Q (s, t) = q t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, Q (1, t) j ∈ segment ℝ A B := by
  classical
  induction n generalizing ε with
  | zero =>
      refine ⟨ε / 2, half_pos hε, half_lt_self hε, (fun z => q z.2),
        (fun j => (kx4 j).comp contDiff_snd), (fun _ t => g1t t),
        (fun _ _ _ => rfl), (fun _ _ _ => rfl), (fun _ _ _ => rfl), ?_⟩
      intro t _ j
      fin_cases j
      · change q t 0 ∈ segment ℝ A B
        rw [(g1t t).2.1]
        exact left_mem_segment ℝ A B
      · change q t (Fin.last 1) ∈ segment ℝ A B
        rw [(g1t t).2.2.1]
        exact right_mem_segment ℝ A B
  | succ n ih =>
      have hflat : ∀ t, t ∈ Ioo (-ε) ε ∪ Ioo (1 - ε) (1 + ε) →
          ∀ j, q t j ∈ segment ℝ A B := by
        intro t ht j
        rcases ht with ht | ht
        · exact dlH t (abs_lt.mpr ht) j
        · exact gM1 t (by
            apply abs_lt.mpr
            constructor <;> linarith [ht.1, ht.2]) j
      obtain ⟨N, hN, c, ρ, ν₀, hρ, hρ', hν₀, hν₀ε, lV, P,
        hPs, hPg, hP0, hP1, ggK, admB, admC⟩ :=
        adma hdim A B X hAB q
          kx4 g1t hε hε' hflat
      let H : ℝ → Polygon E (n + 3) := fun t => P (1, t)
      have hHs (j : Fin (n + 3)) : Qp ℝ ∞ (fun t => H t j) :=
        (hPs j).comp (contDiff_const.prodMk contDiff_id)
      have hHg (t : ℝ) := hPg 1 t
      have admD (t : ℝ) (ht : t ∈ Ioo (-ε) ε ∪ Ioo (1 - ε) (1 + ε)) :
          ∀ j, H t j ∈ segment ℝ A B := admB 1 t ht
      have admE (i : Fin N) (t : ℝ)
          (ht : t ∈ Ioo ((i.val : ℝ) / N - ρ) (((i.val : ℝ) + 1) / N + ρ)) :
          H t (c i).castSucc.succ ∈ segment ℝ
            (H t ((finRotate (n + 3)).symm (c i).castSucc.succ))
            (H t (finRotate (n + 3) (c i).castSucc.succ)) := admC i t ht
      obtain ⟨η, hη, hηρ, J, hJs, hJg, hJ0, hJ1, rUL, admF, admG⟩ :=
        admt hdim A B X hAB hε hε'
          hN c hρ hρ' lV H hHs hHg admD admE
      let V : ℝ → Polygon E (n + 3) := fun t => J (1, t)
      have hVs (j : Fin (n + 3)) : Qp ℝ ∞ (fun t => V t j) :=
        (hJs j).comp (contDiff_const.prodMk contDiff_id)
      have hVg (t : ℝ) := hJg 1 t
      have rUM (k : Fin (N + 1)) (t : ℝ) (ht : |t - (k.val : ℝ) / N| < η) :
          ∀ j, V t j ∈ segment ℝ A B := admG k t ht
      have admH (i : Fin N) (s t : ℝ)
          (ht : t ∈ Ioo ((i.val : ℝ) / N - ρ) (((i.val : ℝ) + 1) / N + ρ)) :
          J (s, t) (c i).castSucc.succ ∈ segment ℝ
            (J (s, t) ((finRotate (n + 3)).symm (c i).castSucc.succ))
            (J (s, t) (finRotate (n + 3) (c i).castSucc.succ)) :=
        admF s t i ht
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      let a (i : Fin N) : ℝ := (i.val : ℝ) / N
      let b (i : Fin N) : ℝ := ((i.val + 1 : ℕ) : ℝ) / N
      have ha0 (i : Fin N) : 0 ≤ a i := by
        dsimp [a]
        positivity
      have hb1 (i : Fin N) : b i ≤ 1 := by
        dsimp [b]
        apply (div_le_one hNR).mpr
        exact_mod_cast i.isLt
      have hab (i : Fin N) : a i < b i := by
        dsimp [a, b]
        apply (div_lt_div_iff_of_pos_right hNR).mpr
        norm_num
      have hfa (i : Fin N) (t : ℝ) (ht : |t - a i| < η) :
          ∀ j, V t j ∈ segment ℝ A B := by
        have hk := rUM i.castSucc t (by simpa [a] using ht)
        simpa [V, a] using hk
      have hfb (i : Fin N) (t : ℝ) (ht : |t - b i| < η) :
          ∀ j, V t j ∈ segment ℝ A B := by
        have hk := rUM i.succ t (by simpa [b] using ht)
        simpa [V, b] using hk
      have hcell (i : Fin N) : ∃ σ : ℝ, 0 < σ ∧ σ < (b i - a i) / 4 ∧
          ∃ R : ℝ × ℝ → Polygon E (n + 3),
            (∀ j, Qp ℝ ∞ (fun z => R z j)) ∧
            (∀ s t, aq8 (R (s, t)) ∧ R (s, t) 0 = A ∧
              R (s, t) (Fin.last (n + 2)) = B ∧
              ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
                X A < X (R (s, t) j) ∧ X (R (s, t) j) < X B) ∧
            (∀ s t, s ≤ 0 → R (s, t) = V t) ∧
            (∀ s t, 1 ≤ s → R (s, t) = R (1, t)) ∧
            (∀ s t, t ≤ a i + σ ∨ b i - σ ≤ t → R (s, t) = V t) ∧
            ∀ t ∈ Icc (a i) (b i), ∀ j, R (1, t) j ∈ segment ℝ A B := by
        apply admI A B X hAB ih V
          (c i) hVs hVg (hab i) hρ hη
        · intro t ht
          exact admH i 1 t (by simpa [a, b] using ht)
        · exact hfa i
        · exact hfb i
      choose σ hσ hσh R hRs hRg hR0 hR1 gLQ nr9 using hcell
      let S : Finset ℝ := insert ν₀ (insert (ε / 8) (Finset.univ.image σ))
      have hS : S.Nonempty := ⟨ν₀, Finset.mem_insert_self _ _⟩
      have aAO (x : ℝ) (hx : x ∈ S) : 0 < x := by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hν₀
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · positivity
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact hσ i
      let ν : ℝ := S.min' hS / 2
      have admJ : 0 < ν := by
        dsimp [ν]
        exact half_pos (aAO _ (Finset.min'_mem _ _))
      have rUN : ν < ν₀ := by
        dsimp [ν]
        exact (half_lt_self (aAO _ (Finset.min'_mem _ _))).trans_le
          (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      have i7e : ν < ε / 8 := by
        dsimp [ν]
        exact (half_lt_self (aAO _ (Finset.min'_mem _ _))).trans_le
          (Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_insert_self (ε / 8) (Finset.univ.image σ))))
      have hνσ (i : Fin N) : ν < σ i := by
        dsimp [ν]
        have hmem : σ i ∈ S := Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨i, Finset.mem_univ _, rfl⟩))
        exact (half_lt_self (aAO _ (Finset.min'_mem _ _))).trans_le
          (Finset.min'_le _ _ hmem)
      have hνε : ν < ε := lt_of_lt_of_le i7e (by linarith)
      have aIG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          ∃ i : Fin N, t ∈ Icc (a i) (b i) := by
        let τ : Fin (N + 1) → ℝ := fun k => (k.val : ℝ) / N
        have hτ0 : τ 0 = 0 := by simp [τ]
        have hτN : τ (Fin.last N) = 1 := by
          dsimp [τ]
          exact div_self (ne_of_gt hNR)
        obtain ⟨i, hi⟩ := msd hN τ (x := t) (by
          simpa [hτ0, hτN] using ht)
        refine ⟨i, ?_⟩
        simpa [a, b, τ] using hi
      let C : ℝ × ℝ → Polygon E (n + 3) := fun z =>
        ⟨fun j => V z.2 j + ∑ i : Fin N, (R i z j - V z.2 j)⟩
      have rUO (i : Fin N) (s t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
          C (s, t) = R i (s, t) := by
        apply congrArg Polygon.mk
        funext j
        change V t j + ∑ k : Fin N, (R k (s, t) j - V t j) = R i (s, t) j
        rw [Finset.sum_eq_single i]
        · abel
        · intro k _ hki
          have e3G : i.val ≠ k.val := fun hv => hki (Fin.ext hv.symm)
          rcases lt_or_gt_of_ne e3G with hik | hki'
          · have hnum : i.val + 1 ≤ k.val := Nat.succ_le_of_lt hik
            have nse : ((i.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hnum
            have hbk : b i ≤ a k := by
              dsimp [a, b]
              exact (div_le_div_iff_of_pos_right hNR).mpr nse
            rw [gLQ k s t (Or.inl (by linarith [ht.2, hbk, hσ k]))]
            simp
          · have hnum : k.val + 1 ≤ i.val := Nat.succ_le_of_lt hki'
            have nse : ((k.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hnum
            have hbk : b k ≤ a i := by
              dsimp [a, b]
              exact (div_le_div_iff_of_pos_right hNR).mpr nse
            rw [gLQ k s t (Or.inr (by linarith [ht.1, hbk, hσ k]))]
            simp
        · simp
      have rUP (s t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) : C (s, t) = V t := by
        apply congrArg Polygon.mk
        funext j
        change V t j + ∑ k : Fin N, (R k (s, t) j - V t j) = V t j
        have hz : ∑ k : Fin N, (R k (s, t) j - V t j) = 0 :=
          Finset.sum_eq_zero (fun k _ => by
            rw [gLQ k s t]
            · simp
            · rcases ht with ht | ht
              · exact Or.inl (by linarith [ha0 k, hσ k])
              · exact Or.inr (by linarith [hb1 k, hσ k]))
        rw [hz, add_zero]
      have hCg (s t : ℝ) : aq8 (C (s, t)) ∧
          C (s, t) 0 = A ∧ C (s, t) (Fin.last (n + 2)) = B ∧
          ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
            X A < X (C (s, t) j) ∧ X (C (s, t) j) < X B := by
        by_cases ht : t ∈ Icc (0 : ℝ) 1
        · obtain ⟨i, hi⟩ := aIG t ht
          rw [rUO i s t hi]
          exact hRg i s t
        · by_cases ht0 : t < 0
          · rw [rUP s t (Or.inl (le_of_lt ht0))]
            exact hVg t
          · have ht1 : 1 < t := by
              exact lt_of_not_ge (fun h => ht ⟨by linarith, h⟩)
            rw [rUP s t (Or.inr (le_of_lt ht1))]
            exact hVg t
      have hCs (j : Fin (n + 3)) : Qp ℝ ∞ (fun z => C z j) := by
        exact ((hVs j).comp contDiff_snd).add (ContDiff.sum (fun i _ =>
          (hRs i j).sub ((hVs j).comp contDiff_snd)))
      have hC0 (s t : ℝ) (hs : s ≤ 0) : C (s, t) = V t := by
        apply congrArg Polygon.mk
        funext j
        change V t j + ∑ k : Fin N, (R k (s, t) j - V t j) = V t j
        have hz : ∑ k : Fin N, (R k (s, t) j - V t j) = 0 :=
          Finset.sum_eq_zero (fun k _ => by rw [hR0 k s t hs, sub_self])
        rw [hz, add_zero]
      have hC1 (s t : ℝ) (hs : 1 ≤ s) : C (s, t) = C (1, t) := by
        apply congrArg Polygon.mk
        funext j
        change V t j + ∑ k : Fin N, (R k (s, t) j - V t j) =
          V t j + ∑ k : Fin N, (R k (1, t) j - V t j)
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [hR1 k s t hs]
      have admK (s t : ℝ) (ht : t ≤ ν ∨ 1 - ν ≤ t) : C (s, t) = V t := by
        apply congrArg Polygon.mk
        funext j
        change V t j + ∑ k : Fin N, (R k (s, t) j - V t j) = V t j
        have hz : ∑ k : Fin N, (R k (s, t) j - V t j) = 0 :=
          Finset.sum_eq_zero (fun k _ => by
            rw [gLQ k s t]
            · simp
            · rcases ht with ht | ht
              · exact Or.inl (by linarith [ha0 k, hνσ k])
              · exact Or.inr (by linarith [hb1 k, hνσ k]))
        rw [hz, add_zero]
      have admL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          ∀ j, C (1, t) j ∈ segment ℝ A B := by
        obtain ⟨i, hi⟩ := aIG t ht
        rw [rUO i 1 t hi]
        exact nr9 i t hi
      let Q : ℝ × ℝ → Polygon E (n + 3) := fun z =>
        ⟨fun j => P (3 * z.1, z.2) j + J (3 * z.1 - 1, z.2) j +
          C (3 * z.1 - 2, z.2) j - H z.2 j - V z.2 j⟩
      have d9e (j : Fin (n + 3)) :
          Qp ℝ ∞ (fun z : ℝ × ℝ => P (3 * z.1, z.2) j) := by
        exact (hPs j).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
      have admM (j : Fin (n + 3)) :
          Qp ℝ ∞ (fun z : ℝ × ℝ => J (3 * z.1 - 1, z.2) j) := by
        exact (hJs j).comp
          (((contDiff_const.mul contDiff_fst).sub
            (contDiff_const : Qp ℝ ∞ (fun _ : ℝ × ℝ => (1 : ℝ)))).prodMk
            contDiff_snd)
      have kgy (j : Fin (n + 3)) :
          Qp ℝ ∞ (fun z : ℝ × ℝ => C (3 * z.1 - 2, z.2) j) := by
        exact (hCs j).comp
          (((contDiff_const.mul contDiff_fst).sub
            (contDiff_const : Qp ℝ ∞ (fun _ : ℝ × ℝ => (2 : ℝ)))).prodMk
            contDiff_snd)
      have jXM (j : Fin (n + 3)) :
          Qp ℝ ∞ (fun z : ℝ × ℝ => H z.2 j) :=
        (hHs j).comp contDiff_snd
      have hVcomp (j : Fin (n + 3)) :
          Qp ℝ ∞ (fun z : ℝ × ℝ => V z.2 j) :=
        (hVs j).comp contDiff_snd
      have hQs (j : Fin (n + 3)) : Qp ℝ ∞ (fun z => Q z j) := by
        exact (((d9e j).add (admM j)).add (kgy j)).sub (jXM j) |>.sub
          (hVcomp j)
      have ggI (s t : ℝ) (hs : s ≤ 1 / 3) :
          Q (s, t) = P (3 * s, t) := by
        apply congrArg Polygon.mk
        funext j
        change P (3 * s, t) j + J (3 * s - 1, t) j + C (3 * s - 2, t) j -
          H t j - V t j = P (3 * s, t) j
        rw [hJ0 _ _ (by linarith), hC0 _ _ (by linarith)]
        abel
      have admN (s t : ℝ) (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 3) :
          Q (s, t) = J (3 * s - 1, t) := by
        apply congrArg Polygon.mk
        funext j
        change P (3 * s, t) j + J (3 * s - 1, t) j + C (3 * s - 2, t) j -
          H t j - V t j = J (3 * s - 1, t) j
        rw [hP1 _ _ (by linarith), hC0 _ _ (by linarith)]
        abel
      have kx5 (s t : ℝ) (hs : 2 / 3 ≤ s) :
          Q (s, t) = C (3 * s - 2, t) := by
        apply congrArg Polygon.mk
        funext j
        change P (3 * s, t) j + J (3 * s - 1, t) j + C (3 * s - 2, t) j -
          H t j - V t j = C (3 * s - 2, t) j
        rw [hP1 _ _ (by linarith), hJ1 _ _ (by linarith)]
        abel
      have hQg (s t : ℝ) : aq8 (Q (s, t)) ∧
          Q (s, t) 0 = A ∧ Q (s, t) (Fin.last (n + 2)) = B ∧
          ∀ j, j ≠ 0 → j ≠ Fin.last (n + 2) →
            X A < X (Q (s, t) j) ∧ X (Q (s, t) j) < X B := by
        by_cases hs : s ≤ 1 / 3
        · rw [ggI s t hs]
          exact hPg (3 * s) t
        · by_cases hs' : s ≤ 2 / 3
          · rw [admN s t (le_of_not_ge hs) hs']
            exact hJg (3 * s - 1) t
          · rw [kx5 s t (le_of_not_ge hs')]
            exact hCg (3 * s - 2) t
      have hQ0 (s t : ℝ) (hs : s ≤ 0) : Q (s, t) = q t := by
        apply congrArg Polygon.mk
        funext j
        change P (3 * s, t) j + J (3 * s - 1, t) j + C (3 * s - 2, t) j -
          H t j - V t j = q t j
        rw [hP0 _ _ (by linarith), hJ0 _ _ (by linarith), hC0 _ _ (by linarith)]
        abel
      have hQ1 (s t : ℝ) (hs : 1 ≤ s) : Q (s, t) = Q (1, t) := by
        rw [kx5 s t (by linarith), kx5 1 t (by norm_num)]
        have hst : 1 ≤ 3 * s - 2 := by linarith
        rw [hC1 _ _ hst]
        norm_num
      have ecO (s t : ℝ) (ht : t ≤ ν ∨ 1 - ν ≤ t) : Q (s, t) = q t := by
        apply congrArg Polygon.mk
        funext j
        change P (3 * s, t) j + J (3 * s - 1, t) j + C (3 * s - 2, t) j -
          H t j - V t j = q t j
        have admO : P (3 * s, t) = q t := ggK _ _ (by
          rcases ht with ht | ht
          · exact Or.inl (by linarith [rUN])
          · exact Or.inr (by linarith [rUN]))
        have admP : J (3 * s - 1, t) = H t := rUL _ _ (by
          rcases ht with ht | ht
          · exact Or.inl (by linarith [i7e])
          · exact Or.inr (by linarith [i7e]))
        have admQ : V t = H t := by
          change J (1, t) = H t
          exact rUL 1 t (by
            rcases ht with ht | ht
            · exact Or.inl (by linarith [i7e])
            · exact Or.inr (by linarith [i7e]))
        rw [admO, admP, admK _ _ ht, admQ]
        abel
      have dKT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin (n + 3)) :
          Q (1, t) j ∈ segment ℝ A B := by
        rw [kx5 1 t (by norm_num)]
        rw [show (3 : ℝ) * 1 - 2 = 1 by norm_num]
        exact admL t ht j
      refine ⟨ν, admJ, hνε, Q, hQs, hQg, hQ0, hQ1, ecO, dKT⟩
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
def ee4 (v : E3) : Opens E3 :=
  ⟨{y | 0 < inner Real v y}, isOpen_lt continuous_const (innerSL Real v).continuous⟩
private theorem mtg {v : E3}
    (y : ee4 v) : (y : E3) ≠ 0 := by
  intro h
  have hy := y.property
  change 0 < inner Real v (y : E3) at hy
  simp only [h, inner_zero_right, lt_self_iff_false] at hy
def zHQ {v : E3} (hv : ‖v‖ = 1) :
    Diffeomorph 𝓘(Real, Hemisphere.Plane v × Real) (𝓡 3)
      (Hemisphere.Plane v × Real) (ee4 v) ∞ := by
  let f : Hemisphere.Plane v × Real → ee4 v := fun z =>
    ⟨Real.exp z.2 • (Hemisphere.toSphere hv z.1 : E3), by
      change 0 < inner Real v (Real.exp z.2 • (Hemisphere.toSphere hv z.1 : E3))
      rw [inner_smul_right]
      exact mul_pos (Real.exp_pos _) (Hemisphere.toSphere_mem_hemisphere hv _)⟩
  let g : ee4 v → Hemisphere.Plane v × Real := fun y =>
    ((inner Real v (y : E3))⁻¹ • (Hemisphere.Plane v).orthogonalProjectionOnto (y : E3),
      Real.log ‖(y : E3)‖)
  have zHR (z : Hemisphere.Plane v × Real) : ‖(f z : E3)‖ = Real.exp z.2 := by
    simp [f, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hleft : Function.LeftInverse g f := by
    rintro ⟨x, t⟩
    apply Prod.ext
    · change (inner Real v (Real.exp t • (Hemisphere.toSphere hv x : E3)))⁻¹ •
        (Hemisphere.Plane v).orthogonalProjectionOnto
          (Real.exp t • (Hemisphere.toSphere hv x : E3)) = x
      rw [inner_smul_right, map_smul, mul_inv_rev, smul_smul]
      have hc : (inner Real v (Hemisphere.toSphere hv x : E3))⁻¹ *
          (Real.exp t)⁻¹ * Real.exp t = (inner Real v (Hemisphere.toSphere hv x : E3))⁻¹ := by
        rw [mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero t), mul_one]
      rw [hc]
      exact Hemisphere.qnv hv x
    · change Real.log ‖(f (x, t) : E3)‖ = t
      rw [zHR, Real.log_exp]
  have hright : Function.RightInverse g f := by
    intro y
    have hy : 0 < inner Real v (y : E3) := y.property
    have hyn : 0 < ‖(y : E3)‖ := norm_pos_iff.mpr (mtg y)
    have hsplit : (y : E3) = inner Real v (y : E3) • v +
        ((Hemisphere.Plane v).orthogonalProjectionOnto (y : E3) : E3) := by
      nth_rw 1 [← ((Real ∙ v).starProjection_add_starProjection_orthogonal (y : E3))]
      rw [Submodule.starProjection_unit_singleton Real hv (y : E3)]
      rfl
    have heq : (((g y).1 : Hemisphere.Plane v) : E3) + v =
        (inner Real v (y : E3))⁻¹ • (y : E3) := by
      nth_rw 2 [hsplit]
      simp only [g, Submodule.coe_smul, smul_add, smul_smul,
        inv_mul_cancel₀ hy.ne', one_smul]
      exact add_comm _ _
    apply Subtype.ext
    change Real.exp (Real.log ‖(y : E3)‖) •
      (‖(((g y).1 : Hemisphere.Plane v) : E3) + v‖⁻¹ •
        ((((g y).1 : Hemisphere.Plane v) : E3) + v)) = (y : E3)
    rw [Real.exp_log hyn, heq, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hy, mul_inv_rev, inv_inv, smul_smul, smul_smul]
    have hc : ‖(y : E3)‖ * (‖(y : E3)‖⁻¹ * inner Real v (y : E3)) *
        (inner Real v (y : E3))⁻¹ = 1 := by field_simp
    rw [hc, one_smul]
  have hf : Qj 𝓘(Real, Hemisphere.Plane v × Real) (𝓡 3) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff (ee4 v) f).mp
    exact ((Real.contDiff_exp.comp contDiff_snd).smul
      ((Hemisphere.moV hv).comp contDiff_fst)).contMDiff
  have hg : Qj (𝓡 3) 𝓘(Real, Hemisphere.Plane v × Real) ∞ g := by
    have hi : Qj (𝓡 3) 𝓘(Real, Real) ∞
        (fun y : ee4 v => inner Real v (y : E3)) :=
      (innerSL Real v).contMDiff.comp contMDiff_subtype_val
    have hp : Qj (𝓡 3) 𝓘(Real, Hemisphere.Plane v) ∞
        (fun y : ee4 v =>
          (Hemisphere.Plane v).orthogonalProjectionOnto (y : E3)) :=
      (Hemisphere.Plane v).orthogonalProjectionOnto.contMDiff.comp contMDiff_subtype_val
    have hn : Qj (𝓡 3) 𝓘(Real, Real) ∞
        (fun y : ee4 v => ‖(y : E3)‖) := by
      intro y
      exact (contDiffAt_norm Real (mtg y)).contMDiffAt.comp
        y (contMDiff_subtype_val y)
    have hl : Qj (𝓡 3) 𝓘(Real, Real) ∞
        (fun y : ee4 v => Real.log ‖(y : E3)‖) := by
      intro y
      exact (Real.contDiffAt_log.mpr
        (norm_ne_zero_iff.mpr (mtg y))).contMDiffAt.comp y (hn y)
    have h := ((hi.inv₀ (fun y => ne_of_gt y.property)).smul hp).prodMk hl
    rw [← modelWithCornersSelf_prod] at h
    rw [chartedSpaceSelf_prod] at h
    exact h
  exact ⟨⟨f, g, hleft, hright⟩, hf, hg⟩
def fri {v : E3} (hv : ‖v‖ = 1) :
    Diffeomorph (𝓡 3) 𝓘(Real, Hemisphere.Plane v × Real)
      (ee4 v) (Hemisphere.Plane v × Real) ∞ :=
  (zHQ hv).symm
@[simp] theorem zHS {v : E3} (hv : ‖v‖ = 1)
    (z : Hemisphere.Plane v × Real) :
    ((fri hv).symm z : E3) =
      Real.exp z.2 • (Hemisphere.toSphere hv z.1 : E3) := rfl
@[simp] theorem afuZ {v : E3} (hv : ‖v‖ = 1)
    (x : Hemisphere.Plane v) :
    ((fri hv).symm (x, 0) : E3) = Hemisphere.toSphere hv x := by
  simp
@[simp] theorem qtF {v : E3} (hv : ‖v‖ = 1)
    (z : Hemisphere.Plane v × Real) :
    ‖((fri hv).symm z : E3)‖ = Real.exp z.2 := by
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
end Poincare.Manifold.kG
end
end
section
open Set
namespace Geometry
theorem gWn
    {E : Type*} [Qh E] [Qs ℝ E]
    [FiniteDimensional ℝ E]
    (h : Qf E E) (hh : h ∈ jz E)
    {x : E} (hx : x ∈ h.source) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ x ∈ interior K.space ∧ K.space ⊆ h.source ∧
      K.n9 h ∧ InjOn h K.space ∧
      ∀ (s t u : Finset E), s ∈ K.faces → t ∈ K.faces → u ∈ K.faces →
        s.card = Module.finrank ℝ E → t.card = Module.finrank ℝ E + 1 →
        u.card = Module.finrank ℝ E + 1 → s ⊆ t → s ⊆ u → t ≠ u →
        ∀ A B : E →ᴬ[ℝ] E,
          EqOn h A (convexHull ℝ (t : Set E)) →
          EqOn h B (convexHull ℝ (u : Set E)) →
          LinearMap.det A.toAffineMap.linear ≠ 0 ∧
            LinearMap.det B.toAffineMap.linear ≠ 0 ∧
            0 < LinearMap.det A.toAffineMap.linear *
              LinearMap.det B.toAffineMap.linear := by
  obtain ⟨K, hK, hxK, hsource, oA⟩ :=
    ((aTW E h).mp hh).1 x hx
  have hinj : InjOn h K.space := h.injOn.mono hsource
  refine ⟨K, hK, hxK, hsource, oA, hinj, ?_⟩
  intro s t u hs ht hu hsc htc huc hst hsu htu A B hA hB
  exact oA.rfh hinj
    hs ht hu hsc htc huc hst hsu htu A B hA hB
end Geometry
end
