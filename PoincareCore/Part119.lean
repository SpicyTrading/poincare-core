/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.PartitionOfUnity
import PoincareCore.Part115
import PoincareCore.Part116
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContDiffOn
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => HasDerivAt
local notation:max "Qg" => ContDiff
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => HasCompactSupport
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => IsManifold
local notation:max "Ql" => ContDiffAt
local notation:max "Qm" => IsCompact
local notation:max "Qn" => DifferentiableAt
local notation:max "Qo" => OpenPartialHomeomorph
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => ContMDiffAt
local notation:max "Qr" => NormedSpace
local notation:max "Qs" => ContinuousOn
local notation:max "Qt" => Continuous
local notation:max "Qu" => ContMDiff
local notation:max "Qv" => Diffeomorph
local notation:max "Qw" => BorelSpace
local notation:max "Qx" => InnerProductSpace
local notation:max "Qy" => MDifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X] [T2Space X] [RegularSpace X]
theorem aeS9
    {X : Type u} [Qb X] [T2Space X] [RegularSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    {CI2 CP2 CU2 CI3 CP3 : ModuleCat.{u} Int}
    {HI1 HP1 HU1 HI0 HP0 : ModuleCat.{u} Int}
    (d2h : CI2 ⟶ CP2) (dwN : CP2 ⟶ CU2) (dwO : CU2 ⟶ CI3)
    (cFS : CI3 ⟶ CP3)
    (e8e : HI1 ⟶ HP1) (d2k : HP1 ⟶ HU1) (dLQ : HU1 ⟶ HI0)
    (djm : HI0 ⟶ HP0)
    (d2I : CI2 ⟶ HI1) (cXR : CP2 ⟶ HP1) (cNR : CU2 ⟶ HU1)
    (d3I : CI3 ⟶ HI0) (b8I : CP3 ⟶ HP0)
    (hC0 : ∀ a : CI2, dwN (d2h a) = 0)
    (hH1 : ∀ y : HU1, djm (dLQ y) = 0)
    (nKp : ∀ a : CI2, cXR (d2h a) = e8e (d2I a))
    (kEV : ∀ v : CP2, cNR (dwN v) = d2k (cXR v))
    (kEW : ∀ x : CU2, dLQ (cNR x) = -d3I (dwO x))
    (jdm : ∀ z : CI3, b8I (cFS z) = djm (d3I z))
    (jdn : ∀ x : CU2, dwO x = 0 → ∃ y, dwN y = x)
    (nKq : ∀ z : CI3, cFS z = 0 → ∃ x, dwO x = z)
    (nKr : ∀ y : HU1, dLQ y = 0 → ∃ w, d2k w = y)
    (jdo : ∀ w : HP1, d2k w = 0 → ∃ z, e8e z = w)
    [IsIso d2I] [IsIso cXR] [IsIso d3I] [IsIso b8I] :
    IsIso cNR := by
  have _ := hU
  have _ := hV
  apply aeTo d2h dwN dwO cFS
    e8e d2k dLQ djm d2I cXR cNR d3I b8I
    hC0 hH1 nKp kEV kEW jdm jdn nKq
    nKr jdo
  · apply (ModuleCat.epi_iff_surjective _).mp
    infer_instance
  · apply (ModuleCat.epi_iff_surjective _).mp
    infer_instance
  · apply (ModuleCat.mono_iff_injective _).mp
    infer_instance
  · apply (ModuleCat.epi_iff_surjective _).mp
    infer_instance
  · apply (ModuleCat.mono_iff_injective _).mp
    infer_instance
  · apply (ModuleCat.mono_iff_injective _).mp
    infer_instance
end Poincare.Topology
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type u} [Qb X] [T2Space X] [RegularSpace X]
theorem aeS6
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hDU : ∀ L : Set U, Qm L → aTK L 3)
    (hDV : ∀ L : Set V, Qm L → aTK L 3)
    (hDI : ∀ L : Set ↥(U ∩ V), Qm L → aTK L 3)
    (kE4 : ∀ L : Set ↥(U ∪ V), Qm L → aTK L 3)
    (cd3 : ∀ x : U, aiG ({x} : Set U) 3)
    (gkm : ∀ x : V, aiG ({x} : Set V) 3)
    (c6V : ∀ x : ↥(U ∩ V), aiG ({x} : Set ↥(U ∩ V)) 3)
    (jdu : ∀ x : ↥(U ∪ V), aiG ({x} : Set ↥(U ∪ V)) 3)
    (csl : ∀ x : U, ∃ W : Set U, IsOpen W ∧ x ∈ W ∧
      ∃ c : aiG W 3, ∀ y : U, ∀ hy : y ∈ W,
        ahH (singleton_subset_iff.mpr hy) 3 c = cd3 y)
    (g5E : ∀ x : V, ∃ W : Set V, IsOpen W ∧ x ∈ W ∧
      ∃ c : aiG W 3, ∀ y : V, ∀ hy : y ∈ W,
        ahH (singleton_subset_iff.mpr hy) 3 c = gkm y)
    (cEU : ∀ x : ↥(U ∩ V), ∃ W : Set ↥(U ∩ V), IsOpen W ∧ x ∈ W ∧
      ∃ c : aiG W 3, ∀ y : ↥(U ∩ V), ∀ hy : y ∈ W,
        ahH (singleton_subset_iff.mpr hy) 3 c = c6V y)
    (kE5 : ∀ x : ↥(U ∪ V), ∃ W : Set ↥(U ∪ V), IsOpen W ∧ x ∈ W ∧
      ∃ c : aiG W 3, ∀ y : ↥(U ∪ V), ∀ hy : y ∈ W,
        ahH (singleton_subset_iff.mpr hy) 3 c = jdu y)
    (nKb : Epi (bJW hDU cd3 csl))
    (nKc : Epi (bJW hDV gkm g5E))
    (jda : IsIso (a7q hDU cd3 csl))
    (eJI : IsIso (a7q hDV gkm g5E))
    (e8d : IsIso (a7q hDI c6V cEU))
    (aeUk :
      bJW kE4 jdu kE5 ≫
          cNL U V hU hV 1 =
        cFQ U V hU hV 1 ≫
          a7q hDI c6V cEU)
    (aeUl :
      a7q hDI c6V cEU ≫
          cdV U V 1 =
        cjW U V hU hV 2 ≫
          biprod.map (a7q hDU cd3 csl)
            (a7q hDV gkm g5E))
    (aeUm :
      b4c U V hU hV 1 ≫
          bJW kE4 jdu kE5 =
        biprod.map (bJW hDU cd3 csl)
            (bJW hDV gkm g5E) ≫
          b39 U V 2)
    (e94 : ∀ y, cNL U V hU hV 1 y = 0 →
      ∃ w, (b39 U V 2).hom w = y) :
    Epi (bJW kE4 jdu kE5) := by
  let g5B := cFQ U V hU hV 1
  let g5C := cjW U V hU hV 2
  let kE3 := b4c U V hU hV 1
  let aOs := cNL U V hU hV 1
  let car := cdV U V 1
  let cti := b39 U V 2
  let d1U := bJW hDU cd3 csl
  let d1V := bJW hDV gkm g5E
  let d2U := a7q hDU cd3 csl
  let d2V := a7q hDV gkm g5E
  let d2I := a7q hDI c6V cEU
  let g5D := bJW kE4 jdu kE5
  have nKD : ∀ z, g5C z = 0 → ∃ x, g5B x = z := by
    intro z hz
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (sk3 U V hU hV 1) z hz
    exact ⟨x, hx⟩
  have nKE : ∀ y, aOs y = 0 → ∃ w, cti.hom w = y := by
    intro y hy
    exact e94 y hy
  let : Epi d1U := nKb
  let : Epi d1V := nKc
  let : IsIso d2U := jda
  let : IsIso d2V := eJI
  let : IsIso d2I := e8d
  have nKF : Function.Injective (biprod.map d2U d2V) := by
    apply (ModuleCat.mono_iff_injective _).mp
    infer_instance
  have aeUn : Function.Surjective d2I := by
    apply (ModuleCat.epi_iff_surjective _).mp
    infer_instance
  have aeUo : Function.Surjective d1U :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have aeUp : Function.Surjective d1V :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  apply (ModuleCat.epi_iff_surjective _).mpr
  apply aeUc g5B g5C kE3 aOs car cti
    d1U d1V d2U d2V d2I g5D
  · exact aeUk
  · exact aeUl
  · exact aeUm
  · exact (gjH U V hU hV 1)
  · exact nKD
  · exact nKE
  · exact nKF
  · exact aeUn
  · exact aeUo
  · exact aeUp
end Poincare.Topology
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.ODE.Plane
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "v₀" => (!₂[(1 : ℝ), 0] : E₂)
theorem qCL
    {V : E₂ → E₂} (hV : Qg ℝ ∞ V) {γ : ℝ → E₂}
    (hγ : ∀ t, Qf γ (V (γ t)) t) {R a : ℝ}
    (hfix : ∀ x : E₂, R ≤ x 0 → V x = v₀) (ha : R ≤ γ a 0) :
    ∀ t ≥ 0, γ (a + t) = γ a + t • v₀ := by
  intro t ht
  have hα (s : ℝ) (_hs : s ∈ Icc 0 t) :
      Qf (fun u => γ (a + u)) (V (γ (a + s))) s := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hγ (a + s)).scomp s ((hasDerivAt_id s).const_add a)
  have hβ (s : ℝ) (hs : s ∈ Icc 0 t) :
      Qf (fun u => γ a + u • v₀) (V (γ a + s • v₀)) s := by
    rw [hfix _ (by simpa using (show R ≤ γ a 0 + s by linarith [hs.1]))]
    simpa using ((hasDerivAt_id s).smul_const v₀).const_add (γ a)
  have heq := Poincare.ODE.jbJ (hV.of_le (by simp)) hα hβ (by simp)
  exact heq ⟨ht, le_rfl⟩
theorem j87
    {V : E₂ → E₂} (hV : Qg ℝ ∞ V) {γ : ℝ → E₂}
    (hγ : ∀ t, Qf γ (V (γ t)) t) {L a : ℝ}
    (hfix : ∀ x : E₂, x 0 ≤ L → V x = v₀) (ha : γ a 0 ≤ L) :
    ∀ t ≥ 0, γ (a - t) = γ a - t • v₀ := by
  intro t ht
  have hα (s : ℝ) (_hs : s ∈ Icc 0 t) :
      Qf (fun u => γ (a - u)) (-V (γ (a - s))) s := by
    simpa only [Function.comp_def, neg_smul, one_smul, id_eq] using
      (hγ (a - s)).scomp s ((hasDerivAt_id s).const_sub a)
  have hβ (s : ℝ) (hs : s ∈ Icc 0 t) :
      Qf (fun u => γ a - u • v₀) (-V (γ a - s • v₀)) s := by
    rw [hfix _ (by simpa using (show γ a 0 - s ≤ L by linarith [hs.1]))]
    simpa using ((hasDerivAt_id s).smul_const v₀).const_sub (γ a)
  have heq := Poincare.ODE.jbJ (hV.neg.of_le (by simp)) hα hβ (by simp)
  exact heq ⟨ht, le_rfl⟩
private theorem sf4
    {V : E₂ → E₂} (hV : Qg ℝ ∞ V) {γ : ℝ → E₂}
    (hγ : ∀ t, Qf γ (V (γ t)) t) {B T a : ℝ}
    (hfix : ∀ x : E₂, x 1 ≤ B ∨ T ≤ x 1 → V x = v₀)
    (ha : γ a 1 ≤ B ∨ T ≤ γ a 1) :
    ∀ t, γ t = γ a + (t - a) • v₀ := by
  have hβ (s : ℝ) : Qf (fun u => γ a + (u - a) • v₀)
      (V (γ a + (s - a) • v₀)) s := by
    rw [hfix _ (by simpa using ha)]
    simpa using (((hasDerivAt_id s).sub_const a).smul_const v₀).const_add (γ a)
  have heq := Poincare.ODE.dsG isOpen_univ hV.contDiffOn
    isOpen_univ isPreconnected_univ
    (fun t _ => ⟨mem_univ _, hγ t⟩) (fun t _ => ⟨mem_univ _, hβ t⟩)
    (mem_univ a) (by simp)
  exact fun t => heq (mem_univ t)
theorem sf5
    {V : E₂ → E₂} (hV : Qg ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {L R B T : ℝ}
    (hfix : ∀ x : E₂,
      x 0 ≤ L ∨ R ≤ x 0 ∨ x 1 ≤ B ∨ T ≤ x 1 → V x = v₀)
    {γ : ℝ → E₂} (hγ : ∀ t, Qf γ (V (γ t)) t) :
    ∃! t : ℝ, γ t 0 = L := by
  have hleft : ∀ x : E₂, x 0 ≤ L → V x = v₀ :=
    fun x hx => hfix x (Or.inl hx)
  have hright : ∀ x : E₂, R ≤ x 0 → V x = v₀ :=
    fun x hx => hfix x (Or.inr (Or.inl hx))
  have aPC : ∀ x : E₂, x 1 ≤ B ∨ T ≤ x 1 → V x = v₀ :=
    fun x hx => hfix x (Or.inr (Or.inr hx))
  have hunique (a b : ℝ) (ha : γ a 0 = L) (hb : γ b 0 = L) : b = a := by
    rcases le_total a b with hab | hba
    · have heq := j87 hV hγ hleft hb.le (b - a) (sub_nonneg.mpr hab)
      have hx := congrArg (fun x : E₂ => x 0) heq
      simp only [sub_sub_cancel, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one, ha, hb] at hx
      linarith
    · have heq := j87 hV hγ hleft ha.le (a - b) (sub_nonneg.mpr hba)
      have hx := congrArg (fun x : E₂ => x 0) heq
      simp only [sub_sub_cancel, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one, ha, hb] at hx
      linarith
  suffices hexists : ∃ t : ℝ, γ t 0 = L by
    obtain ⟨a, ha⟩ := hexists
    exact ⟨a, ha, fun b hb => hunique a b ha hb⟩
  by_cases hstart : γ 0 0 ≤ L
  · let d : ℝ := L - γ 0 0
    have hd : 0 ≤ d := sub_nonneg.mpr hstart
    have hη (s : ℝ) (hs : s ∈ Icc 0 d) :
        Qf (fun u => γ 0 + u • v₀) (V (γ 0 + s • v₀)) s := by
      have hpos : (γ 0 + s • v₀) 0 ≤ L := by
        simpa using (show γ 0 0 + s ≤ L by dsimp [d] at hs; linarith [hs.2])
      rw [hleft _ hpos]
      simpa using ((hasDerivAt_id s).smul_const v₀).const_add (γ 0)
    have heq := Poincare.ODE.jbJ (hV.of_le (by simp))
      (fun s (_ : s ∈ Icc 0 d) => hγ s) hη (by simp)
    refine ⟨d, ?_⟩
    have hx := congrArg (fun x : E₂ => x 0) (heq ⟨hd, le_rfl⟩)
    simpa [d] using hx
  · have aeyf : L < γ 0 0 := lt_of_not_ge hstart
    have aJ1 (t : ℝ) :
        γ t 1 ∈ Icc (min B (γ 0 1)) (max T (γ 0 1)) := by
      by_cases htB : γ t 1 ≤ B
      · have heq := sf4 hV hγ aPC (Or.inl htB) 0
        have hy := congrArg (fun x : E₂ => x 1) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_zero, add_zero] at hy
        rw [← hy]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
      · by_cases htT : T ≤ γ t 1
        · have heq := sf4 hV hγ aPC (Or.inr htT) 0
          have hy := congrArg (fun x : E₂ => x 1) heq
          simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero, smul_zero, add_zero] at hy
          rw [← hy]
          exact ⟨min_le_right _ _, le_max_right _ _⟩
        · exact ⟨(min_le_left _ _).trans (le_of_not_ge htB),
            (le_of_not_ge htT).trans (le_max_left _ _)⟩
    have j4 (t : ℝ) (ht : 0 ≤ t) : γ (-t) 0 ≤ max R (γ 0 0) := by
      by_cases hx : R ≤ γ (-t) 0
      · have heq := qCL hV hγ hright hx t ht
        have hx' := congrArg (fun x : E₂ => x 0) heq
        simp only [neg_add_cancel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, mul_one] at hx'
        exact (show γ (-t) 0 ≤ γ 0 0 by linarith).trans (le_max_right _ _)
      · exact (le_of_not_ge hx).trans (le_max_left _ _)
    have acH : ∃ t ≥ 0, γ (-t) 0 < L := by
      by_contra! hbounded
      let box : Set E₂ := (fun p : ℝ × ℝ => (!₂[p.1, p.2] : E₂)) ''
        (Icc L (max R (γ 0 0)) ×ˢ Icc (min B (γ 0 1)) (max T (γ 0 1)))
      have hmap : Qt (fun p : ℝ × ℝ => (!₂[p.1, p.2] : E₂)) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        apply continuous_pi
        intro i
        fin_cases i <;> fun_prop
      have hcompact : Qm box := (isCompact_Icc.prod isCompact_Icc).image hmap
      have ano (t : ℝ) :
          Qf (fun s => γ (-s)) (-V (γ (-t))) t := by
        simpa only [Function.comp_def, neg_smul, one_smul] using
          (hγ (-t)).scomp t (hasDerivAt_neg t)
      apply aeyg hV.neg (fun x => neg_ne_zero.mpr (hne x))
        (fun t _ => ano t)
      apply hcompact.isBounded.subset
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(γ (-t) 0, γ (-t) 1),
        ⟨⟨hbounded t ht, j4 t ht⟩, aJ1 (-t)⟩, ?_⟩
      ext i
      fin_cases i <;> simp
    obtain ⟨t, ht, acH⟩ := acH
    have hγc : Qt γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
    have kSL : Qt (fun s => γ s 0) := (EuclideanSpace.proj 0).continuous.comp hγc
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc (neg_nonpos.mpr ht) kSL.continuousOn
      (show L ∈ Icc (γ (-t) 0) (γ 0 0) from ⟨acH.le, aeyf.le⟩)
    exact ⟨a, ha⟩
theorem qCM
    {V : E₂ → E₂} (hV : Qg ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {L R B T : ℝ}
    (hfix : ∀ x : E₂,
      x 0 ≤ L ∨ R ≤ x 0 ∨ x 1 ≤ B ∨ T ≤ x 1 → V x = v₀)
    {γ : ℝ → E₂} (hγ : ∀ t, Qf γ (V (γ t)) t) :
    ∃! t : ℝ, γ t 0 = R := by
  let W : E₂ → E₂ := fun x => V (-x)
  let β : ℝ → E₂ := fun t => -γ (-t)
  have hW : Qg ℝ ∞ W := hV.comp contDiff_neg
  have ggN (x : E₂)
      (hx : x 0 ≤ -R ∨ -L ≤ x 0 ∨ x 1 ≤ -T ∨ -B ≤ x 1) : W x = v₀ := by
    apply hfix
    rcases hx with hx | hx | hx | hx
    · exact Or.inr (Or.inl (by simpa using (show R ≤ -x 0 by linarith)))
    · exact Or.inl (by simpa using (show -x 0 ≤ L by linarith))
    · exact Or.inr (Or.inr (Or.inr (by simpa using (show T ≤ -x 1 by linarith))))
    · exact Or.inr (Or.inr (Or.inl (by simpa using (show -x 1 ≤ B by linarith))))
  have hβ (t : ℝ) : Qf β (W (β t)) t := by
    convert! ((hγ (-t)).scomp t (hasDerivAt_neg t)).neg using 1
    simp [β, W]
  obtain ⟨a, ha, huniq⟩ :=
    sf5 hW (fun x => hne (-x)) ggN hβ
  have haR : γ (-a) 0 = R := by
    change -(γ (-a) 0) = -R at ha
    exact neg_inj.mp ha
  refine ⟨-a, haR, ?_⟩
  intro b hb
  have hb' : β (-b) 0 = -R := by simp [β, hb]
  have := huniq (-b) hb'
  linarith
theorem z1J
    {V : E₂ → E₂} (hV : Qg ℝ ∞ V) (hne : ∀ x, V x ≠ 0)
    {L R B T c : ℝ}
    (hfix : ∀ x : E₂,
      x 0 ≤ L ∨ R ≤ x 0 ∨ x 1 ≤ B ∨ T ≤ x 1 → V x = v₀)
    (hc : c ≤ L ∨ R ≤ c)
    {γ : ℝ → E₂} (hγ : ∀ t, Qf γ (V (γ t)) t) :
    ∃! t : ℝ, γ t 0 = c := by
  rcases hc with hc | hc
  · apply sf5 hV hne (L := c) (R := R) (B := B) (T := T)
      (hγ := hγ)
    intro x hx
    apply hfix
    rcases hx with hx | hx
    · exact Or.inl (hx.trans hc)
    · exact Or.inr hx
  · apply qCM hV hne (L := L) (R := c) (B := B) (T := T)
      (hγ := hγ)
    intro x hx
    apply hfix
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (hc.trans hx))
    · exact Or.inr (Or.inr hx)
end Poincare.ODE.Plane
end
end
section
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle BigOperators Topology
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def oX (p : M) (i : Fin n) : (y : M) → Qd (𝓡 n) y :=
  VectorField.mpullback (𝓡 n) 𝓘(ℝ, E) (extChartAt (𝓡 n) p)
    (fun _ : E => (PiLp.basisFun 2 ℝ (Fin n)) i)
private theorem r7L (v : E) :
    Qu 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : E => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  exact contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
theorem aXO (p : M) (i : Fin n) :
    Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (oX p i))
      (chartAt E p).source := by
  intro y hy
  have hmap : Qq (𝓡 n) 𝓘(ℝ, E) ∞ (extChartAt (𝓡 n) p) y :=
    contMDiffAt_extChartAt' hy
  have hinv : (mfderiv (𝓡 n) 𝓘(ℝ, E) (extChartAt (𝓡 n) p) y).IsInvertible :=
    isInvertible_mfderiv_extChartAt (by simpa only [extChartAt_source] using hy)
  have hconst := r7L ((PiLp.basisFun 2 ℝ (Fin n)) i)
    (extChartAt (𝓡 n) p y)
  exact (hconst.mpullback_vectorField_preimage hmap hinv (by simp)).contMDiffWithinAt
def doV (p y : M) (hy : y ∈ (chartAt E p).source) :
    Qd (𝓡 n) y ≃L[ℝ] E :=
  Classical.choose (isInvertible_mfderiv_extChartAt (I := 𝓡 n) (x := p)
    (show y ∈ (extChartAt (𝓡 n) p).source by
      simpa only [extChartAt_source] using hy))
theorem gBG (p y : M) (hy : y ∈ (chartAt E p).source) :
    (doV p y hy : Qd (𝓡 n) y →L[ℝ] E) =
      mfderiv (𝓡 n) 𝓘(ℝ, E) (extChartAt (𝓡 n) p) y :=
  Classical.choose_spec (isInvertible_mfderiv_extChartAt (I := 𝓡 n) (x := p)
    (show y ∈ (extChartAt (𝓡 n) p).source by
      simpa only [extChartAt_source] using hy))
def boQ (p y : M) (hy : y ∈ (chartAt E p).source) :
    Module.Basis (Fin n) ℝ (Qd (𝓡 n) y) :=
  (PiLp.basisFun 2 ℝ (Fin n)).map (doV p y hy).symm.toLinearEquiv
theorem bMh (p y : M) (hy : y ∈ (chartAt E p).source)
    (i : Fin n) : oX p i y = boQ p y hy i := by
  change (mfderiv (𝓡 n) 𝓘(ℝ, E) (extChartAt (𝓡 n) p) y).inverse
      ((PiLp.basisFun 2 ℝ (Fin n)) i) = _
  rw [← gBG p y hy]
  change ((doV p y hy : TangentSpace (𝓡 n) y →L[ℝ] E).inverse)
      ((PiLp.basisFun 2 ℝ (Fin n)) i) = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl
theorem jIC (p y : M)
    (hy : y ∈ (chartAt E p).source) (i j : Fin n) :
    VectorField.mlieBracket (𝓡 n) (oX p i) (oX p j) y = 0 := by
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  letI : Qk (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) hmin
  have hmap : Qq (𝓡 n) 𝓘(ℝ, E) ∞ (extChartAt (𝓡 n) p) y :=
    contMDiffAt_extChartAt' hy
  have hconst (k : Fin n) :=
    r7L ((PiLp.basisFun 2 ℝ (Fin n)) k)
      (extChartAt (𝓡 n) p y)
  have hnat := VectorField.mpullback_mlieBracket
    ((hconst i).mdifferentiableAt (by simp))
    ((hconst j).mdifferentiableAt (by simp)) hmap hmin
  have hzero : VectorField.mlieBracket 𝓘(ℝ, E)
      (fun _ : E => (PiLp.basisFun 2 ℝ (Fin n)) i)
      (fun _ : E => (PiLp.basisFun 2 ℝ (Fin n)) j) = 0 := by
    ext z
    change VectorField.mlieBracketWithin 𝓘(ℝ, E)
      (fun _ : E => (PiLp.basisFun 2 ℝ (Fin n)) i)
      (fun _ : E => (PiLp.basisFun 2 ℝ (Fin n)) j) Set.univ z = 0
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
    simp [VectorField.lieBracketWithin]
  simpa only [oX, hzero, VectorField.mpullback_zero, Pi.zero_apply] using hnat.symm
theorem v2k
    {g : RiemannianMetric n M} (D : aO g) (p : M)
    {x : M} (hx : x ∈ (chartAt E p).source) (i j : Fin n) :
    D.e4 x (oX p i x) (oX p j x) =
      doZ (aq6 g (oX p) x) i j := by
  exact o7K D (chartAt E p).open_source
    (oX p) (aXO p) (boQ p)
    (bMh p) (jIC p) hx i j
end PoincareMT.anS
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
open amO atB
theorem uvE
    {n : ℕ} [Nonempty (Fin n)]
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (J : (Fin n → ℂ) ≃ₗᵢ[ℝ] (Fin n → ℂ))
    (hJ : ∀ (s : ℂ) v, J (s • v) = star s • J v) (hJJ : Function.Involutive J)
    {H : ℂ → Qa ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {L : Qa ℝ (Fin n) → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    (hL : Qc ℝ ∞ L V)
    (hH : Qc ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHi : Qc ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hHV : MapsTo H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) V)
    (hunit : ∀ z ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}, IsUnit (L (H z)))
    (heq : ∀ z ∈ ball (0 : ℂ) r ∩ {z | 0 < z.im},
      ahO (amD H) z = bfp D H z (amD H z))
    (hreal : ∀ z ∈ closedBall (0 : ℂ) r, z.im = 0 →
      J (b92 H L r z) = b92 H L r z)
    (hzero : fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) 0 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d < r ∧
      Qc ℝ 1 (amD H) (ball (0 : ℂ) d ∩ {z | 0 < z.im}) ∧
      MemLp (fun z => fderiv ℝ (amD H) z 1)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      MemLp (fun z => fderiv ℝ (amD H) z Complex.I)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
        ∀ w ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
          ‖aEQ H r z - aEQ H r w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  have hUK : (ball (0 : ℂ) r ∩ {z | 0 < z.im}) ⊆
      (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) :=
    fun z hz => ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  obtain ⟨-, hAc⟩ := k2r D hr hV hL hH hHV hunit
  obtain ⟨-, hAi, hFeq⟩ := k2s D hV hL hHi
    (hHV.mono hUK Subset.rfl) (fun z hz => hunit z (hUK hz)) heq
  have hnot : ¬∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0,
      fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) z = 0 := by
    intro h
    exact hzero (h.self_of_nhdsWithin (by simp))
  obtain ⟨d, m, q, hd, hdr, -, hqi, -, xg, hq1, hqI, C, hC, aru⟩ :=
    omh J hJ hJJ hr hH hHi
      ((hL.of_le (by simp)).comp hH hHV) hunit hAc hAi
      (fun z hz hi => hFeq z ⟨hz, hi⟩) hreal hnot
  have hm : m = 0 := by
    by_contra hm
    have hf0 := xg 0 (by simp [hd.le])
    have hz : aEQ H r 0 = 0 := by
      simpa only [zero_pow hm, zero_smul] using hf0
    exact hzero ((jrY H r 0).mp hz)
  have oR (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) :
      aEQ H r z = q z := by simpa only [hm, pow_zero, one_smul] using xg z hz
  let U := ball (0 : ℂ) d ∩ {z | 0 < z.im}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have he (z : ℂ) (hz : z ∈ U) : amD H z = q z :=
    ((fdD D H ⟨ball_subset_ball hdr.le hz.1, hz.2⟩).1.symm).trans
      (oR z ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩)
  have hder (z : ℂ) (hz : z ∈ U) : fderiv ℝ (amD H) z = fderiv ℝ q z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact he w hw
  have hmem (v : ℂ) (hv : MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict U)) :
      MemLp (fun z => fderiv ℝ (amD H) z v) 2 (volume.restrict U) := by
    apply (memLp_congr_ae ?_).mp hv
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    rw [hder z hz]
  refine ⟨d, hd, hdr, hqi.congr he, hmem 1 hq1, hmem Complex.I hqI, C, hC, ?_⟩
  intro z hz w hw
  rw [oR z hz, oR w hw]
  exact aru z hz w hw
end PoincareMT.M64
end
end
section
noncomputable section
set_option warningAsError true
open Set Complex
open scoped ContDiff
namespace PoincareMT.M64
open amO
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def cZ2 (G : E →L[ℝ] E →L[ℝ] ℝ) (V : E) (j : Fin n) : E →L[ℝ] E :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => if k = j then G V else
      EuclideanSpace.proj k - (V k / V j) • EuclideanSpace.proj j)
theorem jv7 (G : E →L[ℝ] E →L[ℝ] ℝ) (V W : E) (j k : Fin n) :
    cZ2 G V j W k = if k = j then G V W else W k - (V k / V j) * W j := by
  simp only [cZ2, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply,
    ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl
theorem uvQ (G : E →L[ℝ] E →L[ℝ] ℝ)
    (V : E) (j : Fin n) (hV : V j ≠ 0)
    (hpos : ∀ W : E, W ≠ 0 → 0 < G W W) : Function.Injective (cZ2 G V j) := by
  have hzero (W : E) (hW : cZ2 G V j W = 0) : W = 0 := by
    have hrows (k : Fin n) : (if k = j then G V W else W k - (V k / V j) * W j) = 0 := by
      rw [← jv7]
      exact congrArg (fun X : E => X k) hW
    have zF : W = (W j / V j) • V := by
      ext k
      change W k = (W j / V j) * V k
      by_cases hk : k = j
      · subst k
        exact (div_mul_cancel₀ (W j) hV).symm
      · have h := hrows k
        rw [if_neg hk] at h
        linear_combination h
    have hV0 : V ≠ 0 := fun h => hV (by rw [h]; rfl)
    have hG : G V W = 0 := by simpa using hrows j
    rw [zF, map_smul, smul_eq_mul] at hG
    have ha : W j / V j = 0 := (mul_eq_zero.mp hG).resolve_right (hpos V hV0).ne'
    rw [zF, ha, zero_smul]
  intro W Z heq
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, heq, sub_self]
theorem uvB
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E → E} {U : Set E} (j : Fin n)
    (hG : Qc ℝ ∞ G U) (hV : Qc ℝ ∞ V U)
    (hj : ∀ q ∈ U, V q j ≠ 0) :
    Qc ℝ ∞ (fun q => cZ2 (G q) (V q) j) U := by
  apply contDiffOn_clm_apply.mpr
  intro W
  have hv (k : Fin n) : Qc ℝ ∞ (fun q => V q k) U :=
    (EuclideanSpace.proj k : E →L[ℝ] ℝ).contDiff.comp_contDiffOn hV
  have hrows : Qc ℝ ∞
      (fun q => fun k : Fin n => if k = j then G q (V q) W else
        W k - (V q k / V q j) * W j) U := by
    apply contDiffOn_pi.mpr
    intro k
    by_cases hk : k = j
    · simpa only [if_pos hk] using (hG.clm_apply hV).clm_apply contDiffOn_const
    · convert! (contDiffOn_const (c := W k)).sub
        (((hv k).div (hv j) hj).mul (contDiffOn_const (c := W j))) using 1
      funext q
      simp only [if_neg hk]
      rfl
  have h := (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn hrows
  apply h.congr
  intro q _
  ext k
  exact jv7 (G q) (V q) W j k
theorem uvC (G : E →L[ℝ] E →L[ℝ] ℝ)
    (V : E) (j : Fin n) (hV : V j ≠ 0)
    (hpos : ∀ W : E, W ≠ 0 → 0 < G W W) :
    IsUnit (bOS (cZ2 G V j)) := by
  have hi := atB.olo (cZ2 G V j)
    (uvQ G V j hV hpos)
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace PoincareMT.dF0
variable {n : ℕ}
def cCP (A : Fin n → Fin n → ℝ) : Form n :=
  ∑ i, ∑ j, A i j • (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.proj i)
theorem p4k (A : Fin n → Fin n → ℝ)
    (v w : Qa ℝ (Fin n)) :
    cCP A v w = ∑ i, ∑ j, A i j * v j * w i := by
  simp [cCP, mul_assoc]
theorem p4l : Qt (cCP (n := n)) := by
  let : ContinuousAdd (Form n) :=
    (inferInstance : IsTopologicalAddGroup (Form n)).toContinuousAdd
  unfold cCP
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_apply_apply i j).smul continuous_const
theorem yBh
    {X : Type*} [Qb X] {K : Set X} (hK : Qm K)
    {A : X → Fin n → Fin n → ℝ} (hA : Qs A K)
    (hpos : ∀ x ∈ K, ∀ v : Qa ℝ (Fin n), v ≠ 0 →
      0 < ∑ i, ∑ j, A x i j * v j * v i)
    {a6s : ℕ → X → Fin n → Fin n → ℝ}
    (hconv : TendstoUniformlyOn a6s A atTop K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ w : Fin n → ℝ,
      c * ∑ i, (w i) ^ 2 ≤ ∑ i, ∑ j, a6s k x i j * w j * w i := by
  have hcont : Qs (fun x => cCP (A x)) K :=
    p4l.comp_continuousOn hA
  obtain ⟨c, hc, atg⟩ := b4G hK hcont
    (fun x hx v hv => by simpa only [p4k] using hpos x hx v hv)
  have zF := mcT
    (Y := Fin n → Fin n → ℝ) (Z := Form n) (H := cCP)
    hK isOpen_univ hA (mapsTo_univ _ _) hconv p4l.continuousOn
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := Form n)).mp zF (c / 2) (half_pos hc)]
    with k hk x hx w
  let v : Qa ℝ (Fin n) := WithLp.toLp 2 w
  have hdiff : ‖cCP (a6s k x) - cCP (A x)‖ ≤ c / 2 := by
    have hd := (hk x hx).le
    rw [dist_eq_norm (cCP (A x)) (cCP (a6s k x))] at hd
    rwa [norm_sub_rev (cCP (A x)) (cCP (a6s k x))] at hd
  have zL : |(cCP (a6s k x) - cCP (A x)) v v| ≤
      c / 2 * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖cCP (a6s k x) - cCP (A x)‖ * ‖v‖ * ‖v‖ :=
        (cCP (a6s k x) - cCP (A x)).le_opNorm₂ v v
      _ ≤ c / 2 * ‖v‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdiff (norm_nonneg v)) (norm_nonneg v)
  have hl := atg x hx v
  have he : c / 2 * ‖v‖ ^ 2 ≤ cCP (a6s k x) v v := by
    simp only [sub_apply] at zL
    linarith [(abs_le.mp zL).1]
  simpa only [p4k, EuclideanSpace.real_norm_sq_eq, v, WithLp.ofLp_toLp]
    using he
end PoincareMT.dF0
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
theorem ySC
    {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {V : (x : M) → Qd (𝓡 n) x} {Φ : ℝ → M → M}
    (hV : Qu (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ x, ∀ a : Qd (𝓡 n) x, D.connection V x a = 0)
    (hs : Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    (hΦ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) V)
    (h0 : ∀ x, Φ 0 x = x)
    (t : ℝ) (x : M) (a b : Qd (𝓡 n) x) :
    g.inner (Φ t x) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x a)
      (mfderiv (𝓡 n) (𝓡 n) (Φ t) x b) = g.inner x a b := by
  have hfun : Φ 0 = id := funext h0
  have hid : mfderiv (𝓡 n) (𝓡 n) (Φ 0) x = ContinuousLinearMap.id ℝ _ := by
    rw [hfun]
    exact mfderiv_id
  have hdiag (v : Qd (𝓡 n) x) :
      g.inner (Φ t x) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) = g.inner x v v := by
    have hd (s : ℝ) : Qf (fun r => g.inner (Φ r x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ r) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ r) x v)) 0 s := by
      simpa only [aum, map_zero, zero_apply, mul_zero] using
        D.qag hV hs hΦ x v s
    have heq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [hid, h0] at heq
    exact heq
  have hp := hdiag (a + b)
  simp only [map_add, add_apply] at hp
  rw [g.symm (Φ t x) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x b)
    (mfderiv (𝓡 n) (𝓡 n) (Φ t) x a), g.symm x b a] at hp
  linarith [hdiag a, hdiag b]
end PoincareMT.M30
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Topology
namespace PoincareMT.abq
variable {E : Type*} [Qh E] [Qx ℝ E]
  [FiniteDimensional ℝ E]
lemma wki
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} {a G : ℝ}
    (ha : 0 < a)
    (hell : ∀ v : E, a * ‖v‖ ^ 2 ≤ (B x) v v)
    (d7 : ‖fderiv ℝ B x‖ ≤ G) :
    ‖aaZ B x‖ ≤ (3 / (2 * a)) * G := by
  exact (nSy B x ha hell).trans
    (mul_le_mul_of_nonneg_left d7 (by positivity))
end PoincareMT.abq
end
section
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.aaI
open abq
variable {E : Type*} [Qh E] [Qx ℝ E]
  [FiniteDimensional ℝ E]
theorem qkm
    (q : ℕ) {a : ℝ} (ha : 0 < a) (b D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E), Ql ℝ ∞ B x →
        ‖B x‖ ≤ b → (∀ v, a * ‖v‖ ^ 2 ≤ B x v v) →
        (∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j B x‖ ≤ D ^ j) →
        ∀ u v, ‖iteratedFDeriv ℝ q (fun y => aaZ B y u v) x‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖) * ‖u‖ * ‖v‖ := by
  obtain ⟨K, hK, hInv⟩ := qkl (E := E) q ha b D hD
  let S : ℝ := ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  refine ⟨(3 / 2 : ℝ) * (K * D ^ (q + 1) * S), by positivity, ?_⟩
  intro B x hB hnorm hell qO u v
  have hi := aF4.bu6 ha hell
  have iFJ := hInv B x hB hnorm hell qO
  have htop : 0 ≤ ‖iteratedFDeriv ℝ (q + 1) B x‖ := norm_nonneg _
  have d7 (i : ℕ) (hi : i ≤ q) :
      ‖iteratedFDeriv ℝ (q - i + 1) B x‖ ≤
        D ^ (q + 1) * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖) := by
    have hp : 1 ≤ D ^ (q + 1) := one_le_pow₀ hD
    by_cases hi0 : i = 0
    · subst i
      simp only [Nat.sub_zero]
      nlinarith
    · have h := (qO (q - i + 1) (by omega) (by omega)).trans
        (pow_le_pow_right₀ hD (by omega : q - i + 1 ≤ q + 1))
      nlinarith
  have hsum : (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun y => (B y).inverse) x‖ *
      ‖iteratedFDeriv ℝ (q - i + 1) B x‖) ≤
      (K * D ^ (q + 1) * S) * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * K *
          (D ^ (q + 1) * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiq : i ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (iFJ i hiq) (Nat.cast_nonneg _))
          (d7 i hiq) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hK)
      _ = _ := by simp only [← Finset.sum_mul, S]; ring
  apply (zmI hB hi q u v).trans
  calc
    _ ≤ ((3 / 2 : ℝ) * ((K * D ^ (q + 1) * S) *
        (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖))) * ‖u‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by norm_num)) (norm_nonneg u)) (norm_nonneg v)
    _ = _ := by ring
theorem ppz
    (q : ℕ) {a : ℝ} (ha : 0 < a) (b D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E), Ql ℝ ∞ B x →
        ‖B x‖ ≤ b → (∀ v, a * ‖v‖ ^ 2 ≤ B x v v) →
        (∀ j, 1 ≤ j → j ≤ q + 1 → ‖iteratedFDeriv ℝ j B x‖ ≤ D ^ j) →
        ∀ j ≤ q, ∀ u v, ‖iteratedFDeriv ℝ j (fun y => aaZ B y u v) x‖ ≤
          C * ‖u‖ * ‖v‖ := by
  classical
  choose A hA hbound using fun j : Fin (q + 1) =>
    qkm (E := E) j.val ha b D hD
  let C : ℝ := ∑ j : Fin (q + 1), A j * (1 + D ^ (j.val + 1))
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hterm (j : Fin (q + 1)) : 0 ≤ A j * (1 + D ^ (j.val + 1)) :=
    mul_nonneg (hA j) (by positivity)
  refine ⟨C, Finset.sum_nonneg (fun j _ => hterm j), ?_⟩
  intro B x hB hnorm hell qO j hj u v
  let k : Fin (q + 1) := ⟨j, by omega⟩
  have h := hbound k B x hB hnorm hell (fun i hi hik => qO i hi (by omega)) u v
  have hcoef : A k * (1 + ‖iteratedFDeriv ℝ (j + 1) B x‖) ≤ C := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1)
      (qO (j + 1) (by omega) (by omega))) (hA k))
    exact Finset.single_le_sum (f := fun i : Fin (q + 1) => A i * (1 + D ^ (i.val + 1)))
      (fun i _ => hterm i) (Finset.mem_univ k)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (norm_nonneg u)) (norm_nonneg v))
omit [FiniteDimensional ℝ E] in
theorem ppC
    {f : E → E} {x : E} (hf : Ql ℝ ∞ f x) (q : ℕ) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖iteratedFDeriv ℝ q (fun y => inner ℝ v (f y)) x‖ ≤ ‖iteratedFDeriv ℝ q f x‖ := by
  have h := (innerSL ℝ v).norm_iteratedFDeriv_comp_left hf
    (show (q : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  rw [innerSL_apply_norm] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hv)
theorem qki
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hB : Ql ℝ ∞ B x)
    (hi : (B x).IsInvertible) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (a : ι) (q : ℕ) (u v : E) :
    ‖iteratedFDeriv ℝ q (fun y => b.repr (aaZ B y u v) a) x‖ ≤
      ‖iteratedFDeriv ℝ q (fun y => aaZ B y u v) x‖ := by
  have hΓ := ((aOg hB hi).clm_apply
    (contDiffAt_const (c := u))).clm_apply (contDiffAt_const (c := v))
  simpa only [OrthonormalBasis.repr_apply_apply] using
    ppC hΓ q (le_of_eq (b.norm_eq_one a))
theorem zmx
    (q : ℕ) {a : ℝ} (ha : 0 < a) (b D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E), Ql ℝ ∞ B x →
        ‖B x‖ ≤ b → (∀ v, a * ‖v‖ ^ 2 ≤ B x v v) →
        (∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j B x‖ ≤ D ^ j) →
        ∀ j ≤ q, ∀ u v, ‖iteratedFDeriv ℝ j (fun y => aaZ B y u v) x‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖) * ‖u‖ * ‖v‖ := by
  classical
  choose A hA hbound using fun j : Fin (q + 1) =>
    qkm (E := E) j.val ha b D hD
  let C : ℝ := ∑ j : Fin (q + 1), A j * (1 + D ^ (q + 1))
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hterm (j : Fin (q + 1)) : 0 ≤ A j * (1 + D ^ (q + 1)) :=
    mul_nonneg (hA j) (by positivity)
  refine ⟨C, Finset.sum_nonneg (fun j _ => hterm j), ?_⟩
  intro B x hB hnorm hell qO j hj u v
  let k : Fin (q + 1) := ⟨j, by omega⟩
  have h := hbound k B x hB hnorm hell (fun i hi hik => qO i hi (by omega)) u v
  have htop : 0 ≤ ‖iteratedFDeriv ℝ (q + 1) B x‖ := norm_nonneg _
  have hp : 0 ≤ D ^ (q + 1) := pow_nonneg hD0 _
  have d7 : 1 + ‖iteratedFDeriv ℝ (j + 1) B x‖ ≤
      (1 + D ^ (q + 1)) * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖) := by
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · nlinarith
    · have nW := (qO (j + 1) (by omega) (by omega)).trans
        (pow_le_pow_right₀ hD (by omega : j + 1 ≤ q + 1))
      nlinarith
  have hcoef : A k * (1 + ‖iteratedFDeriv ℝ (j + 1) B x‖) ≤
      C * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖) := by
    calc
      _ ≤ A k * ((1 + D ^ (q + 1)) *
          (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖)) :=
        mul_le_mul_of_nonneg_left d7 (hA k)
      _ = (A k * (1 + D ^ (q + 1))) *
          (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i : Fin (q + 1) => A i * (1 + D ^ (q + 1)))
          (fun i _ => hterm i) (Finset.mem_univ k)) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (norm_nonneg u)) (norm_nonneg v))
end PoincareMT.aaI
end
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem gFc (F : bY n M J)
    (hJ : IsOpen J) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qj (𝓡 n) (𝓡 n) ∞ e U)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    Qn ℝ (fun s => (F.metric s).c7 e x) t := by
  have hs := (F.cux hJ hU he).contDiffAt (x := (t, x))
    ((hJ.prod hU).mem_nhds ⟨ht, hx⟩)
  exact (hs.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
theorem j3Y (F : bY n M J)
    (hJ : IsOpen J) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qj (𝓡 n) (𝓡 n) ∞ e U)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U)
    (u v : Qa ℝ (Fin n)) :
    deriv (fun s => (F.metric s).c7 e x) t u v =
      -2 * (F.connection t).e4 (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x u) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
  have hd := F.gFc hJ hU he ht hx
  have hv := (hd.hasDerivAt.clm_apply (hasDerivAt_const t u)).clm_apply
    (hasDerivAt_const t v)
  have hv' : Qf (fun s => (F.metric s).c7 e x u v)
      (deriv (fun s => (F.metric s).c7 e x) t u v) t := by
    simpa using hv
  exact hv'.unique ((F.equation t ht (e x) _ _).hasDerivAt (hJ.mem_nhds ht))
theorem pqL [T2Space M] (F : bY n M J)
    (hJ : IsOpen J) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qj (𝓡 n) (𝓡 n) ∞ e U)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U)
    {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (j4 : ∀ v, (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2)
    (kq : (F.connection t).iQ (e x) ≤ K) :
    ‖deriv (fun s => (F.metric s).c7 e x) t‖ ≤
      2 * (n : ℝ) ^ 3 * K * b := by
  have hd := F.gFc hJ hU he ht hx
  have happ (u v : Qa ℝ (Fin n)) :
      Qf (fun s => (F.metric s).c7 e x u v)
        (deriv (fun s => (F.metric s).c7 e x) t u v) t := by
    simpa using (hd.hasDerivAt.clm_apply (hasDerivAt_const t u)).clm_apply
      (hasDerivAt_const t v)
  apply atf.cyO _ (by positivity)
  · intro u v
    have heq : (fun s => (F.metric s).c7 e x u v) =
        (fun s => (F.metric s).c7 e x v u) :=
      funext fun s => (F.metric s).symm _ _ _
    have huv := happ u v
    rw [heq] at huv
    exact huv.unique (happ v u)
  · intro v
    rw [F.j3Y hJ hU he ht hx, abs_mul]
    have hdim : Module.finrank ℝ (Qd (𝓡 n) (e x)) = n := by
      rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
      simp
    have awc := (F.connection t).bxt
      (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
    simp only [Fintype.card_fin, hdim] at awc
    have hnonneg : 0 ≤ (F.metric t).c7 e x v v := by
      let w := mfderiv (𝓡 n) (𝓡 n) e x v
      change 0 ≤ (F.metric t).inner (e x) w w
      by_cases hw : w = 0
      · simp [hw]
      · exact ((F.metric t).pos (e x) w hw).le
    have hbound := awc.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left kq (by positivity)) (j4 v)
      hnonneg (by positivity))
    calc
      _ ≤ 2 * ((n : ℝ) ^ 3 * K * (b * ‖v‖ ^ 2)) := by
        norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = _ := by ring
end PoincareMT.bY
end
section
open scoped ContDiff
open Poincare.Analysis.acI.aq7
open Poincare.Analysis.Elliptic.Iteration
namespace PoincareMT.bY.aAD
variable {n : ℕ}
theorem evq {f : l9 n → ℝ}
    {x : Qa ℝ (Fin n)} {t : ℝ}
    (hf : Qn ℝ f (x, t)) (i : Fin n) :
    aeK i (fun y => f (y, t)) x = Canonical.wW i f (x, t) := by
  have h := (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
  simpa only [aeK, Canonical.wW, Canonical.ajA,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Function.comp_def] using
      congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ =>
        A (EuclideanSpace.single i 1)) h
theorem wlW {f : l9 n → ℝ}
    (hf : Qg ℝ ∞ f) (x : Qa ℝ (Fin n)) (t : ℝ)
    (i j : Fin n) :
    aeK i (aeK j (fun y => f (y, t))) x =
      Canonical.wW i (Canonical.wW j f) (x, t) := by
  have hd : Qg ℝ ∞ (Canonical.wW j f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have heq : aeK j (fun y => f (y, t)) =
      fun y => Canonical.wW j f (y, t) := by
    funext y
    exact evq (hf.differentiable (by simp) (y, t)) j
  rw [heq]
  exact evq (hd.differentiable (by simp) (x, t)) i
end PoincareMT.bY.aAD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qo (Qa ℝ (Fin n)) M)
  (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem dpl {z : l9 n} (hx : z.1 ∈ e.source) :
    0 < density F e z := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  exact ((F.metric (-z.2)).aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)).2
theorem dlh : Qc ℝ ∞ (density F e) (domain J e) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  intro z hz
  have h := F.jLK hz.2
    (he.contMDiffAt (e.open_source.mem_nhds hz.1)) (hD.mfderiv_injective hz.1)
  exact (h.comp z (contDiffAt_snd.neg.prodMk contDiffAt_fst)).contDiffWithinAt
theorem cux :
    Qc ℝ ∞ (fun z : l9 n =>
      (F.metric (-z.2)).c7 e z.1) (domain J e) := by
  intro z hz
  have hF : RiemannianMetric.ahF F.metric (interior J) :=
    F.smooth.mono (Set.prod_mono interior_subset Subset.rfl)
  have h := hF.cbK
    isOpen_interior (he.contMDiffAt (e.open_source.mem_nhds hz.1)) hz.2
  exact (h.comp z (contDiffAt_snd.neg.prodMk contDiffAt_fst)).contDiffWithinAt
theorem fkz (i j : Fin n) :
    Qc ℝ ∞ (principal F e i j) (domain J e) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  intro z hz
  have hB := (cux F e he hei).contDiffAt
    ((cyL e).mem_nhds hz)
  have hI := ((F.metric (-z.2)).aVi
    (hD.mfderiv_injective hz.1)).contDiffAt_map_inverse.comp z hB
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z
    (hI.clm_apply (contDiffAt_const (c := EuclideanSpace.proj (𝕜 := ℝ) j)))).contDiffWithinAt
theorem evr (i j : Fin n) :
    Qc ℝ ∞ (bMp F e i j) (domain J e) :=
  (dlh F e he hei).mul (fkz F e he hei i j)
theorem fTs (i : Fin n) :
    Qc ℝ ∞ (drift F e i) (domain J e) := by
  apply ((dlh F e he hei).inv
    (fun z hz => (dpl F e he hei hz.1).ne')).mul
  apply ContDiffOn.sum
  intro j _
  exact ((evr F e he hei j i).fderiv_of_isOpen
    (cyL e) (by simp)).clm_apply contDiffOn_const
theorem pg8 {z : l9 n} (hx : z.1 ∈ e.source) (i j : Fin n) :
    principal F e i j z = principal F e j i z := by
  apply mul_left_cancel₀ (dpl F e he hei hx).ne'
  exact aO.Dirichlet.eIf
    (g := F.metric (-z.2)) e he hei hx i j
theorem wlX {z : l9 n} (hx : z.1 ∈ e.source)
    (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, principal F e i j z * v i * v j := by
  have hp := aO.Dirichlet.eIg
    (g := F.metric (-z.2)) e he hei hx v hv
  have heq : (∑ i, ∑ j, aO.Dirichlet.as3
        (F.metric (-z.2)) e z.1 i j * v i * v j) =
      density F e z * ∑ i, ∑ j, principal F e i j z * v i * v j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (density F e z * principal F e i j z) * v i * v j = _
    ring
  rw [heq] at hp
  exact (mul_pos_iff_of_pos_left (dpl F e he hei hx)).mp hp
end PoincareMT.bY.aAD
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {J : Set ℝ}
def bSk (U : Set (M × ℝ)) : Submodule ℝ (M × ℝ → ℝ) where
  carrier := {φ | Qu ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ ∧
    Qi φ ∧ tsupport φ ⊆ U}
  zero_mem' := ⟨contMDiff_const, by simp [HasCompactSupport], by simp⟩
  add_mem' := by
    intro φ ψ hφ hψ
    exact ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
      (tsupport_add (f := φ) (g := ψ)).trans (union_subset hφ.2.2 hψ.2.2)⟩
  smul_mem' := by
    intro c φ hφ
    exact ⟨contMDiff_const.mul hφ.1, hφ.2.1.smul_left,
      (closure_mono (Function.support_const_smul_subset c φ)).trans hφ.2.2⟩
instance {U : Set (M × ℝ)} : CoeFun (bSk (n := n) U)
    (fun _ => M × ℝ → ℝ) := ⟨fun φ => φ.val⟩
theorem pgU {U : Set (M × ℝ)} (φ : bSk (n := n) U) (τ : ℝ) :
    Qu (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => φ (x, τ)) :=
  φ.property.1.comp (contMDiff_id.prodMk contMDiff_const)
theorem lGD {U : Set (M × ℝ)} (φ : bSk (n := n) U) (x : M) :
    Qg ℝ ∞ (fun τ => φ (x, τ)) :=
  (φ.property.1.comp (contMDiff_const.prodMk contMDiff_id)).contDiff
def bmW (F : bY n M J) (φ : M × ℝ → ℝ) (z : M × ℝ) : ℝ :=
  deriv (fun τ => φ (z.1, τ)) z.2 +
    (F.connection (-z.2)).laplacian (fun x => φ (x, z.2)) z.1
theorem wlv (F : bY n M J) {U : Set (M × ℝ)}
    (φ ψ : bSk (n := n) U) :
    bmW F ((φ + ψ : bSk (n := n) U) : M × ℝ → ℝ) =
      bmW F φ + bmW F ψ := by
  funext z
  change deriv (fun τ => φ (z.1, τ) + ψ (z.1, τ)) z.2 +
    (F.connection (-z.2)).laplacian (fun x => φ (x, z.2) + ψ (x, z.2)) z.1 = _
  rw [deriv_fun_add ((lGD φ z.1).differentiable (by simp) z.2)
    ((lGD ψ z.1).differentiable (by simp) z.2),
    (F.connection (-z.2)).laplacian_add (pgU φ z.2)
      (pgU ψ z.2)]
  simp only [bmW, Pi.add_apply]
  ring
theorem wlw (F : bY n M J) {U : Set (M × ℝ)}
    (c : ℝ) (φ : bSk (n := n) U) :
    bmW F ((c • φ : bSk (n := n) U) : M × ℝ → ℝ) =
      c • bmW F φ := by
  funext z
  change deriv (fun τ => c * φ (z.1, τ)) z.2 +
    (F.connection (-z.2)).laplacian (fun x => c * φ (x, z.2)) z.1 = _
  rw [deriv_const_mul c ((lGD φ z.1).differentiable (by simp) z.2),
    (F.connection (-z.2)).beZ]
  simp only [bmW, Pi.smul_apply, smul_eq_mul, mul_add]
section Pairing
variable [Qp M] [Qw M] [T3Space M]
def cSB (F : bY n M J) (u φ : M × ℝ → ℝ) : ℝ :=
  ∫ τ, ∫ x, u (x, τ) * bmW F φ (x, τ) ∂(F.metric (-τ)).e6
def wlx (F : bY n M J) (u : M × ℝ → ℝ)
    (U : Set (M × ℝ))
    (oD : ∀ φ : bSk (n := n) U, ∀ τ,
      Integrable (fun x => u (x, τ) * bmW F φ (x, τ))
        (F.metric (-τ)).e6)
    (htime : ∀ φ : bSk (n := n) U,
      Integrable (fun τ => ∫ x, u (x, τ) * bmW F φ (x, τ)
        ∂(F.metric (-τ)).e6)) :
    bSk (n := n) U →ₗ[ℝ] ℝ where
  toFun φ := cSB F u φ
  map_add' φ ψ := by
    simp only [cSB, wlv, Pi.add_apply, mul_add,
      integral_add (oD φ _) (oD ψ _), integral_add (htime φ) (htime ψ)]
  map_smul' c φ := by
    simp only [cSB, wlw, Pi.smul_apply, smul_eq_mul,
      mul_left_comm (u _), integral_const_mul]
    rfl
end Pairing
theorem wly {U : Set (M × ℝ)}
    (T : bSk (n := n) U →ₗ[ℝ] ℝ)
    (hT : ∀ ψ : bSk (n := n) U, (∀ z, 0 ≤ ψ z) → 0 ≤ T ψ)
    (χ φ : bSk (n := n) U) (hχ : ∀ z, 0 ≤ χ z)
    (hone : ∀ z ∈ tsupport (φ : M × ℝ → ℝ), χ z = 1)
    {B : ℝ} (hB : 0 ≤ B) (hφB : ∀ z, |φ z| ≤ B) :
    |T φ| ≤ B * T χ := by
  have hbound (z : M × ℝ) : |φ z| ≤ B * χ z := by
    by_cases hz : z ∈ tsupport (φ : M × ℝ → ℝ)
    · simpa only [hone z hz, mul_one] using hφB z
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]
      exact mul_nonneg hB (hχ z)
  have hm := hT (B • χ - φ) (fun z => by
    change 0 ≤ B * χ z - φ z
    exact sub_nonneg.mpr ((le_abs_self _).trans (hbound z)))
  have hp := hT (B • χ + φ) (fun z => by
    change 0 ≤ B * χ z + φ z
    have := (neg_le_abs (φ z)).trans (hbound z)
    linarith)
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at hm hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem wlz {U : Set (M × ℝ)}
    (T : bSk (n := n) U →ₗ[ℝ] ℝ)
    (hT : ∀ ψ : bSk (n := n) U, (∀ z, 0 ≤ ψ z) → 0 ≤ T ψ)
    (φ : bSk (n := n) U)
    (χ : ℕ → bSk (n := n) U) (hχ : ∀ j z, 0 ≤ χ j z)
    (hone : ∀ᶠ j in atTop, ∀ z ∈ tsupport (φ : M × ℝ → ℝ), χ j z = 1)
    (al5 : Tendsto (fun j => T (χ j)) atTop (𝓝 0)) : T φ = 0 := by
  obtain ⟨B, hB⟩ := φ.property.1.continuous.bounded_above_of_compact_support φ.property.2.1
  have hbound : ∀ᶠ j in atTop, |T φ| ≤ max B 0 * T (χ j) := by
    filter_upwards [hone] with j hj
    exact wly T hT (χ j) φ (hχ j) hj (le_max_right _ _)
      (fun z => by
        have hb : |φ z| ≤ B := by simpa only [Real.norm_eq_abs] using hB z
        exact hb.trans (le_max_left _ _))
  have hz : |T φ| ≤ 0 := by
    simpa only [mul_zero] using ge_of_tendsto (tendsto_const_nhds.mul al5) hbound
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
end PoincareMT.bY.cbL
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
universe u
namespace PoincareMT
variable {g₀ : k5}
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
def u1w
    (X : boD D W P K C H B A q ag7 ari)
    (coherent : oMn X) : dQ1 P B X where
  alpha := fun s => (X.slice s).alpha
  oMP := fun _ => rfl
  u1x := (X.slice (a7T P)).jzU
  bhi := coherent.bhi
  dQW := coherent.dQW
def uZ0
    {S : aPQ.{u}}
    {initial : bWU S
      (P.component (a7T P)) (D.flow.metric 0)}
    (X : boD D W P K C H B A S.quotient ag7 ari)
    (anchored : jzO S initial X) : dQ1 P B X :=
  u1w X anchored.oMo
def ljO
    (gw6 : b5R.{u} q)
    (X : boD D W P K C H B A q ag7 ari)
    (L : dQ1 P B X) : cRd X L where
  T₁ := 0
  T₂ := T
  ordered := ⟨le_rfl, X.fNa, le_rfl⟩
  esz := X.esz
  oMQ := gw6.esq
    (X.slice (a7T P)).metric
    (P.component (a7T P)).compact
    (P.component (a7T P)).connected
    (P.component (a7T P)).basepoint
    (X.slice (a7T P)).aRI
    (X.slice (a7T P)).alpha
  u1y := gw6.esq
    (X.slice (a7T P)).metric
    (P.component (a7T P)).compact
    (P.component (a7T P)).connected
    (P.component (a7T P)).basepoint
    (X.slice (a7T P)).aRI
    (X.slice (a7T P)).alpha
@[simp] theorem ae1V
    (gw6 : b5R.{u} q)
    (X : boD D W P K C H B A q ag7 ari)
    (L : dQ1 P B X) : (ljO gw6 X L).T₁ = 0 := rfl
@[simp] theorem ae1W
    (gw6 : b5R.{u} q)
    (X : boD D W P K C H B A q ag7 ari)
    (L : dQ1 P B X) : (ljO gw6 X L).T₂ = T := rfl
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
universe u
namespace PoincareMT
def icn : Prop :=
  ∀ {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    (mK : dBo D.flow (Set.Icc 0 T))
    (hscalar : esu D.flow (Set.Icc 0 T))
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    (S : aPQ.{u})
    (initial : bWU S (P.component (a7T P)) (D.flow.metric 0))
    {ag7 : b5R.{u} S.quotient}
    {aoN : aLi.{u}}
    {ari : a1z ag7.toaVC aoN}
    (aPI : bR3.{u})
    (bAs : daU ag7.toaVC aPI ari)
    (bhg : ffZ.{u})
    (d7F : gwS.{u}),
    let selected := ljM W P mK hscalar K C H B A S initial
      ag7 ari aPI bAs bhg
    let X := selected.1
    let HX := selected.2.estimate
    ∀ (L : dQ1 P B X)
      (I : cRd X L),
      Nonempty {C : icp L I HX //
        C.profile = Classical.choice (d7F X HX (cRd.profile L I HX))}
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Topology
universe u
namespace PoincareMT
theorem u3I
    {L U : ℝ} {E : Set ℝ} {f G : ℝ → ℝ}
    (aqP : ∀ a b, L ≤ a → a < b → b ≤ U →
      Disjoint E (Ioo a b) → f a ≤ G a → f b ≤ G b)
    (s : Finset ℝ) :
    ∀ a b, L ≤ a → a ≤ b → b ≤ U →
      (∀ x, x ∈ Ioo a b → x ∈ E → x ∈ s) →
      f a ≤ G a → f b ≤ G b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b ha hab hb hcover oC
    rcases hab.eq_or_lt with hab | hab
    · simpa [← hab] using oC
    · apply aqP a b ha hab hb ?_ oC
      exact Set.disjoint_left.mpr (fun x hx hxab => by
        simpa using hcover x hxab hx)
  | @insert e s hes ih =>
    intro a b ha hab hb hcover oC
    by_cases he : e ∈ Ioo a b
    · have hleft : f e ≤ G e := by
        apply ih a e ha he.1.le (he.2.le.trans hb) ?_ oC
        intro x hx hxE
        have hmem := hcover x ⟨hx.1, hx.2.trans he.2⟩ hxE
        exact (Finset.mem_insert.mp hmem).resolve_left (ne_of_lt hx.2)
      apply ih e b (ha.trans he.1.le) he.2.le hb ?_ hleft
      intro x hx hxE
      have hmem := hcover x ⟨he.1.trans hx.1, hx.2⟩ hxE
      exact (Finset.mem_insert.mp hmem).resolve_left (ne_of_gt hx.1)
    · apply ih a b ha hab hb ?_ oC
      intro x hx hxE
      have hmem := hcover x hx hxE
      exact (Finset.mem_insert.mp hmem).resolve_left (fun hxe => he (hxe ▸ hx))
theorem u3J : gwS := by
  classical
  intro g₀ D W T P K C H B A q ag7 aoN ari X HX I
  let f : ℝ → ℝ := fun x =>
    if hx : x ∈ Icc (0 : ℝ) T then X.width ⟨x, hx⟩ else 0
  have hf (t : Icc (0 : ℝ) T) : f t.1 = X.width t := by
    simp only [f, dif_pos t.property]
  have aqP : ∀ a b, I.T₁ ≤ a → a < b → b ≤ I.T₂ →
      Disjoint D.flow.lG (Ioo a b) →
      f a ≤ bLW I a → f b ≤ bLW I b := by
    intro a b ha hab hb hJ oC
    have ha0 : 0 ≤ a := I.ordered.1.trans ha
    have haT : a ≤ T := hab.le.trans (hb.trans I.ordered.2.2)
    have hb0 : 0 ≤ b := ha0.trans hab.le
    have hbT : b ≤ T := hb.trans I.ordered.2.2
    have acM (c : ℝ) (hac : a < c) (hcb : c ≤ b)
        (hJc : Disjoint D.flow.lG (Ioc a c)) :
        f c ≤ bLW I c := by
      have cRi : X.width (bWX.time I
          ⟨a, ⟨ha, hac.le.trans (hcb.trans hb)⟩⟩) ≤ bLW I a := by
        simpa only [f, dif_pos (show a ∈ Icc (0 : ℝ) T from ⟨ha0, haT⟩),
          bWX.time] using oC
      have hc := u3K HX I ha0 hac (hcb.trans hb) ha hJc
        cRi ⟨c, hac.le, le_rfl⟩
      rw [hf ⟨c, ha0.trans hac.le, hcb.trans hbT⟩]
      exact hc
    by_cases hbe : b ∈ D.flow.lG
    · apply u3L hab
      · intro c hc
        apply acM c hc.1 hc.2.le
        apply Set.disjoint_left.mpr
        intro x hxE hx
        exact Set.disjoint_left.mp hJ hxE ⟨hx.1, hx.2.trans_lt hc.2⟩
      · intro ε hε
        have hbP : b ∈ (↑P.lG : Set ℝ) := by
          rw [P.esH]
          exact ⟨hbe, hb0, hbT⟩
        obtain ⟨δ, hδ, hbound⟩ := HX.oMm ⟨b, hb0, hbT⟩ hbP ε hε
        refine ⟨δ, hδ, ?_⟩
        intro c hc iJ aeP
        have oNt : c ∈ Icc (0 : ℝ) T :=
          ⟨ha0.trans hc.1, hc.2.trans hbT⟩
        rw [hf ⟨b, hb0, hbT⟩, hf ⟨c, oNt⟩]
        exact hbound ⟨c, oNt⟩ iJ aeP
      · exact (jAt I ⟨b, ha.trans hab.le, hb⟩).continuousAt
    · apply acM b hab le_rfl
      apply Set.disjoint_left.mpr
      intro x hxE hx
      rcases hx.2.eq_or_lt with hxb | hxb
      · exact hbe (hxb ▸ hxE)
      · exact Set.disjoint_left.mp hJ hxE ⟨hx.1, hxb⟩
  refine ⟨{
    fNd := ?_
    u00 := oNu I
    jzX := jAt I
    oMx := ?_
  }⟩
  · intro t
    have ht0 : 0 ≤ t.1 := I.ordered.1.trans t.2.1
    linarith
  · intro t
    have oC : f I.T₁ ≤ bLW I I.T₁ := by
      rw [oNu I]
      exact le_of_eq (hf I.start)
    have hfinal := u3I aqP
      (Finset.univ.image I.esz.time) I.T₁ t.1 le_rfl t.2.1 t.2.2
      (by
        intro x hx hxE
        have u3M : x ∈ Icc (0 : ℝ) T :=
          ⟨I.ordered.1.trans hx.1.le, hx.2.le.trans (t.2.2.trans I.ordered.2.2)⟩
        have hxP : x ∈ (↑P.lG : Set ℝ) := by
          rw [P.esH]
          exact ⟨hxE, u3M⟩
        have da1 : x ∈ Set.range I.esz.time := by
          rw [I.esz.complete]
          exact ⟨hxP, hx.1, hx.2.trans_le t.2.2⟩
        obtain ⟨i, rfl⟩ := da1
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) oC
    change f (bWX.time I t).1 ≤ bLW I t.1 at hfinal
    rw [hf (bWX.time I t)] at hfinal
    exact hfinal
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {I : mO}
theorem u57
    (j5 : aaM.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I)
    {T a b : ℝ} {x y : (a4j F P).Point}
    (p q : zH (a4j F P) T a b x y)
    (aak : EqOn p.curve q.curve (Icc a b)) :
    ag5 (a4j F P) p =
      ag5 (a4j F P) q := by
  have afT (r : zH (a4j F P) T a b x y) :
      ag5 (a4j F P) r =
        ag4 F T a b (fun s => (r.curve s).2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le r.ad4.le
    intro s hs
    exact (oOv j5 F P r hs).symm
  rw [afT p, afT q]
  exact fgo p.ad4.le
    (fun s hs => congrArg Prod.snd (aak hs))
theorem u58
    (j5 : aaM.{u} n)
    (F : bY n M I.domain)
    (P : asF F.metric I)
    {T tau : ℝ} {x : (a4j F P).Point}
    {E : acB (a4j F P) T x}
    (H : alT (a4j F P) T tau x E)
    {Z : (a4j F P).Horizontal x} (hZ : Z ∈ H.carrier) :
    E.bmG Z (Real.sqrt tau) =
      aQx (a4j F P) T 0 tau x
        (H.av4 Z) := by
  have ht : Real.sqrt tau ^ 2 = tau := Real.sq_sqrt H.ai5.le
  have hpos : 0 < Real.sqrt tau := Real.sqrt_pos.mpr H.ai5
  have hs := H.awG Z hZ
  obtain ⟨p, htrace, hp, _⟩ := H.c0L Z hZ
  have afT : E.action Z (Real.sqrt tau) =
      aMx (a4j F P) T 0 tau x (H.av4 Z) := by
    rw [oOr p hp]
    have hex : ∃ q : zH (a4j F P) T 0
        (Real.sqrt tau ^ 2) x (E.gamma Z (Real.sqrt tau)),
        EqOn q.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 (Real.sqrt tau ^ 2)) ∧
        E.action Z (Real.sqrt tau) = ag5 (a4j F P) q :=
      ⟨E.path Z (Real.sqrt tau) hs hpos,
        E.cH8 Z (Real.sqrt tau) hs hpos,
        E.bPp Z (Real.sqrt tau) hs hpos⟩
    rw [ht, ← H.cgc Z hZ] at hex
    obtain ⟨hq, lkV, hqa⟩ := hex
    exact hqa.trans (u57 j5 F P hq p
      (fun _ hsmem => (lkV hsmem).trans (htrace hsmem).symm))
  rw [E.c0M Z (Real.sqrt tau) hs hpos, afT]
  rfl
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
theorem vHW (V : as6 G.e9)
    (p : G.Point) (Z : Qd (gI n) p) :
    aYW (atR j5 acC G Q hQ a).wC
      (dCD G.e9 Q hQ a V) p Z =
      M13.aB1 G.e9 Q hQ a p
        (aYW G.wC V p Z) := by
  have xg (c : ℝ) : (Q * c) * (1 / Q) = c := by field_simp [hQ.ne']
  unfold aYW
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply]
  change aUw (M13.eul G.wC Q hQ a)
      (dCD G.e9 Q hQ a V) p
      ((M13.aLp G.e9 Q hQ a).aou p Z) +
    mfderiv (gI n) 𝓘(ℝ)
      (fun q : G.Point => afw Q a (G.e9.rW q)) p Z •
      bqL (M13.aLp G.e9 Q hQ a)
        (dCD G.e9 Q hQ a V) p = _
  have ht := M13.fQC G.e9 Q a p Z
  dsimp only at ht
  erw [M13.fQD, lxe, ht]
  change aUw (M13.eul G.wC Q hQ a)
      (fun q => M13.aB1 G.e9 Q hQ a q (V q)) p
      (M13.aB1 G.e9 Q hQ a p
        (G.e9.aou p Z)) + _ = _
  erw [M13.lw9]
  simp only [map_add, map_smul]
  congr 1
  apply Subtype.ext
  let c : ℝ := mfderiv (gI n) 𝓘(ℝ) G.e9.rW p Z
  change (Q * c) •
      ((1 / Q : ℝ) • (bqL G.e9 V p).val) =
    c • (bqL G.e9 V p).val
  rw [smul_smul, xg]
private theorem o1f {time' : X → ℝ} {I' : mO}
    (S : ald n X time I)
    (S' : ald n X time' I') (p : S.Point) (q : S'.Point)
    (L : S.Horizontal p →L[ℝ] S'.Horizontal q)
    (f : ℝ → S.Horizontal p) (d : S.Horizontal p) (s : ℝ) (hd : Qf f d s) :
    Qf (fun r => L (f r)) (L d) s := by
  let g := S.q8.toRiemannianMetric
  let g' := S'.q8.toRiemannianMetric
  let : Qh (S.Horizontal p) :=
    (g.toCore p).toNormedAddCommGroupOfTopology (g.continuousAt p) (g.isVonNBounded p)
  let : Qr ℝ (S.Horizontal p) :=
    (g.toCore p).toNormedSpaceOfTopology (g.continuousAt p) (g.isVonNBounded p)
  let : Qh (S'.Horizontal q) :=
    (g'.toCore q).toNormedAddCommGroupOfTopology (g'.continuousAt q) (g'.isVonNBounded q)
  let : Qr ℝ (S'.Horizontal q) :=
    (g'.toCore q).toNormedSpaceOfTopology (g'.continuousAt q) (g'.isVonNBounded q)
  exact L.hasFDerivAt.comp_hasDerivAt s hd
private theorem o1g
    (S : ald n X time I) (p : S.Point)
    (f : ℝ → S.Horizontal p) (d : S.Horizontal p) (s : ℝ) (hd : Qf f d s) :
    deriv f s = d := by
  let g := S.q8.toRiemannianMetric
  let : Qh (S.Horizontal p) :=
    (g.toCore p).toNormedAddCommGroupOfTopology (g.continuousAt p) (g.isVonNBounded p)
  let : Qr ℝ (S.Horizontal p) :=
    (g.toCore p).toNormedSpaceOfTopology (g.continuousAt p) (g.isVonNBounded p)
  exact hd.deriv
noncomputable def lxf
    {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
    (E : ahK G γ J Y) :
    ahK (atR j5 acC G Q hQ a) γ J
      (fun s => M13.aB1 G.e9 Q hQ a (γ s) (Y s)) where
  extension := fun r => dCD G.e9 Q hQ a (E.extension r)
  domain := E.domain
  aHN := E.aHN
  arY := E.arY
  wA_smooth := fun r => lxg G.e9 Q hQ a
    (E.extension r) E.domain (E.wA_smooth r)
  aoa := by
    obtain ⟨U, hU, r7, hsmooth⟩ := E.aoa
    exact ⟨U, hU, r7,
      (M13.jGi G.e9 Q hQ a).comp_contMDiffOn hsmooth⟩
  agrees := by
    intro s hs
    exact congrArg (M13.aB1 G.e9 Q hQ a (γ s)) (E.agrees s hs)
  b5X := by
    intro s hs
    obtain ⟨d, hd⟩ := E.b5X s hs
    refine ⟨M13.aB1 G.e9 Q hQ a (γ s) d, ?_⟩
    exact o1f G.e9 (M13.aLp G.e9 Q hQ a)
      (γ s) (γ s) (M13.aB1 G.e9 Q hQ a (γ s)).toContinuousLinearMap
      (fun r => E.extension r (γ s)) d s hd
theorem vHX
    {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
    (E : ahK G γ J Y) {s : ℝ} (hs : s ∈ J) :
    as7 (atR j5 acC G Q hQ a) γ J
      (fun r => M13.aB1 G.e9 Q hQ a (γ r) (Y r))
      (lxf j5 acC G Q hQ a E) s =
      M13.aB1 G.e9 Q hQ a (γ s)
        (as7 G γ J Y E s) := by
  obtain ⟨d, hd⟩ := E.b5X s hs
  have adx := o1f G.e9 (M13.aLp G.e9 Q hQ a)
    (γ s) (γ s) (M13.aB1 G.e9 Q hQ a (γ s)).toContinuousLinearMap
    (fun r => E.extension r (γ s)) d s hd
  have u7 := o1g (M13.aLp G.e9 Q hQ a)
    (γ s) _ _ s adx
  have hd' := o1g G.e9 (γ s) _ d s hd
  change deriv (fun r => M13.aB1 G.e9 Q hQ a (γ s)
    (E.extension r (γ s))) s = M13.aB1 G.e9 Q hQ a (γ s) d at u7
  change deriv (fun r => M13.aB1 G.e9 Q hQ a (γ s)
      (E.extension r (γ s))) s +
    aYW (M13.eul G.wC Q hQ a)
      (dCD G.e9 Q hQ a (E.extension s)) (γ s)
      (mfderivWithin 𝓘(ℝ, ℝ) (gI n) γ J s 1) = _
  rw [u7]
  erw [vHW j5 acC G Q hQ a (E.extension s) (γ s)]
  simp only [as7, map_add, hd']
theorem vHY (p : G.Point) (Z : Qd (gI n) p) :
    aKR (atR j5 acC G Q hQ a) p Z =
      Q⁻¹ * aKR G p Z := by
  have hscalar := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have heq : afA (atR j5 acC G Q hQ a).wC =
      (fun q => Q⁻¹ * afA G.wC q) :=
    funext (jGk j5 acC G Q hQ a)
  unfold aKR
  rw [heq, mvfderiv_fun_mul mdifferentiableAt_const
    (hscalar.bdO.mdifferentiable (by simp) p)]
  simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
noncomputable def eun (t t' : ℝ) (ht : t' = afw Q a t) :
    Qv (𝓡 n) (𝓡 n) (G.slices t).Point
      ((atR j5 acC G Q hQ a).slices t').Point ∞ := by
  subst t'
  exact M13.dCB G.e9 G.slices Q hQ a t
theorem lxw (t t' : ℝ) (ht : t' = afw Q a t)
    (p : (G.slices t).Point) :
    (eun j5 acC G Q hQ a t t' ht p).val = p.val := by
  subst t'
  exact M13.gAw G.e9 G.slices Q hQ a t p
theorem vIp (t t' : ℝ) (ht : t' = afw Q a t) :
    ame (G.slices t).abN
      ((atR j5 acC G Q hQ a).slices t').abN
      (eun j5 acC G Q hQ a t t' ht) Q := by
  subst t'
  exact M13.gAv G.e9 G.slices Q hQ a t
theorem vIq (t t' : ℝ) (ht : t' = afw Q a t) :
    m7 ((atR j5 acC G Q hQ a).slices t').abN =
      ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) • Measure.map
        (eun j5 acC G Q hQ a t t' ht)
        (m7 (G.slices t).abN) := by
  exact (acC.bkE (G.slices t).Point
    ((atR j5 acC G Q hQ a).slices t').Point
    (G.slices t).abN
    ((atR j5 acC G Q hQ a).slices t').abN
    (eun j5 acC G Q hQ a t t' ht) Q hQ
    (vIp j5 acC G Q hQ a t t' ht)).n18
theorem vIr (t t' : ℝ) (ht : t' = afw Q a t)
    (S : Set (G.slices t).Point)
    (φ : ((atR j5 acC G Q hQ a).slices t').Point → ℝ) :
    (∫ q in (eun j5 acC G Q hQ a t t' ht) '' S, φ q
      ∂m7
        ((atR j5 acC G Q hQ a).slices t').abN) =
      Real.rpow Q ((n : ℝ) / 2) *
        ∫ p in S, φ (eun j5 acC G Q hQ a t t' ht p)
          ∂m7 (G.slices t).abN := by
  let f := eun j5 acC G Q hQ a t t' ht
  have hf : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  rw [vIq j5 acC G Q hQ a t t' ht]
  have hpre : f ⁻¹' f '' S = S := preimage_image_eq S hf.injective
  rw [Measure.restrict_smul, integral_smul_measure, hf.restrict_map]
  change (ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2))).toReal •
    (∫ q, φ q ∂Measure.map f
      ((m7 (G.slices t).abN).restrict (f ⁻¹' f '' S))) =
        Real.rpow Q ((n : ℝ) / 2) *
          ∫ p in S, φ (f p) ∂m7 (G.slices t).abN
  rw [hpre, hf.integral_map]
  have hc : (ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2))).toReal =
      Real.rpow Q ((n : ℝ) / 2) := ENNReal.toReal_ofReal (Real.rpow_nonneg hQ.le _)
  rw [hc, smul_eq_mul]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
theorem o1q (γ : ℝ → G.Point) (v : ∀ t, G.Horizontal (γ t)) (t : ℝ) :
    aD5 (atR j5 acC G Q hQ a)
      (fun s => γ (s / Q))
      (fun s => Q⁻¹ • M13.aB1 G.e9 Q hQ a
        (γ (s / Q)) (v (s / Q))) t =
      (Real.sqrt Q / Q) * aD5 G γ v (t / Q) := by
  unfold aD5
  rw [jGk]
  change Real.sqrt t * (Q⁻¹ * afA G.wC (γ (t / Q)) +
    (M13.aLp G.e9 Q hQ a).q8.inner (γ (t / Q))
      (Q⁻¹ • M13.aB1 G.e9 Q hQ a (γ (t / Q)) (v (t / Q)))
      (Q⁻¹ • M13.aB1 G.e9 Q hQ a (γ (t / Q)) (v (t / Q)))) = _
  simp only [map_smul, smul_apply, smul_eq_mul, M13.dCC]
  have hs : Real.sqrt t = Real.sqrt Q * Real.sqrt (t / Q) := by
    rw [← Real.sqrt_mul hQ.le, mul_div_cancel₀ _ hQ.ne']
  rw [hs]
  field_simp [hQ.ne']
theorem vIf
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y) :
    IntervalIntegrable
      (aD5 (atR j5 acC G Q hQ a)
        (fun s => p.curve (s / Q))
        (fun s => Q⁻¹ • M13.aB1 G.e9 Q hQ a
          (p.curve (s / Q)) (p.zP (s / Q))))
      MeasureTheory.volume (Q * τ₁) (Q * τ₂) := by
  have h := (p.a7U.comp_mul_right (c := Q⁻¹)).const_mul (Real.sqrt Q / Q)
  have heq : aD5 (atR j5 acC G Q hQ a)
      (fun s => p.curve (s / Q))
      (fun s => Q⁻¹ • M13.aB1 G.e9 Q hQ a
        (p.curve (s / Q)) (p.zP (s / Q))) =
      (fun s => (Real.sqrt Q / Q) * aD5 G p.curve p.zP (s / Q)) :=
    funext (o1q j5 acC G Q hQ a p.curve p.zP)
  rw [heq]
  simpa only [div_eq_mul_inv, inv_inv, mul_comm τ₁ Q, mul_comm τ₂ Q] using h
noncomputable def bTs
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y) :
    zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ₁) (Q * τ₂) x y := by
  have hmap : MapsTo (fun s : ℝ => s / Q) (Icc (Q * τ₁) (Q * τ₂)) (Icc τ₁ τ₂) := by
    intro s hs
    exact ⟨(le_div_iff₀ hQ).mpr (by simpa only [mul_comm] using hs.1),
      (div_le_iff₀ hQ).mpr (by simpa only [mul_comm] using hs.2)⟩
  have fQG : MapsTo (fun s : ℝ => s / Q) (Ioo (Q * τ₁) (Q * τ₂)) (Ioo τ₁ τ₂) := by
    intro s hs
    exact ⟨(lt_div_iff₀ hQ).mpr (by simpa only [mul_comm] using hs.1),
      (div_lt_iff₀ hQ).mpr (by simpa only [mul_comm] using hs.2)⟩
  have hc : Qu 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => s / Q) :=
    (contDiff_id.div_const Q).contMDiff
  refine {
    akW := mul_nonneg hQ.le p.akW
    ad4 := mul_lt_mul_of_pos_left p.ad4 hQ
    a0H := ?_
    bhl := ?_
    curve := fun s => p.curve (s / Q)
    aTy := by simpa only [mul_div_cancel_left₀ _ hQ.ne'] using p.aTy
    aQy := by simpa only [mul_div_cancel_left₀ _ hQ.ne'] using p.aQy
    ay6 := ?_
    bqM := p.bqM.comp hc.continuous.continuousOn hmap
    a2Y := p.a2Y.comp (hc.of_le (by simp)).contMDiffOn fQG
    zP := fun s => Q⁻¹ •
      M13.aB1 G.e9 Q hQ a (p.curve (s / Q))
        (p.zP (s / Q))
    a5B := ?_
    a7U := vIf j5 acC G Q hQ a p }
  · change afw Q a (G.e9.rW x) = _
    rw [p.a0H]
    unfold afw
    ring
  · change afw Q a (G.e9.rW y) = _
    rw [p.bhl]
    unfold afw
    ring
  · intro s hs
    change afw Q a (G.e9.rW (p.curve (s / Q))) = _
    rw [p.ay6 _ (hmap hs)]
    unfold afw
    field_simp [hQ.ne']
    ring
  · intro s hs
    have hp := (p.a2Y.contMDiffAt (isOpen_Ioo.mem_nhds (fQG hs))).mdifferentiableAt
      (by simp)
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r / Q) s
        (ContinuousLinearMap.toSpanSingleton ℝ (Q⁻¹ : ℝ)) := by
      simpa only [id_eq, one_div] using
        ((hasDerivAt_id s).div_const Q).hasFDerivAt.hasMFDerivAt
    change mfderiv 𝓘(ℝ, ℝ) (gI n) (p.curve ∘ (fun r => r / Q)) s 1 = _
    rw [mfderiv_comp s hp hd.mdifferentiableAt, hd.mfderiv]
    erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
    change mfderiv 𝓘(ℝ, ℝ) (gI n) p.curve (s / Q) (Q⁻¹ : ℝ) = _
    have abK : mfderiv 𝓘(ℝ, ℝ) (gI n) p.curve (s / Q) (Q⁻¹ : ℝ) =
        Q⁻¹ • mfderiv 𝓘(ℝ, ℝ) (gI n) p.curve (s / Q) (1 : ℝ) := by
      simpa only [smul_eq_mul, mul_one] using
        (mfderiv 𝓘(ℝ, ℝ) (gI n) p.curve (s / Q)).map_smul (Q⁻¹ : ℝ) (1 : ℝ)
    rw [abK, p.a5B _ (fQG hs)]
    change Q⁻¹ • (-G.e9.ajt (p.curve (s / Q)) +
      (p.zP (s / Q)).val) =
      -((1 / Q : ℝ) • G.e9.ajt (p.curve (s / Q))) +
        Q⁻¹ • (p.zP (s / Q)).val
    simp only [smul_add, smul_neg, one_div]
theorem o1a
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y) (s : ℝ) :
    (bTs j5 acC G Q hQ a p).curve (Q * s) = p.curve s := by
  change p.curve (Q * s / Q) = p.curve s
  rw [mul_div_cancel_left₀ _ hQ.ne']
theorem fiF
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y) :
    ag5 (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p) = Real.sqrt Q * ag5 G p := by
  change (∫ s in Q * τ₁..Q * τ₂,
    aD5 (atR j5 acC G Q hQ a)
      (fun s => p.curve (s / Q))
      (fun s => Q⁻¹ • M13.aB1 G.e9 Q hQ a
        (p.curve (s / Q)) (p.zP (s / Q))) s) = _
  simp_rw [o1q]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ hQ.ne', mul_div_cancel_left₀ _ hQ.ne',
    mul_div_cancel_left₀ _ hQ.ne']
  change (Real.sqrt Q / Q) * (Q * ag5 G p) = _
  field_simp
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
open scoped BigOperators
namespace PoincareMT.bY.Local
end PoincareMT.bY.Local
open scoped Manifold ContDiff Bundle Topology
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
section vOg
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 800000
theorem vOh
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
    ∀ (X : Fin (k + 4) → (y : M) → TangentSpace (𝓡 n) y),
      (∀ j, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X j)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      (∀ j, g.cV x (X j x) ≤ 1) →
      let b := g.orthonormalBasis x
      let ext := fun i => FiberBundle.extend V (b i)
      let ell := fun r =>
        Real.sqrt (∑ γ : Fin (r + 3) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
          g.inner x (K t r (fun j => ext (γ j)) x) (K t r (fun j => ext (γ j)) x))
      |g.inner x (deriv (fun s => K s k (Fin.init X) x) t -
        ∑ i, ∑ j, a x i j • K t (k + 2)
          (Fin.cons (E i) (Fin.cons (E j) (Fin.init X))) x)
          (X (Fin.last (k + 3)) x)| ≤
        ((ap6.doL k).map (fun r =>
          |(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2 * ell r.1 * ell r.2.1)).sum := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  dsimp only
  let g := F.metric t
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
    (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
    x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let K := fun s => arL (F.connection s)
  intro X hX x hx hunit
  let b := g.orthonormalBasis x
  let ext := fun i => FiberBundle.extend V (b i)
  let ell := fun r =>
    Real.sqrt (∑ γ : Fin (r + 3) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
      g.inner x (K t r (fun j => ext (γ j)) x) (K t r (fun j => ext (γ j)) x))
  let low := fun r (Z : Fin (r + 4) → (y : M) → TangentSpace (𝓡 n) y) =>
    g.inner x (K t r (Fin.init Z) x) (Z (Fin.last (r + 3)) x)
  let ev := fun r : ap6 k =>
    ap6.evaluate r (a x) low E X
  let bound := fun r : ap6 k =>
    |(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2 * ell r.1 * ell r.2.1
  have hterm (r : ap6 k) : |ev r| ≤ bound r := by
    have hh := vOi
      (F.connection t) r.1 r.2.1 r.2.2.2 x0 X hX hx hunit
    change |∑ γ : Fin 4 → Fin n,
        (a x (γ 0) (γ 1) * a x (γ 2) (γ 3)) *
          (low r.1 (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inl j))) *
            low r.2.1 (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inr j))))| ≤
      (n : ℝ) ^ 2 * ell r.1 * ell r.2.1 at hh
    dsimp only [ev, ap6.evaluate]
    rw [abs_mul]
    calc
      _ ≤ |(r.2.2.1 : ℝ)| * ((n : ℝ) ^ 2 * ell r.1 * ell r.2.1) :=
        mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = bound r := by dsimp only [bound]; ring
  have hlist (ps : List (ap6 k)) :
      |(ps.map ev).sum| ≤ (ps.map bound).sum := by
    induction ps with
    | nil => simp only [List.map_nil, List.sum_nil, abs_zero, le_refl]
    | cons r ps ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add (hterm r) ih)
  have heq := vOj F ht x0 k X hX hx
  change g.inner x (deriv (fun s => K s k (Fin.init X) x) t -
      ∑ i, ∑ j, a x i j • K t (k + 2)
        (Fin.cons (E i) (Fin.cons (E j) (Fin.init X))) x)
        (X (Fin.last (k + 3)) x) =
      ((ap6.doL k).map ev).sum at heq
  change |g.inner x (deriv (fun s => K s k (Fin.init X) x) t -
      ∑ i, ∑ j, a x i j • K t (k + 2)
        (Fin.cons (E i) (Fin.cons (E j) (Fin.init X))) x)
        (X (Fin.last (k + 3)) x)| ≤
      ((ap6.doL k).map bound).sum
  rw [heq]
  exact hlist _
theorem vOk
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x0 : M) (k : ℕ) {x : M}
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n)) x0).baseSet) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let g := F.metric t
    let V := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
      x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => G.inverse (EuclideanSpace.proj j) i
    let K := fun s => arL (F.connection s)
    let err := fun Y : Fin (k + 3) → (y : M) → TangentSpace (𝓡 n) y =>
      deriv (fun s => K s k Y x) t -
        ∑ i, ∑ j, a i j • K t (k + 2) (Fin.cons (E i) (Fin.cons (E j) Y)) x
    let b := g.orthonormalBasis x
    let ext := fun i => FiberBundle.extend V (b i)
    let ell := fun r =>
      Real.sqrt (∑ γ : Fin (r + 3) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
        g.inner x (K t r (fun j => ext (γ j)) x) (K t r (fun j => ext (γ j)) x))
    |∑ α : Fin (k + 3) → Fin n, ∑ β : Fin (k + 3) → Fin n,
      (∏ j, a (α j) (β j)) * g.inner x (err (fun j => E (α j)))
        (K t k (fun j => E (β j)) x)| ≤
      (n : ℝ) ^ (k + 3) * ell k *
        ((ap6.doL k).map (fun r =>
          |(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2 * ell r.1 * ell r.2.1)).sum := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  dsimp only
  let g := F.metric t
  let V := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
    (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
    x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => G.inverse (EuclideanSpace.proj j) i
  let K := fun s => arL (F.connection s)
  let err := fun Y : Fin (k + 3) → (y : M) → TangentSpace (𝓡 n) y =>
    deriv (fun s => K s k Y x) t -
      ∑ i, ∑ j, a i j • K t (k + 2) (Fin.cons (E i) (Fin.cons (E j) Y)) x
  let ι := Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))
  let b := g.orthonormalBasis x
  let ext := fun i : ι => FiberBundle.extend V (b i)
  let ell := fun r => Real.sqrt (∑ γ : Fin (r + 3) → ι,
    g.inner x (K t r (fun j => ext (γ j)) x) (K t r (fun j => ext (γ j)) x))
  let S := ((ap6.doL k).map (fun r =>
    |(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2 * ell r.1 * ell r.2.1)).sum
  let c := fun (p : ι) (i : Fin n) => theta i x (b p)
  let B := fun (p : ι) (y : M) => ∑ i : Fin n, c p i • E i y
  let coeff := fun (γ : Fin (k + 3) → ι) (α : Fin (k + 3) → Fin n) =>
    ∏ j, c (γ j) (α j)
  have hE (i : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have hB (p : ι) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (B p)) e.baseSet :=
    ContMDiffOn.sum_section (fun i _ => (hE i).const_smul_section)
  have hBx (p : ι) : B p x = b p := by
    simpa only [B, c, FiberBundle.extend_apply_self] using
      (e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V (b p)) hx).symm
  have bHU (p : ι) : g.cV x (B p x) = 1 := by
    rw [hBx]
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rw [RiemannianMetric.cV,
      show g.inner x (b p) (b p) = 1 from b.inner_eq_one p, Real.sqrt_one]
  have expand (L : MultilinearMap ℝ
      (fun _ : Fin (k + 3) => TangentSpace (𝓡 n) x) (TangentSpace (𝓡 n) x))
      (γ : Fin (k + 3) → ι) :
      L (fun j => B (γ j) x) = ∑ α : Fin (k + 3) → Fin n,
        coeff γ α • L (fun j => E (α j) x) := by
    simpa only [B, coeff, MultilinearMap.map_smul_univ] using
      L.map_sum (fun j i => c (γ j) i • E i x)
  have hK (s : ℝ) (γ : Fin (k + 3) → ι) :
      K s k (fun j => B (γ j)) x = ∑ α : Fin (k + 3) → Fin n,
        coeff γ α • K s k (fun j => E (α j)) x := by
    obtain ⟨L, hL⟩ := cR1
      (F.connection s) k x
    have hEL (α : Fin (k + 3) → Fin n) :
        L (fun j => E (α j) x) = K s k (fun j => E (α j)) x :=
      hL e.open_baseSet _ (fun j => hE _) hx
    have hBL : L (fun j => B (γ j) x) = K s k (fun j => B (γ j)) x :=
      hL e.open_baseSet _ (fun j => hB (γ j)) hx
    rw [← hBL, expand]
    simp only [hEL]
  have hK2 (i j : Fin n) (γ : Fin (k + 3) → ι) :
      K t (k + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => B (γ r)))) x =
        ∑ α : Fin (k + 3) → Fin n, coeff γ α •
          K t (k + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => E (α r)))) x := by
    obtain ⟨L, hL⟩ := cR1
      (F.connection t) (k + 2) x
    let L' : MultilinearMap ℝ (fun _ : Fin (k + 3) => TangentSpace (𝓡 n) x)
        (TangentSpace (𝓡 n) x) := (L.curryLeft (E i x)).curryLeft (E j x)
    have hL' (Y : Fin (k + 3) → (y : M) → TangentSpace (𝓡 n) y)
        (hY : ∀ r, ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
          (T% (Y r)) e.baseSet) :
        L' (fun r => Y r x) =
          K t (k + 2) (Fin.cons (E i) (Fin.cons (E j) Y)) x := by
      have hh := hL e.open_baseSet (Fin.cons (E i) (Fin.cons (E j) Y))
        (by intro r; refine Fin.cases (hE i) ?_ r
            intro r; exact Fin.cases (hE j) hY r) hx
      convert hh using 1
      change L (Fin.cons (E i x) (Fin.cons (E j x) (fun r => Y r x))) = _
      congr 1
      funext r
      refine Fin.cases rfl ?_ r
      intro r
      exact Fin.cases rfl (fun _ => rfl) r
    rw [← hL' _ (fun r => hB (γ r)), expand]
    exact Finset.sum_congr rfl fun α _ => congrArg (fun v => coeff γ α • v)
      (hL' _ (fun r => hE (α r)))
  have hKd (α : Fin (k + 3) → Fin n) :
      HasDerivAt (fun s => K s k (fun j => E (α j)) x)
        (deriv (fun s => K s k (fun j => E (α j)) x) t) t := by
    have hh := fQ1
      F.smooth F.connection e.open_baseSet k (fun j _ => E (α j))
      (fun j => (hE (α j)).comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd
        (fun _ hp => hp.2))
    exact (c1C (F.metric 0) e.open_baseSet
      (fun s => K s k (fun j => E (α j))) hh ht).1 x hx
  have aFr (γ : Fin (k + 3) → ι) :
      deriv (fun s => K s k (fun j => B (γ j)) x) t =
        ∑ α : Fin (k + 3) → Fin n,
          coeff γ α • deriv (fun s => K s k (fun j => E (α j)) x) t := by
    have hd : HasDerivAt
        (fun s => ∑ α : Fin (k + 3) → Fin n, coeff γ α • K s k (fun j => E (α j)) x)
        (∑ α : Fin (k + 3) → Fin n,
          coeff γ α • deriv (fun s => K s k (fun j => E (α j)) x) t) t :=
      HasDerivAt.fun_sum (fun α _ => (hKd α).const_smul (coeff γ α))
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hK s γ)).deriv
  have hdiff (γ : Fin (k + 3) → ι) :
      (∑ i, ∑ j, a i j •
        K t (k + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => B (γ r)))) x) =
      ∑ α : Fin (k + 3) → Fin n, coeff γ α •
        ∑ i, ∑ j, a i j •
          K t (k + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => E (α r)))) x := by
    simp only [hK2, Finset.smul_sum, smul_smul]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  have zL (γ : Fin (k + 3) → ι) :
      (∑ α : Fin (k + 3) → Fin n, coeff γ α • err (fun j => E (α j))) =
        err (fun j => B (γ j)) := by
    dsimp only [err]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← aFr, ← hdiff]
  have htrace (i j : Fin n) : a i j = ∑ p : ι, c p i * c p j :=
    cR0 g x0 x hx i j
  have hpair : (∑ α : Fin (k + 3) → Fin n, ∑ β : Fin (k + 3) → Fin n,
      (∏ j, a (α j) (β j)) * g.inner x (err (fun j => E (α j)))
        (K t k (fun j => E (β j)) x)) =
      ∑ γ : Fin (k + 3) → ι,
        g.inner x (err (fun j => B (γ j))) (K t k (fun j => B (γ j)) x) := by
    rw [o3q (g.inner x) a c htrace]
    change (∑ γ : Fin (k + 3) → ι,
      g.inner x (∑ α, coeff γ α • err (fun j => E (α j)))
        (∑ β, coeff γ β • K t k (fun j => E (β j)) x)) = _
    simp only [zL, ← hK]
  have hell : 0 ≤ ell k := Real.sqrt_nonneg _
  have vOl (c : ℝ) (v : TangentSpace (𝓡 n) x) :
      g.cV x (c • v) = |c| * g.cV x v := by
    have hh : g.inner x (c • v) (c • v) = c ^ 2 * g.inner x v v := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [RiemannianMetric.cV, hh, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rfl
  have vOm (v : TangentSpace (𝓡 n) x) (hv : g.cV x v = 0) : v = 0 := by
    by_contra hne
    exact (ne_of_gt (Real.sqrt_pos.mpr (g.pos x v hne))) hv
  have hterm (γ : Fin (k + 3) → ι) :
      |g.inner x (err (fun j => B (γ j))) (K t k (fun j => B (γ j)) x)| ≤ ell k * S := by
    have hv := o3r (F.connection t) k
      e.open_baseSet (fun j => B (γ j)) (fun j => hB _) hx
    change g.cV x (K t k (fun j => B (γ j)) x) ≤
      ell k * ∏ j, g.cV x (B (γ j) x) at hv
    simp only [bHU, Finset.prod_const_one, mul_one] at hv
    by_cases hz : ell k = 0
    · have hv0 := vOm (K t k (fun j => B (γ j)) x)
        (le_antisymm (hv.trans_eq hz) (Real.sqrt_nonneg _))
      rw [hv0, map_zero, abs_zero, hz, zero_mul]
    have hpos : 0 < ell k := lt_of_le_of_ne hell (Ne.symm hz)
    let Z := fun y => (ell k)⁻¹ • K t k (fun j => B (γ j)) y
    have hZ : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Z) e.baseSet :=
      (cBg (F.connection t)
        e.open_baseSet k (fun j => B (γ j)) (fun j => hB _)).const_smul_section
    have jGV : g.cV x (Z x) ≤ 1 := by
      rw [show Z x = (ell k)⁻¹ • K t k (fun j => B (γ j)) x from rfl, vOl,
        abs_of_pos (inv_pos.mpr hpos)]
      calc
        _ ≤ (ell k)⁻¹ * ell k := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hell)
        _ = 1 := inv_mul_cancel₀ hz
    have hb := vOh F ht x0 k
      (Fin.snoc (fun j => B (γ j)) Z)
      (by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa only [Fin.snoc_last] using hZ
        · simpa only [Fin.snoc_castSucc] using hB (γ i)) hx
      (by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa only [Fin.snoc_last] using jGV
        · simpa only [Fin.snoc_castSucc] using (bHU (γ i)).le)
    dsimp only at hb
    simp only [Fin.init_snoc, Fin.snoc_last] at hb
    change |g.inner x (err (fun j => B (γ j)))
      ((ell k)⁻¹ • K t k (fun j => B (γ j)) x)| ≤ S at hb
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at hb
    have hm := mul_le_mul_of_nonneg_left hb hell
    simpa only [← mul_assoc, mul_inv_cancel₀ hz, one_mul] using hm
  have hdim : Fintype.card ι = n := by
    dsimp only [ι]
    rw [Fintype.card_fin, VectorBundle.finrank_eq ℝ V (TangentSpace (𝓡 n)) x,
      finrank_euclideanSpace_fin]
  change |∑ α : Fin (k + 3) → Fin n, ∑ β : Fin (k + 3) → Fin n,
    (∏ j, a (α j) (β j)) * g.inner x (err (fun j => E (α j)))
      (K t k (fun j => E (β j)) x)| ≤ (n : ℝ) ^ (k + 3) * ell k * S
  rw [hpair]
  calc
    _ ≤ ∑ γ : Fin (k + 3) → ι,
        |g.inner x (err (fun j => B (γ j))) (K t k (fun j => B (γ j)) x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _γ : Fin (k + 3) → ι, ell k * S := Finset.sum_le_sum fun γ _ => hterm γ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        hdim, nsmul_eq_mul, Nat.cast_pow]
      ring
theorem vOn
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (k : ℕ) (hk : 0 < k) (H : ℝ) (hH : 1 ≤ H) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let Q := fun (r : ℕ) (s : ℝ) (y : M) =>
      let b := (F.metric s).orthonormalBasis y
      let ext := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
      let K := arL (F.connection s) r
      ∑ γ : Fin (r + 3) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)),
        (F.metric s).inner y (K (fun j => ext (γ j)) y) (K (fun j => ext (γ j)) y)
    let cc := ((ap6.doL k).map
      (fun r => |(r.2.2.1 : ℝ)|)).sum
    let Dk := (n : ℝ) ^ (k + 3) * (n : ℝ) ^ 2 * cc
    let mk := 2 * (n : ℝ) + 2 * ((k + 3 : ℕ) : ℝ) * (n : ℝ) ^ 2
    let L := mk * H + 2 * Dk * (H + H ^ 2)
    (∀ j, j < k → Real.sqrt (Q j t x) ≤ H) →
    IsLocalMax (Q k t) x →
    deriv (fun s => Q k s x) t ≤ L * (Q k t x + 1) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let V := EuclideanSpace ℝ (Fin n)
  let Q := fun (r : ℕ) (s : ℝ) (y : M) =>
    let b := (F.metric s).orthonormalBasis y
    let ext := fun i => FiberBundle.extend V (b i)
    let K := arL (F.connection s) r
    ∑ γ : Fin (r + 3) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)),
      (F.metric s).inner y (K (fun j => ext (γ j)) y) (K (fun j => ext (γ j)) y)
  let ell := fun r => Real.sqrt (Q r t x)
  let ps := ap6.doL k
  let cc := (ps.map (fun r => |(r.2.2.1 : ℝ)|)).sum
  let Dk := (n : ℝ) ^ (k + 3) * (n : ℝ) ^ 2 * cc
  let mk := 2 * (n : ℝ) + 2 * ((k + 3 : ℕ) : ℝ) * (n : ℝ) ^ 2
  let L := mk * H + 2 * Dk * (H + H ^ 2)
  change (∀ j, j < k → ell j ≤ H) → IsLocalMax (Q k t) x →
    deriv (fun s => Q k s x) t ≤ L * (Q k t x + 1)
  intro nW hmax
  have hH0 : 0 ≤ H := (by norm_num : (0 : ℝ) ≤ 1).trans hH
  have hell (r : ℕ) : 0 ≤ ell r := Real.sqrt_nonneg _
  have hQ := o3s
    (F.connection t) k x
  change 0 ≤ Q k t x ∧ Q k t x = ell k ^ 2 at hQ
  have hc : 0 ≤ cc := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hz
    exact abs_nonneg _
  have hD : 0 ≤ Dk := by dsimp only [Dk]; positivity
  have hm : 0 ≤ mk := by dsimp only [mk]; positivity
  have ad7 (r : ap6 k) :
      ell r.1 * ell r.2.1 ≤ H * ell k + H ^ 2 := by
    have hord := r.orders
    by_cases hp : r.1 = k
    · have hq : r.2.1 = 0 := by omega
      simp only [hp, hq]
      have hh := mul_le_mul_of_nonneg_left (nW 0 hk) (hell k)
      nlinarith only [hh, sq_nonneg H]
    by_cases hq : r.2.1 = k
    · have hp0 : r.1 = 0 := by omega
      simp only [hp0, hq]
      have hh := mul_le_mul_of_nonneg_right (nW 0 hk) (hell k)
      nlinarith only [hh, sq_nonneg H]
    have hp' : r.1 < k := by omega
    have hq' : r.2.1 < k := by omega
    have hh := mul_le_mul (nW r.1 hp') (nW r.2.1 hq') (hell r.2.1) hH0
    have he := mul_nonneg hH0 (hell k)
    nlinarith only [hh, he]
  have hsum (rs : List (ap6 k)) :
      (rs.map (fun r => |(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2 * ell r.1 * ell r.2.1)).sum ≤
      (n : ℝ) ^ 2 * (rs.map (fun r => |(r.2.2.1 : ℝ)|)).sum *
        (H * ell k + H ^ 2) := by
    induction rs with
    | nil => simp only [List.map_nil, List.sum_nil, mul_zero, zero_mul, le_refl]
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hh := mul_le_mul_of_nonneg_left (ad7 r)
        (mul_nonneg (abs_nonneg (r.2.2.1 : ℝ)) (sq_nonneg (n : ℝ)))
      calc
        _ = (|(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2) * (ell r.1 * ell r.2.1) +
            (rs.map (fun r => |(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2 * ell r.1 * ell r.2.1)).sum := by ring
        _ ≤ (|(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2) * (H * ell k + H ^ 2) +
            (n : ℝ) ^ 2 * (rs.map (fun r => |(r.2.2.1 : ℝ)|)).sum *
              (H * ell k + H ^ 2) := add_le_add hh ih
        _ = _ := by ring
  let e := trivializationAt V (TangentSpace (𝓡 n)) x
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun (s : ℝ) (y : M) => ContinuousLinearMap.inCoordinates V
    (TangentSpace (𝓡 n)) (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
    x y x y ((F.metric s).inner y)
  let a := fun (s : ℝ) (y : M) (i j : Fin n) => (G s y).inverse (EuclideanSpace.proj j) i
  let K := fun s => arL (F.connection s)
  let kf := fun s (α : Fin (k + 3) → Fin n) => K s k (fun r => E (α r))
  let W := fun s y (α β : Fin (k + 3) → Fin n) => ∏ r, a s y (α r) (β r)
  let pair := fun s (y : M)
      (v w : (Fin (k + 3) → Fin n) → TangentSpace (𝓡 n) y) =>
    ∑ α, ∑ β, W s y α β * (F.metric s).inner y (v α) (w β)
  let q := fun s y => pair s y (fun α => kf s α y) (fun α => kf s α y)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hqQ (s : ℝ) {y : M} (hy : y ∈ e.baseSet) : q s y = Q k s y :=
    lyH (F.connection s) k x hy
  have vOo : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (Q k t) := by
    intro y
    exact (o3t F k ht y).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hqs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q t) e.baseSet :=
    vOo.contMDiffOn.congr (fun y hy => hqQ t hy)
  have heq : q t =ᶠ[𝓝 x] Q k t := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact hqQ t hy
  have c7X : IsLocalMax (q t) x := heq.isLocalMax_iff.mpr hmax
  let N := fun (P A : (y : M) → TangentSpace (𝓡 n) y) y =>
    (F.connection t).connection A y (P y)
  let d := fun (P : (y : M) → TangentSpace (𝓡 n) y) (f : M → ℝ) y =>
    mvfderiv (𝓡 n) f y (P y)
  let lap := ∑ i, ∑ j, a t x i j *
    (d (E i) (d (E j) (q t)) x - d (N (E i) (E j)) (q t) x)
  have ab7 : lap ≤ 0 :=
    vN3 (F.connection t) x hx (q t) hqs c7X
  let next := ∑ i, ∑ j, a t x i j * pair t x
    (fun α => K t (k + 1) (Fin.cons (E i) (fun r => E (α r))) x)
    (fun α => K t (k + 1) (Fin.cons (E j) (fun r => E (α r))) x)
  have hnext : 0 ≤ next :=
    (vOp (F.connection t) k x hx).2
  let P := pair t x
    (fun α => deriv (fun s => kf s α x) t - ∑ i, ∑ j, a t x i j •
      K t (k + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => E (α r)))) x)
    (fun α => kf t α x)
  let S := (ps.map (fun r => |(r.2.2.1 : ℝ)| * (n : ℝ) ^ 2 * ell r.1 * ell r.2.1)).sum
  have hpair := vOk F ht x k hx
  change |P| ≤ (n : ℝ) ^ (k + 3) * ell k * S at hpair
  have hP : P ≤ Dk * ell k * (H * ell k + H ^ 2) := by
    calc
      P ≤ |P| := le_abs_self _
      _ ≤ (n : ℝ) ^ (k + 3) * ell k * S := hpair
      _ ≤ (n : ℝ) ^ (k + 3) * ell k *
          ((n : ℝ) ^ 2 * cc * (H * ell k + H ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum ps) (by positivity)
      _ = _ := by dsimp only [Dk]; ring
  have aj7 : 2 * ell k ≤ Q k t x + 1 := by
    nlinarith only [hQ.2, sq_nonneg (ell k - 1)]
  have hP2 : 2 * P ≤ Dk * (2 * H + H ^ 2) * Q k t x + Dk * H ^ 2 := by
    calc
      2 * P ≤ 2 * (Dk * ell k * (H * ell k + H ^ 2)) := by linarith only [hP]
      _ = 2 * Dk * H * ell k ^ 2 + (Dk * H ^ 2) * (2 * ell k) := by ring
      _ ≤ 2 * Dk * H * Q k t x + (Dk * H ^ 2) * (Q k t x + 1) := by
        rw [← hQ.2]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left aj7
          (mul_nonneg hD (sq_nonneg H)))
      _ = _ := by ring
  let raised := fun i => e.symmL ℝ x ((G t x).inverse (EuclideanSpace.proj i))
  let gAV := ∑ α, ∑ β, W t x α β *
    (F.connection t).e4 x (kf t α x) (kf t β x)
  let gAW := ∑ α, ∑ β, ∑ r : Fin (k + 3),
    2 * (F.connection t).e4 x (raised (β r)) (raised (α r)) *
      (∏ s ∈ Finset.univ.erase r, a t x (α s) (β s)) *
        (F.metric t).inner x (kf t α x) (kf t β x)
  have d7 := vOq (F.connection t) (k + 3) x hx
    (fun α => kf t α x)
  change -2 * gAV + gAW ≤
    mk * (F.connection t).iQ x * q t x at d7
  have kq : (F.connection t).iQ x ≤ H := by
    rw [← o3u (F.connection t) x]
    exact nW 0 hk
  have aMg : -2 * gAV + gAW ≤ mk * H * Q k t x := by
    rw [hqQ t hx] at d7
    exact d7.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left kq hm) hQ.1)
  have alz := vOr F ht k x hx
  change deriv (fun s => q s x) t - lap =
    -2 * next + 2 * P - 2 * gAV + gAW at alz
  have htime : (fun s => q s x) = (fun s => Q k s x) := funext (fun s => hqQ s hx)
  rw [htime] at alz
  have j4 : deriv (fun s => Q k s x) t ≤
      (mk * H + Dk * (2 * H + H ^ 2)) * Q k t x + Dk * H ^ 2 := by
    nlinarith only [alz, ab7, hnext, hP2, aMg]
  have hcoef : mk * H + Dk * (2 * H + H ^ 2) ≤ L := by
    dsimp only [L]
    nlinarith only [mul_nonneg hD (sq_nonneg H)]
  have hconst : Dk * H ^ 2 ≤ L := by
    dsimp only [L]
    nlinarith only [mul_nonneg hm hH0, mul_nonneg hD hH0,
      mul_nonneg hD (sq_nonneg H)]
  calc
    deriv (fun s => Q k s x) t ≤
        (mk * H + Dk * (2 * H + H ^ 2)) * Q k t x + Dk * H ^ 2 := j4
    _ ≤ L * Q k t x + L := add_le_add (mul_le_mul_of_nonneg_right hcoef hQ.1) hconst
    _ = L * (Q k t x + 1) := by ring
theorem vOs
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {T C a : ℝ} (_hT : 0 < T) (F : bY n M (Ico 0 T))
    (hC : ∀ s ∈ Ico 0 T, ∀ x : M, (F.connection s).iQ x ≤ C)
    (ha : 0 < a) (haT : a < T) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    let ell := fun (k : ℕ) (s : ℝ) (x : M) =>
      let b := (F.metric s).orthonormalBasis x
      let ext := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
      let K := arL (F.connection s) k
      Real.sqrt (∑ γ : Fin (k + 3) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
        (F.metric s).inner x (K (fun j => ext (γ j)) x) (K (fun j => ext (γ j)) x))
    ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ico a T, ∀ x : M, ell k s x ≤ A := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let Q := fun (k : ℕ) (s : ℝ) (x : M) =>
    let b := (F.metric s).orthonormalBasis x
    let ext := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
    let K := arL (F.connection s) k
    ∑ γ : Fin (k + 3) → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
      (F.metric s).inner x (K (fun j => ext (γ j)) x) (K (fun j => ext (γ j)) x)
  let ell := fun k s x => Real.sqrt (Q k s x)
  change ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ico a T, ∀ x : M, ell k s x ≤ A
  have hQ0 (k : ℕ) (s : ℝ) (x : M) : 0 ≤ Q k s x :=
    (o3s (F.connection s) k x).1
  have hsm (k : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 T) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Q k p.1 p.2) (s, x) :=
    o3t F k
      (by simpa only [interior_Ico] using hs) x
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      refine ⟨max C 0, le_max_right _ _, ?_⟩
      intro s hs x
      have heq : ell 0 s x = (F.connection s).iQ x :=
        o3u (F.connection s) x
      rw [heq]
      exact (hC s ⟨ha.le.trans hs.1, hs.2⟩ x).trans (le_max_left _ _)
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    choose A hA0 hAb using (fun j : Fin k => ih j j.isLt)
    let H := 1 + ∑ j : Fin k, A j
    have hH : 1 ≤ H := by
      have hh : 0 ≤ ∑ j : Fin k, A j := Finset.sum_nonneg (fun j _ => hA0 j)
      dsimp only [H]
      linarith only [hh]
    have hH0 : 0 ≤ H := (by norm_num : (0 : ℝ) ≤ 1).trans hH
    have nW (s : ℝ) (hs : s ∈ Ico a T) (x : M) (j : ℕ) (hj : j < k) :
        ell j s x ≤ H := by
      have hh : A ⟨j, hj⟩ ≤ ∑ i : Fin k, A i :=
        Finset.single_le_sum (fun i _ => hA0 i) (Finset.mem_univ (⟨j, hj⟩ : Fin k))
      have hb := hAb ⟨j, hj⟩ s hs x
      change ell j s x ≤ A ⟨j, hj⟩ at hb
      dsimp only [H]
      linarith only [hb, hh]
    let cc := ((ap6.doL k).map
      (fun r => |(r.2.2.1 : ℝ)|)).sum
    let Dk := (n : ℝ) ^ (k + 3) * (n : ℝ) ^ 2 * cc
    let mk := 2 * (n : ℝ) + 2 * ((k + 3 : ℕ) : ℝ) * (n : ℝ) ^ 2
    let L := mk * H + 2 * Dk * (H + H ^ 2)
    have hc : 0 ≤ cc := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hz
      exact abs_nonneg _
    have hL : 0 ≤ L := by dsimp only [L, Dk, mk]; positivity
    cases isEmpty_or_nonempty M with
    | inl hM =>
      let : IsEmpty M := hM
      exact ⟨0, le_rfl, fun _ _ x => isEmptyElim x⟩
    | inr hM =>
      let : Nonempty M := hM
      have sO : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (Q k a) := by
        intro x
        exact (hsm k a ⟨ha, haT⟩ x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
      obtain ⟨xa, _, hma⟩ := isCompact_univ.exists_isMaxOn
        (univ_nonempty : (univ : Set M).Nonempty) sO.continuous.continuousOn
      let A0 := Q k a xa
      have eI2 : 0 ≤ A0 := hQ0 k a xa
      have oC (x : M) : Q k a x ≤ A0 := isMaxOn_iff.mp hma x (mem_univ x)
      let B := (A0 + 1) * Real.exp (L * (T - a))
      refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
      intro b hb x
      have hcont : ContinuousOn (fun p : ℝ × M => Q k p.1 p.2) (Icc a b ×ˢ univ) := by
        intro p hp
        exact (hsm k p.1 ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb.2⟩ p.2).continuousAt.continuousWithinAt
      have hdiff (s : ℝ) (hs : s ∈ Ioc a b) (y : M) :
          DifferentiableAt ℝ (fun r => Q k r y) s := by
        have hs' : s ∈ Ioo 0 T := ⟨ha.trans hs.1, hs.2.trans_lt hb.2⟩
        exact ((hsm k s hs' y).comp s
          (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
      have apU (s : ℝ) (hs : s ∈ Ioc a b) (y : M)
          (hmax : IsLocalMax (Q k s) y) :
          deriv (fun r => Q k r y) s ≤ L * (Q k s y + 1) := by
        have hst : s ∈ interior (Ico 0 T) := by
          rw [interior_Ico]
          exact ⟨ha.trans hs.1, hs.2.trans_lt hb.2⟩
        exact vOn F hst k hkpos H hH y
          (nW s ⟨hs.1.le, hs.2.trans_lt hb.2⟩ y) hmax
      have hgrowth := vN4 (Q k) hb.1 hcont hdiff apU oC x
      have hexp : Real.exp (L * (b - a)) ≤ Real.exp (L * (T - a)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hb.2.le a) hL
      have hB : Q k b x ≤ B := by
        have hh := hgrowth.trans (mul_le_mul_of_nonneg_left hexp (by linarith only [eI2]))
        change Q k b x + 1 ≤ B at hh
        linarith only [hh]
      exact Real.sqrt_le_sqrt hB
end vOg
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4000000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qk (𝓡 n) ∞ M]
theorem vOO
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b
    let theta := e.localFrameCoeff (𝓡 n) b
    let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.connection Q y (P y)
    let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.abO A B C y
    let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      N P (R A B C) y - R (N P A) B C y -
        R A (N P B) C y - R A B (N P C) y
    let G := fun y : M =>
      ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
        (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
        x0 y x0 y (g.inner y)
    let a := fun (y : M) (i d : Fin n) =>
      (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj d)) i
    let W := fun (i : Fin n) (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      ∑ d, a y i d • K (E d) A B C y
    let Gamma := fun (y : M) (i j l : Fin n) => theta l y (N (E i) (E j) y)
    let Div := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      ∑ i, (N (E i) (W i A B C) y - W i (N (E i) A) B C y -
        W i A (N (E i) B) C y - W i A B (N (E i) C) y +
        ∑ p, Gamma y i p i • W p A B C y)
    let v := fun (z : V) (i l j k m : Fin n) =>
      theta l (c.symm z) (W i (E j) (E k) (E m) (c.symm z))
    ∀ z ∈ c.target, ∀ l j k m : Fin n,
      let x := c.symm z
      theta l x (Div (E j) (E k) (E m) x) =
        ∑ i, (fderiv ℝ (fun w => v w i l j k m) z (EuclideanSpace.single i 1) +
          ∑ p, (Gamma x i p i * v z p l j k m +
            Gamma x i p l * v z i p j k m - Gamma x i j p * v z i l p k m -
            Gamma x i k p * v z i l j p m - Gamma x i m p * v z i l j k p)) := by
  classical
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.connection Q y (P y)
  let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.abO A B C y
  let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N P (R A B C) y - R (N P A) B C y -
      R A (N P B) C y - R A B (N P C) y
  let G := fun y : M =>
    ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => TangentSpace (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
  let a := fun (y : M) (i d : Fin n) =>
    (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj d)) i
  let W := fun (i : Fin n) (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    ∑ d, a y i d • K (E d) A B C y
  let Gamma := fun (y : M) (i j l : Fin n) => theta l y (N (E i) (E j) y)
  let v := fun (z : V) (i l j k m : Fin n) =>
    theta l (c.symm z) (W i (E j) (E k) (E m) (c.symm z))
  let S := fun Y : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Y) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  have hN (P Q : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) : S (N P Q) :=
    D.baN e.open_baseSet P Q hP hQ
  letI : IsManifold (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  letI : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  have hR (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (R A B C) := by
    have hbr : S (VectorField.mlieBracket (𝓡 n) A B) := by
      intro y hy
      exact ((hA.contMDiffAt (e.open_baseSet.mem_nhds hy)).mlieBracket_vectorField
        (hB.contMDiffAt (e.open_baseSet.mem_nhds hy)) (m := ⊤) (n := ⊤)
        (by simp)).contMDiffWithinAt
    exact ((hN A _ hA (hN B C hB hC)).sub_section
      (hN B _ hB (hN A C hA hC))).sub_section (hN _ C hbr hC)
  have hK (P A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hA : S A) (hB : S B) (hC : S C) : S (K P A B C) :=
    (((hN P _ hP (hR A B C hA hB hC)).sub_section
      (hR _ B C (hN P A hP hA) hB hC)).sub_section
      (hR A _ C hA (hN P B hP hB) hC)).sub_section
      (hR A B _ hA hB (hN P C hP hC))
  have hainv (i d : Fin n) : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => a y i d) e.baseSet := by
    have hf : RiemannianMetric.ahF (fun _ : ℝ => g) univ :=
      (g.contMDiff.comp contMDiff_snd).contMDiffOn
    have hi := (bI5 hf x0).2.2
    have hs := hi.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
    exact (contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hs.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj d)))
  have hW (i : Fin n) (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (W i A B C) :=
    ContMDiffOn.sum_section fun d _ =>
      (hainv i d).smul_section (hK (E d) A B C (hE d) hA hB hC)
  intro z hz l j k m
  let x := c.symm z
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  obtain ⟨TK, hTK⟩ := fQ7 D x
  let TW (i : Fin n) := ∑ d : Fin n, a x i d • TK (E d x)
  have hTW (i : Fin n) (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : W i A B C x = TW i (A x) (B x) (C x) := by
    simp only [W, TW, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro d _
    rw [hTK e.open_baseSet (E d) A B C (hE d) hA hB hC hx]
  have hrec (Y : (y : M) → TangentSpace (𝓡 n) y) :
      Y x = ∑ p, theta p x (Y x) • E p x :=
    e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hx
  have lyR (i : Fin n) :
      theta l x (W i (N (E i) (E j)) (E k) (E m) x) =
        ∑ p, Gamma x i j p * v z i l p k m := by
    rw [hTW i _ _ _ (hN _ _ (hE i) (hE j)) (hE k) (hE m), hrec (N (E i) (E j))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← hTW i _ _ _ (hE p) (hE k) (hE m)]
  have lyS (i : Fin n) :
      theta l x (W i (E j) (N (E i) (E k)) (E m) x) =
        ∑ p, Gamma x i k p * v z i l j p m := by
    rw [hTW i _ _ _ (hE j) (hN _ _ (hE i) (hE k)) (hE m), hrec (N (E i) (E k))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← hTW i _ _ _ (hE j) (hE p) (hE m)]
  have lyT (i : Fin n) :
      theta l x (W i (E j) (E k) (N (E i) (E m)) x) =
        ∑ p, Gamma x i m p * v z i l j k p := by
    rw [hTW i _ _ _ (hE j) (hE k) (hN _ _ (hE i) (hE m)), hrec (N (E i) (E m))]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← hTW i _ _ _ (hE j) (hE k) (hE p)]
  have lC (f : M → ℝ) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet)
      (i : Fin n) : mvfderiv (𝓡 n) f x (E i x) =
      fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) := by
    have hcs : MDifferentiableAt 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at hh
      rwa [c.right_inv hz] at hh
    have hframe : E i x = e.symmL ℝ x (EuclideanSpace.single i 1) := by
      calc
        E i x = e.basisAt b hx i := e.localFrame_apply_of_mem_baseSet b hx
        _ = e.symm x (EuclideanSpace.single i 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, b,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = e.symmL ℝ x (EuclideanSpace.single i 1) := (e.symmL_apply hx _).symm
    have hfd : fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) f x (e.symmL ℝ x (EuclideanSpace.single i 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z (EuclideanSpace.single i 1) = _
      have hff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (c.symm z) :=
        (hf.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
      rw [mvfderiv_comp_apply z hff hcs (EuclideanSpace.single i 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) f x) hframe).trans hfd.symm
  have hout (i : Fin n) :
      theta l x (N (E i) (W i (E j) (E k) (E m)) x) =
        fderiv ℝ (fun w => v w i l j k m) z (EuclideanSpace.single i 1) +
          ∑ p, Gamma x i p l * v z i p j k m := by
    have hh := jG1 D x0 (W i (E j) (E k) (E m))
      (hW i _ _ _ (hE j) (hE k) (hE m)) hx i l
    change theta l x (N (E i) (W i (E j) (E k) (E m)) x) =
      mvfderiv (𝓡 n) (fun y => theta l y (W i (E j) (E k) (E m) y)) x (E i x) +
        ∑ p, Gamma x i p l * theta p x (W i (E j) (E k) (E m) x) at hh
    exact hh.trans (congrArg (fun r : ℝ => r +
      ∑ p, Gamma x i p l * theta p x (W i (E j) (E k) (E m) x))
        (lC _ (contMDiffOn_localFrameCoeff b e.open_baseSet subset_rfl
          (hW i _ _ _ (hE j) (hE k) (hE m)) l) i))
  have fQ8 (i : Fin n) :
      theta l x (∑ p, Gamma x i p i • W p (E j) (E k) (E m) x) =
        ∑ p, Gamma x i p i * v z p l j k m := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul]
    rfl
  change theta l x (∑ i, (N (E i) (W i (E j) (E k) (E m)) x -
    W i (N (E i) (E j)) (E k) (E m) x - W i (E j) (N (E i) (E k)) (E m) x -
    W i (E j) (E k) (N (E i) (E m)) x +
    ∑ p, Gamma x i p i • W p (E j) (E k) (E m) x)) =
      ∑ i, (fderiv ℝ (fun w => v w i l j k m) z (EuclideanSpace.single i 1) +
        ∑ p, (Gamma x i p i * v z p l j k m +
          Gamma x i p l * v z i p j k m - Gamma x i j p * v z i l p k m -
          Gamma x i k p * v z i l j p m - Gamma x i m p * v z i l j k p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add, map_sub, map_sub, map_sub, hout i, lyR i, lyS i, lyT i, fQ8 i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem vOy
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) :
    let V := EuclideanSpace ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (TangentSpace (𝓡 n)) x0
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b
    let theta := e.localFrameCoeff (𝓡 n) b
    let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.connection Q y (P y)
    let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      D.abO A B C y
    let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
      N P (R A B C) y - R (N P A) B C y -
        R A (N P B) C y - R A B (N P C) y
    let Gamma := fun (y : M) (i j l : Fin n) => theta l y (N (E i) (E j) y)
    let rho := fun (z : V) (l j k m : Fin n) =>
      theta l (c.symm z) (R (E j) (E k) (E m) (c.symm z))
    ∀ z ∈ c.target, ∀ d l j k m : Fin n,
      let x := c.symm z
      theta l x (K (E d) (E j) (E k) (E m) x) =
        fderiv ℝ (fun w => rho w l j k m) z (EuclideanSpace.single d 1) +
          ∑ p, (Gamma x d p l * rho z p j k m - Gamma x d j p * rho z l p k m -
            Gamma x d k p * rho z l j p m - Gamma x d m p * rho z l j k p) := by
  classical
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (TangentSpace (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let N := fun (P Q : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.connection Q y (P y)
  let R := fun (A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    D.abO A B C y
  let K := fun (P A B C : (y : M) → TangentSpace (𝓡 n) y) (y : M) =>
    N P (R A B C) y - R (N P A) B C y -
      R A (N P B) C y - R A B (N P C) y
  let Gamma := fun (y : M) (i j l : Fin n) => theta l y (N (E i) (E j) y)
  let rho := fun (z : V) (l j k m : Fin n) =>
    theta l (c.symm z) (R (E j) (E k) (E m) (c.symm z))
  let S := fun Y : (y : M) → TangentSpace (𝓡 n) y =>
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Y) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  have hN (P Q : (y : M) → TangentSpace (𝓡 n) y)
      (hP : S P) (hQ : S Q) : S (N P Q) :=
    D.baN e.open_baseSet P Q hP hQ
  letI : IsManifold (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  letI : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  have hR (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (R A B C) := by
    have hbr : S (VectorField.mlieBracket (𝓡 n) A B) := by
      intro y hy
      exact ((hA.contMDiffAt (e.open_baseSet.mem_nhds hy)).mlieBracket_vectorField
        (hB.contMDiffAt (e.open_baseSet.mem_nhds hy)) (m := ⊤) (n := ⊤)
        (by simp)).contMDiffWithinAt
    exact ((hN A _ hA (hN B C hB hC)).sub_section
      (hN B _ hB (hN A C hA hC))).sub_section (hN _ C hbr hC)
  intro z hz d l j k m
  let x := c.symm z
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  obtain ⟨TR, hTR⟩ := cmH D x
  have heval (A B C : (y : M) → TangentSpace (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : R A B C x = TR (A x) (B x) (C x) :=
    ((hTR (A x) (B x) (C x)).trans
      (bSd D e.open_baseSet A B C hA hB hC hx)).symm
  have hrec (Y : (y : M) → TangentSpace (𝓡 n) y) :
      Y x = ∑ p, theta p x (Y x) • E p x :=
    e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hx
  have lyR : theta l x (R (N (E d) (E j)) (E k) (E m) x) =
      ∑ p, Gamma x d j p * rho z l p k m := by
    rw [heval _ _ _ (hN _ _ (hE d) (hE j)) (hE k) (hE m), hrec (N (E d) (E j))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← heval _ _ _ (hE p) (hE k) (hE m)]
  have lyS : theta l x (R (E j) (N (E d) (E k)) (E m) x) =
      ∑ p, Gamma x d k p * rho z l j p m := by
    rw [heval _ _ _ (hE j) (hN _ _ (hE d) (hE k)) (hE m), hrec (N (E d) (E k))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← heval _ _ _ (hE j) (hE p) (hE m)]
  have lyT : theta l x (R (E j) (E k) (N (E d) (E m)) x) =
      ∑ p, Gamma x d m p * rho z l j k p := by
    rw [heval _ _ _ (hE j) (hE k) (hN _ _ (hE d) (hE m)), hrec (N (E d) (E m))]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← heval _ _ _ (hE j) (hE k) (hE p)]
  have lC (f : M → ℝ) (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet) :
      mvfderiv (𝓡 n) f x (E d x) =
        fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single d 1) := by
    have hcs : MDifferentiableAt 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at hh
      rwa [c.right_inv hz] at hh
    have hframe : E d x = e.symmL ℝ x (EuclideanSpace.single d 1) := by
      calc
        E d x = e.basisAt b hx d := e.localFrame_apply_of_mem_baseSet b hx
        _ = e.symm x (EuclideanSpace.single d 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, b,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = e.symmL ℝ x (EuclideanSpace.single d 1) := (e.symmL_apply hx _).symm
    have hfd : fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single d 1) =
        mvfderiv (𝓡 n) f x (e.symmL ℝ x (EuclideanSpace.single d 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z (EuclideanSpace.single d 1) = _
      have hff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (c.symm z) :=
        (hf.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
      rw [mvfderiv_comp_apply z hff hcs (EuclideanSpace.single d 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) f x) hframe).trans hfd.symm
  have hout : theta l x (N (E d) (R (E j) (E k) (E m)) x) =
      fderiv ℝ (fun w => rho w l j k m) z (EuclideanSpace.single d 1) +
        ∑ p, Gamma x d p l * rho z p j k m := by
    have hh := jG1 D x0 (R (E j) (E k) (E m))
      (hR _ _ _ (hE j) (hE k) (hE m)) hx d l
    change theta l x (N (E d) (R (E j) (E k) (E m)) x) =
      mvfderiv (𝓡 n) (fun y => theta l y (R (E j) (E k) (E m) y)) x (E d x) +
        ∑ p, Gamma x d p l * theta p x (R (E j) (E k) (E m) x) at hh
    exact hh.trans (congrArg (fun r : ℝ => r +
      ∑ p, Gamma x d p l * theta p x (R (E j) (E k) (E m) x))
        (lC _ (contMDiffOn_localFrameCoeff b e.open_baseSet subset_rfl
          (hR _ _ _ (hE j) (hE k) (hE m)) l)))
  change theta l x (N (E d) (R (E j) (E k) (E m)) x -
    R (N (E d) (E j)) (E k) (E m) x - R (E j) (N (E d) (E k)) (E m) x -
    R (E j) (E k) (N (E d) (E m)) x) =
      fderiv ℝ (fun w => rho w l j k m) z (EuclideanSpace.single d 1) +
        ∑ p, (Gamma x d p l * rho z p j k m - Gamma x d j p * rho z l p k m -
          Gamma x d k p * rho z l j p m - Gamma x d m p * rho z l j k p)
  rw [map_sub, map_sub, map_sub, hout, lyR, lyS, lyT]
  simp only [Finset.sum_sub_distrib]
  ring
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M]
theorem lhg
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (F : bY 3 M (Set.Ico a b))
    (jo : kD.{u})
    (oC : b4s (F.connection a) a) :
    ibh a b F := by
  have hlog : ∀ t ∈ Set.Ico a b, ∀ x : M,
      0 < (F.connection t).agn x →
        2 * (F.connection t).agn x *
            (Real.log ((F.connection t).agn x) +
              Real.log (1 + t) - 3) ≤
          (F.connection t).aF x := by
    exact (bY.Frame.uRg ha hab F jo
      oC.2.1 oC.2.2).2
  have hbounds := uRh ha hab F jo oC.2.1 hlog
  exact
    { daK := fun t ht => ⟨ha.trans ht.1, hbounds.1 t ht, hlog t ht⟩
      uRi := hbounds.2.1
      uRj := hbounds.2.2
      uRk := continuous_const.mul (continuous_id.max continuous_const) }
end PoincareMT
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
theorem qcH (α : ℝ → M) {a l c r : ℝ}
    (hlc : l < c) (hcr : c < r)
    (Y Z : ∀ s, Qd (𝓡 n) (α s))
    (hY : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s)) (Icc a c))
    (hZ : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Z s)) (Icc l r))
    (heq : ∀ s ∈ Icc l c, Y s = Z s) :
    Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (if s ≤ c then Y s else Z s)) (Icc a r) := by
  have hleft : ∀ s ∈ Icc a c,
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
          (if s ≤ c then Y s else Z s) =
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s) := by
    intro s hs
    rw [if_pos hs.2]
  have hright : ∀ s ∈ Icc l r,
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
          (if s ≤ c then Y s else Z s) =
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Z s) := by
    intro s hs
    by_cases hsc : s ≤ c
    · rw [if_pos hsc, heq s ⟨hs.1, hsc⟩]
    · rw [if_neg hsc]
  intro s hs
  by_cases hsc : s < c
  · have cA8 : s ∈ Icc a c := ⟨hs.1, hsc.le⟩
    apply ((hY s cA8).congr_of_mem hleft cA8).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Iio c, Iio_mem_nhds hsc, ?_⟩
    intro t ht
    exact ⟨ht.2.1, ht.1.le⟩
  · have hcs : c ≤ s := le_of_not_gt hsc
    have eui : s ∈ Icc l r := ⟨hlc.le.trans hcs, hs.2⟩
    apply ((hZ s eui).congr_of_mem hright eui).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Ioi l, Ioi_mem_nhds (hlc.trans_le hcs), ?_⟩
    intro t ht
    exact ⟨ht.1.le, ht.2.2⟩
set_option maxHeartbeats 1500000 in
theorem yY9 {J S U : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (hU : IsOpen U) (hSU : S ⊆ U)
    (hα : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    {a l c r : ℝ} (hal : a ≤ l) (hlc : l < c) (hcr : c < r)
    {f g : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hf : bQn F T α S a c f) (hg : bQn F T α S l r g)
    (heq : EqOn f g (Icc l c)) :
    bQn F T α S a r (fun s ↦ if s ≤ c then f s else g s) := by
  let q := fun s ↦ if s ≤ c then f s else g s
  have har : a < r := (hal.trans_lt hlc).trans hcr
  have hqS : Icc a r ⊆ S := by
    intro s hs
    by_cases hsc : s ≤ c
    · exact hf.adn ⟨hs.1, hsc⟩
    · exact hg.adn ⟨hlc.le.trans (le_of_not_ge hsc), hs.2⟩
  have hqY : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (E := Qd (𝓡 n))
        (Qa ℝ (Fin n)) (α s) (q s).1) (Icc a r) := by
    have h := qcH α hlc hcr (fun s ↦ (f s).1) (fun s ↦ (g s).1)
      hf.bWC hg.bWC (fun s hs ↦ congrArg Prod.fst (heq hs))
    convert h using 1
    funext s
    dsimp only [q]
    split_ifs <;> rfl
  have hqP : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (E := Qd (𝓡 n))
        (Qa ℝ (Fin n)) (α s) (q s).2) (Icc a r) := by
    have h := qcH α hlc hcr (fun s ↦ (f s).2) (fun s ↦ (g s).2)
      hf.caB hg.caB (fun s hs ↦ congrArg Prod.snd (heq hs))
    convert h using 1
    funext s
    dsimp only [q]
    split_ifs <;> rfl
  obtain ⟨EY⟩ := iEj har hU (hqS.trans hSU) α hα
    (fun s ↦ (q s).1) hqY
  obtain ⟨EP⟩ := iEj har hU (hqS.trans hSU) α hα
    (fun s ↦ (q s).2) hqP
  have hαs (s : ℝ) (hs : s ∈ S) : Qy (𝓘(ℝ, ℝ)) (𝓡 n) α s :=
    ((hα s (hSU hs)).contMDiffAt (hU.mem_nhds (hSU hs))).mdifferentiableAt (by simp)
  have hlocal {d e : ℝ} (hde : bQn F T α S d e q)
      (hsub : Icc d e ⊆ Icc a r) :
      ∀ s ∈ Icc d e,
        ajM F (fun v ↦ T - v ^ 2) α
          (fun v ↦ (q v).1) (Icc a r) EY s = (q s).2 ∧
        ∀ W : Qd (𝓡 n) (α s),
          cvF F T α S s (q s).1 (q s).2
            (ajM F (fun v ↦ T - v ^ 2) α
              (fun v ↦ (q v).2) (Icc a r) EP s) W = 0 := by
    have dOs := hde.lvM
      (fun s hs ↦ hαs s (hde.adn hs))
      (deE hsub EY) (deE hsub EP)
    intro s hs
    have hDY := f1s F (fun v ↦ T - v ^ 2) hsub EY
      (uniqueDiffOn_Icc har s (hsub hs)) (uniqueDiffOn_Icc hde.ordered s hs)
      (hαs s (hde.adn hs))
    have hDP := f1s F (fun v ↦ T - v ^ 2) hsub EP
      (uniqueDiffOn_Icc har s (hsub hs)) (uniqueDiffOn_Icc hde.ordered s hs)
      (hαs s (hde.adn hs))
    refine ⟨hDY.trans (dOs.1 s hs), ?_⟩
    intro W
    rw [hDP]
    exact dOs.2 s hs W
  have hleft : bQn F T α S a c q := hf.congr (by
    intro s hs
    simp only [q, if_pos hs.2])
  have hright : bQn F T α S l r q := hg.congr (by
    intro s hs
    dsimp only [q]
    split_ifs with hsc
    · exact (heq ⟨hs.1, hsc⟩).symm
    · rfl)
  have hpoint : ∀ s ∈ Icc a r,
      ajM F (fun v ↦ T - v ^ 2) α
        (fun v ↦ (q v).1) (Icc a r) EY s = (q s).2 ∧
      ∀ W : Qd (𝓡 n) (α s),
        cvF F T α S s (q s).1 (q s).2
          (ajM F (fun v ↦ T - v ^ 2) α
            (fun v ↦ (q v).2) (Icc a r) EP s) W = 0 := by
    intro s hs
    by_cases hsc : s ≤ c
    · exact hlocal hleft (Icc_subset_Icc le_rfl hcr.le) s ⟨hs.1, hsc⟩
    · exact hlocal hright (Icc_subset_Icc hal le_rfl) s
        ⟨hlc.le.trans (le_of_not_ge hsc), hs.2⟩
  exact ⟨har, hqS, hqY, hqP, EY, EP,
    fun s hs ↦ (hpoint s hs).1, fun s hs ↦ (hpoint s hs).2⟩
theorem qcF {J S U : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (hU : IsOpen U) (hSU : S ⊆ U)
    (hα : Qj (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U) :
    ijb (bQn F T α S) where
  restrict hac hcd hdb h := h.restrict (fun s hs ↦
    ((hα s (hSU (h.adn hs))).contMDiffAt
      (hU.mem_nhds (hSU (h.adn hs)))).mdifferentiableAt (by simp)) hac hcd hdb
  paste hal hlc hcr hf hg heq := yY9 F T α hU hSU hα hal hlc hcr hf hg heq
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  [ConnectedSpace M] [T3Space M]
theorem gL5 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₂ : τ₂ ≤ iE) (p : adA F T τ₁ τ₂)
    (hp : ccp F T τ₁ τ₂ p) :
    Nonempty (bGh p) := by
  apply yV9 jo p
    (jGs jo ko acn hτ₂ p hp)
  intro s hs
  obtain ⟨a, b, x, aGI, hab, hAa, hbB, hsab, iJ, hsrc, _, _, zW⟩ :=
    qbq jo ko acn hτ₂ p hp hs
  exact ⟨a, b, x, aGI, hab, hsab, Icc_subset_Icc hAa hbB, iJ, hsrc, zW⟩
end PoincareMT.acL
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
theorem yXo {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (c : Qa ℝ (Fin n) → Qa ℝ (Fin n))
    (hc : Ql ℝ ∞ c (extChartAt (𝓡 n) x y)) :
    Qq (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p
        (oX x (c (extChartAt (𝓡 n) x p)) p)) y := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x
  apply (e.contMDiffAt_iff (x₀ := y)
    (f := fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p
      (oX x (c (extChartAt (𝓡 n) x p)) p)) (e.mem_source.mpr hy)).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have h := hc.contMDiffAt.comp y (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hy)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hy] with p hp
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
  exact e.continuousLinearMapAt_symmL hp _
set_option maxHeartbeats 4000000 in
theorem yXp {J C : Set ℝ}
    (F : bY n M J) (T : ℝ) (x : M) (hC : UniqueDiffOn ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C)
    (v w : Qa ℝ (Fin n)) :
    Qc ℝ ∞ (fun q ↦ aVN F T x C (s, q) v w)
      (extChartAt (𝓡 n) x).target := by
  let k : Qa ℝ (Fin n) →
      (ℝ × Qa ℝ (Fin n)) ×
        (Qa ℝ (Fin n) × Qa ℝ (Fin n)) := fun q ↦ ((s, q), (v, w))
  have hk : Qg ℝ ∞ k := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hm : MapsTo k (extChartAt (𝓡 n) x).target
      ((C ×ˢ (extChartAt (𝓡 n) x).target) ×ˢ univ) :=
    fun q hq ↦ ⟨⟨hs, hq⟩, mem_univ (v, w)⟩
  have h := (gMh F T x hC htime).comp hk.contDiffOn hm
  exact h
theorem fQq {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w : Qa ℝ (Fin n)) :
    aVN F T x C (s, extChartAt (𝓡 n) x y) v w =
      aVN F T x C (s, extChartAt (𝓡 n) x y) w v := by
  let D := F.connection (T - s ^ 2)
  have hframe (z : Qa ℝ (Fin n)) :=
    ((aXO x z y hy).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h := D.connection.torsion_eq_zero_iff.mp D.aTg (hframe v) (hframe w)
  rw [dbP hy v w] at h
  have heq := sub_eq_zero.mp h
  rw [doz F T htime hy hs,
    doz F T htime hy hs] at heq
  let e := trivializationAt (Qa ℝ (Fin n)) (Qd (𝓡 n)) x
  have heq' := congrArg (e.continuousLinearMapAt ℝ y) heq
  change e.continuousLinearMapAt ℝ y
      (e.symmL ℝ y (aVN F T x C (s, extChartAt (𝓡 n) x y) v w)) =
    e.continuousLinearMapAt ℝ y
      (e.symmL ℝ y (aVN F T x C (s, extChartAt (𝓡 n) x y) w v)) at heq'
  simpa only [e.continuousLinearMapAt_symmL hy] using heq'
set_option maxHeartbeats 1500000 in
theorem yXq {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : UniqueDiffOn ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (u v z : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).curvature y
        (oX x u y) (oX x v y) (oX x z y) =
      oX x
        (fderiv ℝ (fun q ↦ aVN F T x C (s, q) v z)
            (extChartAt (𝓡 n) x y) u -
          fderiv ℝ (fun q ↦ aVN F T x C (s, q) u z)
            (extChartAt (𝓡 n) x y) v +
          aVN F T x C (s, extChartAt (𝓡 n) x y) u
            (aVN F T x C (s, extChartAt (𝓡 n) x y) v z) -
          aVN F T x C (s, extChartAt (𝓡 n) x y) v
            (aVN F T x C (s, extChartAt (𝓡 n) x y) u z)) y := by
  let D := F.connection (T - s ^ 2)
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have ht := e.map_source hy'
  let Γ := fun q ↦ aVN F T x C (s, q)
  have hΓ (a b : Qa ℝ (Fin n)) : Ql ℝ ∞ (fun q ↦ Γ q a b) (e y) :=
    ((yXp F T x hC htime hs a b) _ ht).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds ht)
  have heq (a b : Qa ℝ (Fin n)) :
      ∀ᶠ p in 𝓝 y, D.connection (oX x b) p (oX x a p) =
        oX x (Γ (e p) a b) p := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy] with p hp
    exact doz F T htime hp hs a b
  have hX (a b : Qa ℝ (Fin n)) :
      Qq (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p
          (D.connection (oX x b) p (oX x a p))) y := by
    apply (yXo hy (fun q ↦ Γ q a b) (hΓ a b)).congr_of_eventuallyEq
    filter_upwards [heq a b] with p hp
    exact congrArg (fun v : Qd (𝓡 n) p ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p v) hp
  have hconn (a b c : Qa ℝ (Fin n)) :=
    j14 F T htime hy hs
      (fun p ↦ D.connection (oX x c) p (oX x b p)) (hX b c)
      (fun q ↦ Γ q b c) ((hΓ b c).differentiableAt (by simp)) (heq b c) a
  have kq := (jo.acO n M (F.metric (T - s ^ 2)) D).2.2.2.2
    (chartAt (Qa ℝ (Fin n)) x).source
    (chartAt (Qa ℝ (Fin n)) x).open_source
    (oX x u) (oX x v) (oX x z)
    (aXO x u) (aXO x v) (aXO x z) y hy
  rw [← kq]
  unfold aO.abO
  rw [dbP hy u v, map_zero, sub_zero, hconn u v z, hconn v u z]
  simp only [oX, map_add, map_sub]
  abel
theorem qbS {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : UniqueDiffOn ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (u v w z : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).jW y
        (oX x u y) (oX x v y) (oX x w y) (oX x z y) =
      ac9 F T x (s, extChartAt (𝓡 n) x y)
        (fderiv ℝ (fun q ↦ aVN F T x C (s, q) v z)
            (extChartAt (𝓡 n) x y) u -
          fderiv ℝ (fun q ↦ aVN F T x C (s, q) u z)
            (extChartAt (𝓡 n) x y) v +
          aVN F T x C (s, extChartAt (𝓡 n) x y) u
            (aVN F T x C (s, extChartAt (𝓡 n) x y) v z) -
          aVN F T x C (s, extChartAt (𝓡 n) x y) v
            (aVN F T x C (s, extChartAt (𝓡 n) x y) u z)) w := by
  unfold aO.jW
  rw [yXq F jo T hC htime hy hs u v z, a5H F T hy s]
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
theorem eXf {J C U : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) (hU : IsOpen U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qc ℝ ∞ c U)
    (hsrc : MapsTo α (C ∩ U) (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qd (𝓡 n) (α s))
    (hY : ∀ s ∈ C ∩ U, oX x (c s) (α s) = Y s)
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C) (hsU : s ∈ U)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qy (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y C E s =
      oX x (deriv c s) (α s) +
        (F.connection (time s)).connection (oX x (c s)) (α s)
          (oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s)) := by
  have hD := hC.inter (hU.mem_nhds hsU)
  rw [f1s F time inter_subset_left E hC hD hα]
  exact iEg F time hU inter_subset_right x α c hc
    hsrc Y hY (deE inter_subset_left E) ⟨hs, hsU⟩ hD hα
def bUq {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (x : M) : Set (ℝ × ℝ) :=
  V.awH ∩ (fun z : ℝ × ℝ ↦ V.wJ z.1 z.2) ⁻¹'
    (chartAt (Qa ℝ (Fin n)) x).source
def aDu {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (x : M) (z : ℝ × ℝ) : Qa ℝ (Fin n) :=
  extChartAt (𝓡 n) x (V.wJ z.1 z.2)
theorem cn5 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (x : M) : IsOpen (bUq V x) :=
  V.azM.continuousOn.isOpen_inter_preimage V.aKW
    (chartAt (Qa ℝ (Fin n)) x).open_source
theorem cCX {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (x : M) :
    Qc ℝ ∞ (aDu V x) (bUq V x) := by
  have h := (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp
    (V.azM.mono inter_subset_left) (fun z hz ↦ by
      simpa only [extChartAt_source] using hz.2)
  apply ContMDiffOn.contDiffOn
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h
set_option maxHeartbeats 1800000 in
theorem f1r {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    {x : M} {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    cCU V D s hs =
      oX x
        (apJ (apJ (aDu V x)) (s, 0) +
          aVN F T x (abF τ₁ τ₂)
            (s, aDu V x (s, 0))
            (apJ (aDu V x) (s, 0))
            (apJ (aDu V x) (s, 0))) (V.ac1 s) := by
  let C := abF τ₁ τ₂
  let Ω := bUq V x
  let q := aDu V x
  let α := V.wJ s
  let U := (fun u : ℝ ↦ (s, u)) ⁻¹' Ω
  let c := fun u : ℝ ↦ apJ q (s, u)
  have hΩ : IsOpen Ω := cn5 V x
  have hq : Qc ℝ ∞ q Ω := cCX V x
  have hU : IsOpen U := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have aO7 : (0 : ℝ) ∈ U := ⟨V.aA2 ⟨hs, hzero⟩, hx⟩
  have hc : Qc ℝ ∞ c U :=
    (b5a hΩ q hq).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun u hu ↦ hu)
  have hα (u : ℝ) (hu : u ∈ U) : Qy (𝓘(ℝ, ℝ)) (𝓡 n) α u :=
    (((V.azM (s, u) hu.1).contMDiffAt
      (V.aKW.mem_nhds hu.1)).mdifferentiableAt (by simp)).comp u
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hsrc : MapsTo α (V.afZ ∩ U)
      (chartAt (Qa ℝ (Fin n)) x).source := fun u hu ↦ hu.2.2
  have aaL (u : ℝ) (hu : u ∈ V.afZ ∩ U) :
      oX x (c u) (α u) = acy (n := n) α V.afZ u := by
    have hd := (bCn q
      (((hq (s, u) hu.2).contDiffAt (hΩ.mem_nhds hu.2)).differentiableAt (by simp))).deriv
    change deriv ((extChartAt (𝓡 n) x) ∘ α) u = c u at hd
    rw [← hd, deD (hsrc hu) (hα u hu.2)]
    unfold acy jV
    change (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) α u) 1 =
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) α (Ioo (-V.radius) V.radius) u) 1
    rw [mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu.1)]
  have hpb := eXf F (fun _ ↦ T - s ^ 2)
    hU x α c hc hsrc _ aaL (D.c1o s hs) hzero aO7
      (isOpen_Ioo.uniqueDiffWithinAt hzero) (hα 0 aO7)
  have hdc := (bCn (apJ q)
    ((((b5a hΩ q hq) (s, 0) aO7).contDiffAt
      (hΩ.mem_nhds aO7)).differentiableAt (by simp))).deriv
  have hdq := (bCn q
    (((hq (s, 0) aO7).contDiffAt (hΩ.mem_nhds aO7)).differentiableAt (by simp))).deriv
  change deriv c 0 = apJ (apJ q) (s, 0) at hdc
  change deriv ((extChartAt (𝓡 n) x) ∘ α) 0 = apJ q (s, 0) at hdq
  have htime (r : ℝ) (hr : r ∈ C) : T - r ^ 2 ∈ J := by
    apply p.agF
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg τ₁).trans hr.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hr.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hr.2]
  change cCU V D s hs = _ at hpb
  rw [hpb, hdc, hdq]
  change oX x (apJ (apJ q) (s, 0))
      (V.ac1 s) +
    (F.connection (T - s ^ 2)).connection
      (oX x (apJ q (s, 0))) (V.ac1 s)
      (oX x (apJ q (s, 0)) (V.ac1 s)) = _
  rw [doz F T htime hx hs]
  exact ((trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n)) x).symmL ℝ (V.ac1 s)).map_add _ _ |>.symm
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  [ConnectedSpace M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y4w
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (akk : aKl F T iE)
    (G : alj F T iE p) (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS)
    (hpos : 0 < bQo G τ x)
    (hzero : deriv (fun s ↦ bQo G s x) τ = 0) :
    let q := G.gamma (apY (F.metric T) p x) τ
    ∀ v w : TangentSpace (𝓡 n) q,
      (F.connection (T - τ)).e4 q v w +
        (F.connection (T - τ)).k8 (fun y ↦ aat F T p y τ) q v w =
          (F.metric (T - τ)).inner q v w / (2 * τ) := by
  let Z := apY (F.metric T) p x
  let q := G.gamma Z τ
  have hsrc : (Z, τ) ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have aKg : (q, τ) ∈ G.cBb := by
    simpa only [alj.cBb, G.cgM, q] using
      G.aJi.map_source hsrc
  let r := G.cBc (q, τ) aKg
  have hprod := (j2J ko hL akk G x hreg).deriv
  rw [hzero] at hprod
  have hres := (mul_eq_zero.mp hprod.symm).resolve_left hpos.ne'
  obtain ⟨hd, hg, _⟩ := akk.dFZ p q τ r
  rw [(gMr r).deriv_eq] at hd
  rw [j2y r] at hg
  have hsum : deriv (fun s ↦ aat F T p q s) τ +
      aTL F T (fun z ↦ aat F T p z.1 z.2) τ q =
        -bwq F T r.path.curve r.bI3 τ /
          (2 * τ * Real.sqrt τ) := by
    rw [hd, hg]
    ring
  have cAc : cic F T r.representative τ q =
      (n : ℝ) / (2 * τ) - (F.connection (T - τ)).aF q -
        bwq F T r.path.curve r.bI3 τ /
          (2 * τ * Real.sqrt τ) := by
    rw [mjJ r]
    change (F.connection (T - τ)).laplacian (fun y ↦ aat F T p y τ) q = _
    change (F.connection (T - τ)).aF q +
      (F.connection (T - τ)).laplacian (fun y ↦ aat F T p y τ) q -
      (deriv (fun s ↦ aat F T p q s) τ +
        aTL F T (fun z ↦ aat F T p z.1 z.2) τ q) -
      (n : ℝ) / (2 * τ) = 0 at hres
    rw [hsum] at hres
    rw [neg_div] at hres
    linarith only [hres]
  dsimp only
  intro v w
  have bb3 := akk.qeu p G (q, τ) aKg cAc v w
  change (F.connection (T - τ)).e4 q v w +
      (F.connection (T - τ)).k8 (fun y ↦ r.representative (y, τ)) q v w = _ at bb3
  rw [dMH _ (j2x r) v w] at bb3
  exact bb3
variable [T3Space M] [Qp M] [Qw M]
theorem y4x
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE)
    (heq : bjB F T p b = bFY n)
    (x : Qa ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) :
    deriv (fun s ↦ bQo G s x) τ = 0 := by
  have hconst : (fun s ↦ bQo G s x) =ᶠ[𝓝 τ]
      (fun _ ↦ (2 : ℝ) ^ n * Real.exp (-‖x‖ ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hτ, hτb⟩] with s hs
    exact congrFun (mj5 hL akk G
      hmax hT ko acn hs.1 (hs.2.trans hbmax)
      (gMB hL akk G hmax hT ko acn
        hb hbmax hs.1 hs.2.le heq)) x
  rw [hconst.deriv_eq, deriv_const]
theorem y4v
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE)
    (heq : bjB F T p b = bFY n)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) :
    let q := G.gamma (apY (F.metric T) p x) τ
    ∀ v w : TangentSpace (𝓡 n) q,
      (F.connection (T - τ)).e4 q v w +
        (F.connection (T - τ)).k8 (fun y ↦ aat F T p y τ) q v w =
          (F.metric (T - τ)).inner q v w / (2 * τ) := by
  have f0I := gMB hL akk G hmax hT ko
    acn hb hbmax hτ hτb.le heq
  have ahv := j2w hL akk G hmax hT
    ko acn hτ (hτb.trans hbmax) f0I
  have hreg : (apY (F.metric T) p x, τ) ∈
      G.toapa.ahS := by
    have hx : x ∈ (aym G τ).source := ahv.1.symm ▸ mem_univ x
    simpa only [dGi, mem_ofPred_eq] using hx
  have hpos : 0 < bQo G τ x := by
    rw [mj5 hL akk G hmax hT
      ko acn hτ (hτb.trans hbmax) f0I]
    exact j2H n x
  exact y4w ko hL akk G x hreg hpos
    (y4x hL akk G hmax hT
      ko acn hb hbmax heq x hτ hτb)
end PoincareMT.abG
end
section
open Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
open RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g}
  {V : (x : M) → Qd (𝓡 n) x}
theorem xpY
    (hV : Qu (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (a : M)
    {x : Qa ℝ (Fin n)} (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    Ql ℝ ∞ (mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm V) x := by
  have hc := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) a hx).contMDiffAt
    (extChartAt_target_mem_nhds' hx)
  have hi : (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hx
  have hG := (hV ((extChartAt (𝓡 n) a).symm x)).mpullback_vectorField_preimage
    hc hi (by simp)
  rw [Bundle.contMDiffAt_totalSpace] at hG
  apply contMDiffAt_iff_contDiffAt.mp
  simpa using hG.2
theorem pFO
    (hV : Qu (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ y v, D.connection V y v = 0)
    (a : M) {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (v : Qa ℝ (Fin n)) :
    fderiv ℝ (mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm V) x v =
      -ajp (g.c7 (extChartAt (𝓡 n) a).symm) x v
        (mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm V x) := by
  let c := extChartAt (𝓡 n) a
  let G := mpullback (𝓡 n) (𝓡 n) c.symm V
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Qq (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, U, hUo, hxU, _, hE⟩ :=
    aIZ (isOpen_extChartAt_target a) hx
      (g.c7 c.symm) (g.apf a)
      (fun y _ b d => g.symm _ _ _)
      (fun y hy b hb => by
        apply g.pos (c.symm y)
        intro hz
        apply hb
        apply (hi y hy).injective
        rw [map_zero]
        exact hz)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 c.symm := by
    filter_upwards [hUo.mem_nhds hxU] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' hx) hi
  have d7 : ∀ᶠ y in 𝓝 x, ∀ b d : Qa ℝ (Fin n),
      gE.inner y b d = g.inner (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y b)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y d) := by
    filter_upwards [heq] with y hy b d
    exact congrArg (fun B => B b d) hy
  have hG : Qq (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% G) x :=
    (hV (c.symm x)).mpullback_vectorField_preimage (hc x hx) (hi x hx) (by simp)
  have hGd : Qn ℝ G x := by
    rw [Bundle.contMDiffAt_totalSpace] at hG
    have hG' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ G x := by simpa using hG.2
    exact (contMDiffAt_iff_contDiffAt.mp hG').differentiableAt (by simp)
  have hconn := DE.bZP D (hc x hx) hinv d7
    ((hV (c.symm x)).mdifferentiableAt (by simp)) v
  rw [aum, map_zero] at hconn
  change DE.connection G x v = 0 at hconn
  rw [DE.buP hGd] at hconn
  unfold aO.aeZ at hconn
  rw [DE.bbL] at hconn
  change fderiv ℝ G x v + ajp gE.jd x v (G x) = 0 at hconn
  simp only [ajp, heq.self_of_nhds, heq.fderiv_eq] at hconn
  exact eq_neg_of_add_eq_zero_left hconn
theorem xpZ
    (a : M) {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm V x =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) ((extChartAt (𝓡 n) a).symm x)
        (V ((extChartAt (𝓡 n) a).symm x)) := by
  let c := extChartAt (𝓡 n) a
  have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hx
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 n) (c.map_target hx)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hcomp
  change (mfderiv (𝓡 n) (𝓡 n) c.symm (c (c.symm x))).comp
    (mfderiv (𝓡 n) (𝓡 n) c (c.symm x)) = ContinuousLinearMap.id ℝ _ at hcomp
  rw [c.right_inv hx] at hcomp
  apply hi.injective
  rw [mpullback, hi.self_apply_inverse]
  have h := congrArg (fun L => L (V (c.symm x))) hcomp
  change mfderiv (𝓡 n) (𝓡 n) c.symm x
    (mfderiv (𝓡 n) (𝓡 n) c (c.symm x) (V (c.symm x))) = V (c.symm x) at h
  exact h.symm
theorem xp0
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ y v, D.connection V y v = 0)
    (a : M) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (v w : EuclideanSpace ℝ (Fin n)) :
    let B := g.c7 (extChartAt (𝓡 n) a).symm
    let G := mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm V
    fderiv ℝ B x (G x) v w + B x (fderiv ℝ G x v) w + B x v (fderiv ℝ G x w) = 0 := by
  let B := g.c7 (extChartAt (𝓡 n) a).symm
  let G := mpullback (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm V
  have hBd : DifferentiableAt ℝ B x :=
    ((g.apf a).contDiffAt
      (extChartAt_target_mem_nhds' hx)).differentiableAt (by simp)
  have a8J : ∀ᶠ y in 𝓝 x, ∀ v w, B y v w = B y w v :=
    Filter.Eventually.of_forall (fun y v w => g.symm _ _ _)
  have hsymm (u v : EuclideanSpace ℝ (Fin n)) :
      ajp B x u v = ajp B x v u :=
    abq.cqW hBd a8J u v
  change fderiv ℝ B x (G x) v w + B x (fderiv ℝ G x v) w +
    B x v (fderiv ℝ G x w) = 0
  rw [pFO hV aum a hx v,
    pFO hV aum a hx w,
    abq.djO hBd
      (g.aDh a hx) a8J]
  rw [hsymm v, hsymm w]
  simp only [map_neg, neg_apply]
  ring
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure jzD : Prop where
  x84 :
    esw.{u} →
    esx →
    eOw →
    eOx.{u} →
    fM1.{u} →
    fM2.{u} 3 →
    gwV.{u} →
    fM3.{u} →
    ff2.{u} →
    dQU.{u} →
    ff3.{u} →
    btn.{u} →
    fM6.{u} →
    d7H.{u} →
      ∀ eyb : ℝ, 0 < eyb →
        ∃ K : agd,
          ∃ schedule : byd K,
            2 * schedule.setup.epsilon ≤ eyb ∧
            (∀ (delta : ℝ → ℝ),
              AntitoneOn delta (Set.Ici 0) →
              (∀ t, 0 ≤ t → 0 < delta t) →
              (∀ j t, t ∈ auk j → 0 ≤ t →
                delta t ≤ schedule.Delta j) →
              ∀ (F : kW.{u}) (T : ℝ),
                dpE schedule delta F T →
                  Nonempty (fT8 schedule F)) ∧
            (∀ {M : Type u} [Qb M] [Qp M]
              [Qw M] [Qe (Qa ℝ (Fin 3)) M]
              [Qk (𝓡 3) ∞ M] [T2Space M] [T3Space M]
              [SecondCountableTopology M] [CompactSpace M] [Nonempty M],
              (N : aPs (M := M)) →
              dnf (M := M) →
              (delta : ℝ → ℝ) →
              AntitoneOn delta (Set.Ici 0) →
              (∀ t, 0 ≤ t → 0 < delta t) →
              (∀ j t, t ∈ auk j → 0 ≤ t →
                delta t ≤ schedule.Delta j) →
              ∃ G : gEn N,
                G.flow.aj5 = K ∧
                HEq G.schedule schedule ∧
                G.cH1 = delta)
end PoincareMT
end
section
universe u
namespace PoincareMT
namespace amG
theorem lJW
    {g0 : k5} {K : agd}
    {P : aEX} {slice : Real -> l5.{u}}
    {metric : forall t, RiemannianMetric 3 (slice t).carrier} {T : Real}
    (E : amG g0 K P slice metric T)
    (tau : Real -> Real) (aC3 : forall t, t <= T -> tau t = t) :
    eTn E (E.bF9 tau aC3) := by
  refine {
    jNd := rfl
    jNe := HEq.rfl
    jNf := HEq.rfl
    jNg := rfl
    jNh := HEq.rfl
    jNi := ?_ }
  apply heq_of_eq
  rw [<- E.lJU tau aC3, Set.image_image]
  apply Set.image_congr
  intro x _
  exact E.wB1 tau aC3 x
end amG
namespace aTG
theorem lJW
    {P : aEX} {slice : Real -> l5.{u}}
    {metric : forall t, RiemannianMetric 3 (slice t).carrier} {T : Real}
    (E : aTG P slice metric T)
    (tau : Real -> Real) (aC3 : forall t, t <= T -> tau t = t) :
    gEj E (E.bF9 tau aC3) where
  gEk := rfl
  lJX := congrArg slice (aC3 E.kQ E.ag9.le)
  lJY := E.wB5 tau aC3
end aTG
namespace bPT
variable (F : kW.{u}) {a : Real} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
theorem wB7 :
    fUc (extension F ha) := by
  constructor
  · intro T hT aFd hNew hT'
    let : Nonempty (slice F a T).carrier := hNew
    change eTn (F.event T hT) (event F ha T hT')
    cases Subsingleton.elim hT' hT
    exact (F.event T hT).lJW
      (fun t => min t a) (bo2 F ha T hT)
  · intro T hT aFd hNew hT'
    let : IsEmpty (slice F a T).carrier := hNew
    change gEj
      (F.aPe T hT) (bTM F ha T hT')
    cases Subsingleton.elim hT' hT
    exact (F.aPe T hT).lJW
      (fun t => min t a) (bo2 F ha T hT)
theorem ipH
    (policy : aIo F F.vO) :
    aIo (flow F ha) (flow F ha).vO := by
  have old := (wB7 F ha).fkY (Set.Subset.refl _) policy
  change aIo (extension F ha).extended
    (extension F ha).extended.vO
  constructor
  · intro T _ hT hpost
    exact old.nonempty T (F.aiI hT) hT
  · intro T _ hT hempty
    exact old.vanishing T (F.aiI hT) hT
end bPT
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier] (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] [Nonempty ((flow F ha).slice T).carrier]
noncomputable def wB6 (i : Fin (F.event T hT).w6)
    (N : bPS F T hT i) :
    bPS (flow F ha) T hT i := by
  let E := F.event T hT
  let d := (extension F ha).c2r N.cylinder
  refine ⟨d, ?_, ?_⟩
  · intro s hs ht x hx
    change T + s / (E.vP i).b9.scale⁻¹ ^ 2 ∈ Ico E.kQ T at ht
    change identify F ha (T + s / (E.vP i).b9.scale⁻¹ ^ 2)
      (N.cylinder.afN ⟨s, hs, rfl⟩)
      (N.cylinder.forward s hs x) =
      (E.bF9 (fun t => min t a) (bo2 F ha T hT)).abr
        ⟨T + s / (E.vP i).b9.scale⁻¹ ^ 2, ht⟩ ((E.bF9 (fun t => min t a)
          (bo2 F ha T hT)).aaA.inverse x)
    rw [N.gEc s hs ht x hx,
      fUb F ha _ _ (ht.2.le.trans (F.eTm ha hT)),
      E.wB2]
    exact (E.fUa (fun t => min t a)
      (bo2 F ha T hT) ⟨_, ht⟩ (E.aaA.inverse x)).symm
  · apply aiP.congr (B' := fun s => if s = 0 then
        fun z v w => (E.vP i).b9.scale⁻¹ ^ 2 *
          oP E.ani (E.vP i).b9.cO z v w
        else azP N.cylinder (E.vP i).b9.cO s)
      ?_ N.comparison
    intro s hs z hz v w
    by_cases hs0 : s = 0
    · simp only [hs0]
      rfl
    · have hs' : s ∈ Ioo (-1 : ℝ) 0 := ⟨hs.1, lt_of_le_of_ne hs.2 hs0⟩
      have hz' : z.2 ∈ Ioo (-(E.vP i).b9.epsilon⁻¹)
          (E.vP i).b9.epsilon⁻¹ := by
        simpa only [E.bTL] using hz
      have jU : (E.vP i).b9.cO z ∈ (E.vP i).b9.carrier := by
        have h := (E.vP i).b9.cO_eq (z.1, ⟨z.2, hz'⟩)
        exact h ▸ ((E.vP i).b9.coordinate (z.1, ⟨z.2, hz'⟩)).property
      simp only [if_neg hs0, azP, dif_pos hs']
      exact (extension F ha).eaX N.cylinder
        (E.vP i).b9.rO s hs' _ jU _ _
end PoincareMT.bPT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
universe u
namespace PoincareMT.auj
variable (S : afB.{u})
  (N : aKm S) (C : a0R S N)
theorem pnj (n : ℕ) (F : kW.{u})
    (O : adG F) (delta : ℝ → ℝ)
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (schedule S N C).r j ∧
      F.parameters.kappa t = (schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (schedule S N C).Delta j)
    (old : apF (aFf S N C n) F O)
    (aLl : ai7 F)
    (a6U : aIo F (abg O))
    (hstart : wO (aFf S N C n).i ≤ O.H)
    (j6 : O.H ≤ wO ((aFf S N C n).i + 1)) :
    dcK (aFf S N C n) F O
      (cnb S N C n) (canonical S N C n) ∧
    cBJ F (abg O)
      (cnb S N C n).bv7 := by
  obtain ⟨hr, hk, hh, hd⟩ := wDR S N C n F delta hdelta bk3 j8
  by_cases hstrict : wO (aFf S N C n).i < O.H
  · have hnext : bMw (aFf S N C n) O := ⟨hstrict, j6⟩
    have cBM {t : ℝ}
        (ht : t ∈ abg O ∩ Ici (wO (aFf S N C n).i)) :
        t ∈ bJm (aFf S N C n).i := ⟨ht.2, ht.1.2.trans_le j6⟩
    have adq {t : ℝ} (ht : t ∈ bJm (aFf S N C n).i) :
        t ∈ aOG (aFf S N C n) :=
      ⟨(fk0.monotone (Nat.sub_le _ 1)).trans ht.1, ht.2⟩
    have scales : aJk (aFf S N C n) F O
        (canonical S N C n).nO (canonical S N C n).bo1 := {
      r_eq := fun t ht => hr t (cBM ht)
      bcC := fun t ht => hd t (adq (cBM ht))
      h_eq := fun t ht => hh t (cBM ht) }
    have overlap : ∀ t ∈ abg O ∩
        Ico (wO ((aFf S N C n).i - 1)) O.H,
        F.parameters.delta t ≤ (canonical S N C n).bo1 :=
      fun t ht => hd t ⟨ht.2.1, ht.1.2.trans_le j6⟩
    obtain ⟨ae8, aUG⟩ := (canonical S N C n).ipX
      F O hnext old old.admissible aLl a6U scales overlap
    exact ⟨⟨ae8, old.wDS hnext aUG hk,
      hr, hk, hh, hd⟩, aUG⟩
  · have fq : O.H = wO (aFf S N C n).i :=
      le_antisymm (le_of_not_gt hstrict) hstart
    exact ⟨⟨old.wCl fq.le (canonical S N C n),
      old.wCn fq.le, hr, hk, hh, hd⟩,
      old.wCm fq.le (cnb S N C n)⟩
end PoincareMT.auj
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local macro "RepairedBoundedDistanceTheory" ".{" u:level "}" : term =>
  `(PoincareMT.esw.{$u})
set_option autoImplicit false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M45
theorem yrq
    (A : aKf.{u})
    (h27 : c1V.{u})
    (h28 : RepairedBoundedDistanceTheory.{u})
    (h31 : eVw.{u})
    (h32 : fnM.{u})
    (maJ : ∃ aLZ : ℝ, 0 < aLZ ∧ fW9.{u} aLZ)
    (gluing : p09.{u})
    (cB0 : maH.{u})
    (maK : maI.{u})
    (models : iz2.{u})
    (maL : maq)
    {g₀ : k5} (P : bTO.{u} g₀)
    (U : cuK g₀ P.agW)
    {prescribed : ℝ} (iBE : 0 < prescribed) :
    ∃ (setup : a76 P.dTO.constants) (kappa Delta : ℝ),
      ∃ gtU : setup.n5 = g₀,
        HEq setup.anT P.agW.flow ∧
        Nonempty (l6G P.dTO.constants setup kappa Delta
          g₀ P gtU rfl) ∧ 2 * setup.epsilon ≤ prescribed := by
  classical
  obtain ⟨aLZ, h₁, yrr⟩ := maJ
  obtain ⟨byB, ewf, aaS⟩ := yrn h27
  obtain ⟨bwf, h₁₀, yrs, hbounded, hdense⟩ := yrk h28
  obtain ⟨common, agh, yrt, yru, abE, igh⟩ :=
    yrv h31 h32 A
  let K := P.dTO.constants
  let D := P.agW.bf0.bDf
  let V := P.agW.bf0.gEf
  have hD : 0 < D := P.agW.bf0.cJv
  have hV : 0 < V := P.agW.bf0.jM7
  have aao : 0 < (Real.sqrt D * (g₀.s9.radius + 5))⁻¹ := by
    apply inv_pos.mpr
    exact mul_pos (Real.sqrt_pos.mpr hD) (by linarith [g₀.s9.radius_pos])
  obtain ⟨epsilon, hepsilon, kF, hsource, jMZ, yrw,
    yrx, yry, yrz, _⟩ :=
    yrA aLZ byB bwf common K.a2X
      (Real.sqrt D * (g₀.s9.radius + 5))⁻¹ prescribed
      h₁ ewf h₁₀ agh K.eb4 aao iBE
  have cn2 : epsilon ≤ 1 / 200 := jMZ.trans (min_le_left _ _)
  obtain ⟨beta, aam, p1a, yrB⟩ := gluing epsilon hepsilon cn2
  obtain ⟨kN, yrC, yrD⟩ := yrE hepsilon cn2 aam p1a
  obtain ⟨dU1, p1c, ae8, cZ0⟩ := aaS epsilon hepsilon yrz
  obtain ⟨ddy, yrF, afnc, afnd, aPF⟩ :=
    ypR U (beta * epsilon / 3) K.C₀ kN yrD
  let C := max dU1 (ddy + 1)
  have hC : 0 < C := p1c.trans_le (le_max_left _ _)
  have fUY : ddy + 1 ≤ C := le_max_right _ _
  have maM : epsilon ≤ common := by linarith
  have p1d (a : ℝ) (ha : 0 < a) :
      Nonempty (c2Z.{u} epsilon C a) :=
    igh epsilon C a hepsilon maM hC ha
  obtain ⟨H⟩ := p1d 1 (by norm_num)
  have ju : 0 < K.R₀ ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos K.fWB _
  let selector := H.jY1 K.a2X (K.R₀ ^ (-1 / 2 : ℝ)) K.eb4 ju
  let setup : a76 K :=
    { n5 := g₀
      anT := P.agW.flow
      poF := U.aNY
      epsilon := epsilon
      C := C
      epsilon_pos := hepsilon
      aiJ := kF
      a3g := jMZ
      C_pos := hC
      eca := by linarith
      x9n := by linarith
      selector := selector.topOS
      pUO := fun rho delta _ _ =>
        H.p1e K.a2X _ K.eb4 ju rho delta }
  obtain ⟨kappa, p1f, an1⟩ := cB0 epsilon hepsilon cn2
  let Delta := min (beta * epsilon / 3) (min K.a2X (min V⁻¹ D⁻¹))
  have aiz : l6G K setup kappa Delta g₀ P rfl rfl :=
    { aLZ := aLZ
      byB := byB
      bwf := bwf
      x9q := h₁
      lWt := yrr
      x9r := ewf
      x9s := h₁₀
      fXa := yrs
      fmR := yrw
      x9t := hbounded
      pEh := hdense
      cKf := A
      dVe := common
      x9u := agh
      l6H := yrt
      x9v := yru
      jXc := yrx
      pUP := abE
      fXb := hsource
      beta := beta
      beta_pos := aam
      c2q := p1a
      gluing := yrB
      dU1 := dU1
      ddy := ddy
      x9w := p1c
      x9x := yrF
      ivI := rfl
      cnL := models
      pOE := ae8
      x9y := cZ0
      jTy := aPF
      lXf := fun _ _ N => maL yrC N
      lJJ := p1f
      x9z := an1
      gEy := maK epsilon kappa hepsilon cn2 p1f an1
      eTj := K.a2X
      ipF := K.eb4
      jXd := le_rfl
      pmR_eq := rfl
      awW := 1
      bGd := by norm_num
      pUR := p1d
      fZA := selector
      jXe := rfl
      iz4 :=
        H.p1g K.a2X _ K.eb4 ju _ _ }
  exact ⟨setup, kappa, Delta, rfl, HEq.rfl, ⟨aiz⟩, yry⟩
theorem yoM
    (A : aKf.{u})
    (h27 : c1V.{u})
    (h28 : RepairedBoundedDistanceTheory.{u})
    (h31 : eVw.{u})
    (h32 : fnM.{u})
    (maJ : ∃ aLZ : ℝ, 0 < aLZ ∧ fW9.{u} aLZ)
    (gluing : p09.{u})
    (cB0 : maH.{u})
    (maK : maI.{u})
    (models : iz2.{u})
    (maL : maq) : fM3.{u} := by
  refine ⟨?_⟩
  intro h34 h35 h36 h44 prescribed iBE
  obtain ⟨g₀⟩ := h34.aPW
  obtain ⟨P⟩ := h44.daK h34 h35 h36 g₀
  obtain ⟨U⟩ := P.eba
  obtain ⟨setup, kappa, Delta, gtU, yrG, ⟨aiz⟩, hbound⟩ :=
    yrq A h27 h28 h31 h32 maJ gluing cB0
      maK models maL P U iBE
  refine ⟨{
    constants := P.dTO.constants
    setup := setup
    dcI := kappa
    bd7 := Delta
    n5 := g₀
    brb := gtU
    apM := P
    gH8 := rfl
    b6Y := yrG
    aiz := aiz }, hbound⟩
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.adY
theorem fUF
    {X : Type u} {Y : Type v} [Qb X] [Qb Y]
    [Qe cZ X] [Qe cZ Y]
    {f : X → Y} {k : Y → X} {x : X}
    (hf : Qy (𝓡 3) (𝓡 3) f x)
    (hk : Qy (𝓡 3) (𝓡 3) k (f x))
    (hinv : k ∘ f =ᶠ[nhds x] id) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x) := by
  have hcomp := hinv.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hk hf, mfderiv_id] at hcomp
  apply Function.LeftInverse.injective (g := mfderiv (𝓡 3) (𝓡 3) k (f x))
  intro v
  exact congrArg (fun L => L v) hcomp
theorem xhB (g₀ : k5) (L : ℝ)
    [Nonempty (azR.{u} g₀ L)] (y : azR.{u} g₀ L) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (asw g₀ L) y) := by
  have hy : asw g₀ L y ∈ Metric.ball 0 (auy g₀ L) :=
    y.down.property
  have hj := (cbZ g₀ L y).mdifferentiableAt (by simp)
  have hc := ((dEP g₀ L _ hy).contMDiffAt
    (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have hinj := fUF hj hc
    (Filter.Eventually.of_forall (gGP g₀ L))
  let D : cZ →L[ℝ] cZ :=
    mfderiv (𝓡 3) (𝓡 3) (asw g₀ L) y
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) rfl).mp hinj⟩
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem fWL (g₀ : k5) (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (hs : (N.dD x).2 < aoH g₀) :
    Qq (𝓡 3) (𝓡 3) ∞ (aC9 g₀ N) x := by
  have hball := jSn g₀ N hx
  have lC := (dEP g₀ _ _ hball).contMDiffAt
    (Metric.isOpen_ball.mem_nhds hball)
  have aKo := (fWK g₀ _ _ hs).contMDiffAt
    ((isOpen_lt continuous_snd continuous_const).mem_nhds hs)
  exact lC.comp x (aKo.comp x (dEf N hx))
theorem dUw (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : asw g₀ (apN g₀ N.epsilon) y ≠ 0) :
    Qq (𝓡 3) (𝓡 3) ∞ (aHX g₀ N) y := by
  have hy' : asw g₀ (apN g₀ N.epsilon) y ∈
      ({0}ᶜ : Set cZ) := by simpa using hy
  have hQ := ((gGV g₀ _ hy').contMDiffAt
    (isOpen_compl_singleton.mem_nhds hy')).comp y
      (cbZ g₀ _ y)
  exact (cSZ N
    (iuG g₀ N j8 y)).comp y
      (hQ.fst.prodMk (contMDiffAt_const.sub hQ.snd))
theorem lUh (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : asw g₀ (apN g₀ N.epsilon) y ≠ 0) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y) := by
  have hR : 0 < acJ g₀
      ‖asw g₀ (apN g₀ N.epsilon) y‖ :=
    eTG g₀ (norm_pos_iff.mpr hy)
  have hs : (N.dD (aHX g₀ N y)).2 < aoH g₀ := by
    rw [gGU g₀ N j8]
    linarith
  have hF := (dUw g₀ N j8 hy).mdifferentiableAt (by simp)
  have hC := (fWL g₀ N
    (dUv g₀ N j8 y) hs).mdifferentiableAt (by simp)
  have hinj := fUF hF hC
    (Filter.Eventually.of_forall (fmB g₀ N j8))
  let D : cZ →L[ℝ] cZ :=
    mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N) y
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) rfl).mp hinj⟩
end PoincareMT.adY
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem iuu (x v : E₃) :
    mvfderiv (𝓡 3) ahr x v = ahr v := by
  simp +instances only [mvfderiv, mfderiv_eq_fderiv, ahr.fderiv,
    NormedSpace.fromTangentSpace]
  rfl
theorem pBy
    (g : RiemannianMetric 3 E₃) (D : aO g) {rho : ℝ}
    (jD : 0 ≤ rho) (cQ : rho ≤ 1 / 2)
    (hA : ‖g.jd 0 - asv 0‖ ≤ rho) :
    |g.inner 0 (D.gradient ahr 0) (D.gradient ahr 0) - 1| ≤
      2 * rho := by
  apply (xfg (g.jd 0) jD cQ hA
    (D.gradient ahr 0) ?_).2
  intro v
  exact (D.aha ahr 0 v).trans (iuu 0 v)
theorem lTQ
    (g : RiemannianMetric 3 E₃) (D : aO g) {rho tau : ℝ}
    (jD : 0 ≤ rho) (cQ : rho ≤ 1 / 2) (kB : 0 ≤ tau)
    (hA : ‖g.jd 0 - asv 0‖ ≤ rho)
    (hT : ∀ a : Fin 4 → Fin 3,
      |D.jW 0 (EuclideanSpace.basisFun (Fin 3) ℝ (a 0))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 1))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 2))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 3)) -
        dUu (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j))| ≤ tau)
    (v w : E₃) (hvw : aO.afl g 0 v w) :
    -324 * tau ≤ D.oH 0 v w ∧
      |D.oH 0 v w -
        (1 - ahr v ^ 2 - ahr w ^ 2) / 2| ≤
          324 * tau + 12 * rho := by
  obtain ⟨T, hreal⟩ := D.bRY 0
  have hcomp (a : Fin 4 → Fin 3) :
      |(T - dUu)
        (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j))| ≤ tau := by
    rw [sub_apply, ← hreal]
    exact hT a
  have h := xfh (g.jd 0) T
    jD cQ kB hA hcomp v w hvw.1 hvw.2.1 hvw.2.2
  rw [← hreal] at h
  have hsec : D.oH 0 v w = D.jW 0 v w v w := by
    simp [aO.oH, hvw.1, hvw.2.1, hvw.2.2]
  change -324 * tau ≤ D.jW 0 v w v w ∧
    |D.jW 0 v w v w -
      (1 - ahr v ^ 2 - ahr w ^ 2) / 2| ≤
        324 * tau + 12 * rho at h
  rwa [hsec]
theorem xfi
    (g : RiemannianMetric 3 E₃) (D : aO g) {rho tau : ℝ}
    (jD : 0 ≤ rho) (cQ : rho ≤ 1 / 2) (kB : 0 ≤ tau)
    (hA : ‖g.jd 0 - asv 0‖ ≤ rho)
    (hT : ∀ a : Fin 4 → Fin 3,
      |D.jW 0 (EuclideanSpace.basisFun (Fin 3) ℝ (a 0))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 1))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 2))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a 3)) -
        dUu (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j))| ≤ tau) :
    |D.aF 0 - 1| ≤ 1944 * tau + 76 * rho := by
  classical
  let U := D.gradient ahr 0
  let G := g.inner 0 U U
  have hG : |G - 1| ≤ 2 * rho := pBy g D jD cQ hA
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : E₃ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qd (𝓡 3) (0 : E₃)) = 3 := by
    change Module.finrank ℝ E₃ = 3
    simp
  let b := (g.orthonormalBasis 0).reindex (finCongr hdim)
  have oR : (∑ i : Fin 3, ahr (b i) ^ 2) = G := by
    have ays (i : Fin 3) : ahr (b i) = g.inner 0 U (b i) := by
      rw [← iuu 0 (b i)]
      exact (D.aha ahr 0 (b i)).symm
    simp_rw [ays]
    exact (b.sum_sq_inner_left U).trans (real_inner_self_eq_norm_sq U).symm
  have hp (i j : Fin 3) (hij : i ≠ j) :
      |D.oH 0 (b i) (b j) -
        (1 - ahr (b i) ^ 2 - ahr (b j) ^ 2) / 2| ≤
          324 * tau + 12 * rho :=
    (lTQ g D jD cQ kB hA hT (b i) (b j)
      ⟨b.inner_eq_one i, b.inner_eq_one j, b.inner_eq_zero hij⟩).2
  have htrace : |D.aF 0 - (3 - 2 * G)| ≤ 6 * (324 * tau + 12 * rho) := by
    obtain ⟨xfj, xfk⟩ := abs_le.mp (hp 0 1 (by decide))
    obtain ⟨xfl, xfm⟩ := abs_le.mp (hp 0 2 (by decide))
    obtain ⟨xfn, xfo⟩ := abs_le.mp (hp 1 0 (by decide))
    obtain ⟨xfp, xfq⟩ := abs_le.mp (hp 1 2 (by decide))
    obtain ⟨xfr, xfs⟩ := abs_le.mp (hp 2 0 (by decide))
    obtain ⟨xft, xfu⟩ := abs_le.mp (hp 2 1 (by decide))
    rw [lTR D 0 b]
    simp only [Fin.sum_univ_three, lTS] at oR ⊢
    apply abs_le.mpr
    constructor <;> linarith only [xfj, xfk, xfl, xfm, xfn, xfo,
      xfp, xfq, xfr, xfs, xft, xfu, oR]
  have oq : |3 - 2 * G - 1| ≤ 4 * rho := by
    obtain ⟨hL, hU⟩ := abs_le.mp hG
    apply abs_le.mpr
    constructor <;> linarith only [hL, hU]
  calc
    _ ≤ |D.aF 0 - (3 - 2 * G)| + |3 - 2 * G - 1| := abs_sub_le _ _ _
    _ ≤ 6 * (324 * tau + 12 * rho) + 4 * rho := add_le_add htrace oq
    _ = _ := by ring
theorem xfv
    (g : RiemannianMetric 3 E₃) (D : aO g) {rho sigma : ℝ}
    (cQ : rho ≤ 1 / 2)
    (hA : ‖g.jd 0 - asv 0‖ ≤ rho)
    (fO : ‖fderiv ℝ g.jd 0‖ ≤ sigma) (v w : E₃) :
    |D.k8 ahr 0 v w| ≤
      6 * sigma * g.cV 0 v * g.cV 0 w := by
  have hd : ‖fderiv ℝ ahr 0‖ ≤ 1 := by
    rw [ahr.fderiv]
    exact xfw
  have hdd : ‖fderiv ℝ (fderiv ℝ ahr) 0‖ ≤ 0 := by
    have hconst : fderiv ℝ ahr = fun _ => ahr :=
      funext fun _ => ahr.fderiv
    rw [hconst, fderiv_const_apply, norm_zero]
  have h := D.nSx
    ahr.contDiff.contDiffAt (by norm_num : (0 : ℝ) < 1 / 2)
    (pBz (g.jd 0) cQ hA)
    hd hdd fO v w
  convert h using 1
  ring
end PoincareMT.adY
end
section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators Matrix.Norms.Elementwise
namespace PoincareMT.aEd
open anS
variable {n : ℕ}
private theorem pRz :
    Qg ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) := by
  have h : Qg ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ =>
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, A (σ i) i) := by fun_prop
  convert h using 1
  funext A
  exact Matrix.det_apply' A
private theorem xZx :
    Qg ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ => A.adjugate) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  have hrow : Qg ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ =>
      A.updateRow j (Pi.single i 1)) := by
    apply contDiff_pi.2
    intro r
    apply contDiff_pi.2
    intro c
    by_cases hr : r = j
    · subst r
      simp [Matrix.updateRow_apply]
      fun_prop
    · simp [Matrix.updateRow_apply, hr]
      fun_prop
  convert (pRz (n := n)).comp hrow using 1
  funext A
  simp only [Function.comp_apply, Matrix.adjugate_apply]
theorem xZy (G : Matrix (Fin n) (Fin n) ℝ)
    (hdet : G.det ≠ 0) :
    Ql ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) G := by
  have hs : Ql ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ =>
      A.det⁻¹ • A.adjugate) G := ((pRz (n := n)).contDiffAt.inv hdet).smul
    (xZx (n := n)).contDiffAt
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Pi.smul_apply, Pi.inv_apply] using hs
def fY9 (p : aSg (n := n)) : ℝ :=
  ∑ i, ∑ j, p.1⁻¹ i j * doZ (bXq p) i j
theorem xZz (p : aSg (n := n))
    (hdet : p.1.det ≠ 0) : Ql ℝ ∞ fY9 p := by
  have hinv : Ql ℝ ∞ (fun q : aSg (n := n) => q.1⁻¹) p :=
    (xZy p.1 hdet).comp p contDiffAt_fst
  have iy6 (k l : Fin n) : Ql ℝ ∞
      (fun q : aSg (n := n) => q.1⁻¹ k l) p :=
    (contDiffAt_apply ℝ _ l _).comp p
      ((contDiffAt_apply ℝ _ k _).comp p hinv)
  have fO (a i j : Fin n) : Ql ℝ ∞
      (fun q : aSg (n := n) => q.2.1 a i j) p := by fun_prop
  have kJ (a b i j : Fin n) : Ql ℝ ∞
      (fun q : aSg (n := n) => q.2.2 a b i j) p := by fun_prop
  have bTP (k i j : Fin n) : Ql ℝ ∞
      (fun q : aSg (n := n) => bI8 (bXq q) k i j) p := by
    unfold bI8 bXq
    exact contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
      (iy6 k l).mul (((fO i l j).add (fO j l i)).sub (fO l i j)))
  have jJt (a k l : Fin n) : Ql ℝ ∞
      (fun q : aSg (n := n) => doY (bXq q) a k l) p := by
    unfold doY bXq
    exact (ContDiffAt.sum fun u _ => ContDiffAt.sum fun v _ =>
      ((iy6 k u).mul (fO a u v)).mul (iy6 v l)).neg
  have pRA (a k i j : Fin n) : Ql ℝ ∞
      (fun q : aSg (n := n) =>
        cBl (bXq q) a k i j) p := by
    unfold cBl bXq
    exact contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
      ((jJt a k l).mul (((fO i l j).add (fO j l i)).sub
        (fO l i j))).add ((iy6 k l).mul
          (((kJ a i l j).add (kJ a j l i)).sub (kJ a l i j))))
  have aIE (i j k l : Fin n) : Ql ℝ ∞
      (fun q : aSg (n := n) => euS (bXq q) i j k l) p := by
    unfold euS
    exact ((pRA i l j k).sub (pRA j l i k)).add
      (ContDiffAt.sum fun m _ => ((bTP m j k).mul (bTP l i m)).sub
        ((bTP m i k).mul (bTP l j m)))
  unfold fY9 doZ
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (iy6 i j).mul (ContDiffAt.sum fun k _ => aIE k i j k)
def dFx (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) : aSg (n := n) :=
  let q := pRB b (fun y i j => g.inner y (b i) (b j)) x
  (q.value, q.first, q.second)
theorem xZA (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) : (dFx g b x).1.PosDef := by
  exact euQ g (fun a _ => b a) x b (fun _ => rfl)
private theorem cSF
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n))
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n))) :
    D.aF x = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
        D.e4 x (b i) (b j) := by
  let : Bundle.RiemannianBundle
      (Qd (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B := ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have h := cew (E := Qd (𝓡 n) x)
    B b (g.orthonormalBasis x)
  change (∑ i, B (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
    ∑ i, ∑ j, (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * B (b i) (b j) at h
  simpa only [B, LinearMap.sum_apply, aO.bEt,
    aO.e4, aO.aF] using h
theorem xZB
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (b : Module.Basis (Fin n) ℝ (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) :
    D.aF x = fY9 (dFx g b x) := by
  let F : Fin n → (y : Qa ℝ (Fin n)) → Qd (𝓡 n) y :=
    fun a _ => b a
  have hF (a : Fin n) : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (F a)) Set.univ := by
    apply ContMDiff.contMDiffOn
    intro y
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using
      (contMDiffAt_const       (I := 𝓡 n) (I' := 𝓡 n) (c := b a) (x := y))⟩
  have a3X (y : Qa ℝ (Fin n)) (_ : y ∈ Set.univ) (a c : Fin n) :
      VectorField.mlieBracket (𝓡 n) (fun _ => b a) (fun _ => b c) y = 0 := by
    simp only [VectorField.mlieBracket, VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin, fderivWithin_univ, fderiv_const_apply]
    simp +instances
  have asQ (i j : Fin n) := o7K D isOpen_univ
    (fun a _ => b a) hF (fun _ _ => b) (fun _ _ _ => rfl) a3X
    (Set.mem_univ x) i j
  have bB3 : aq6 g (fun a _ => b a) x =
      bXq (dFx g b x) := by
    unfold aq6 bXq dFx pRB
    simp only [mvfderiv, mfderiv_eq_fderiv]
    rfl
  rw [cSF D x b]
  unfold fY9
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [asQ i j, bB3]
  rfl
end PoincareMT.aEd
end
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 3 cZ}
theorem wVV (e : ahQ g) (t : ℝ)
    (D : aO (cJF e t)) (q : aZ)
    {x : E3} (hx : 2 < x 2) (u v : E3) :
    D.e4 (bJu e q x)
      (mfderiv (𝓡 3) (𝓡 3) (bJu e q) x u)
      (mfderiv (𝓡 3) (𝓡 3) (bJu e q) x v) =
        cno x * (u 0 * v 0 + u 1 * v 1) := by
  have hb : 0 < 2 * (1 - bTV t) := by
    linarith [lO8 t]
  let G := dEl (2 * (1 - bTV t)) hb
  let DG := G.a6k
  have hU : IsOpen {y : E3 | 2 < y 2} :=
    isOpen_lt continuous_const (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).continuous
  have hf : Qj (𝓡 3) (𝓡 3) ∞ (bJu e q) {y : E3 | 2 < y 2} := by
    intro y hy
    change 2 < y 2 at hy
    exact (lO6 e q (by linarith)).contMDiffWithinAt
  have hm : ∀ y ∈ {y : E3 | 2 < y 2}, ∀ u v : Qd (𝓡 3) y,
      G.inner y u v = (cJF e t).inner (bJu e q y)
        (mfderiv (𝓡 3) (𝓡 3) (bJu e q) y u)
        (mfderiv (𝓡 3) (𝓡 3) (bJu e q) y v) := by
    intro y hy u v
    exact (jP3 e q t hy u v).symm
  exact (DG.bgB D hU hf hm hx u v).symm.trans
    (prM hb DG x u v)
theorem wVW (e : ahQ g) (t : ℝ)
    (D : aO (cJF e t)) (q : aZ)
    {x : E3} (hx : 2 < x 2) (u v : E3) :
    D.e4 (bJu e q x) u v =
      (g.inner (bJu e q x) u v -
        fderiv ℝ (ax0 e) (bJu e q x) u *
          fderiv ℝ (ax0 e) (bJu e q x) v) / 2 := by
  have hb : 0 < 2 * (1 - bTV t) := by
    linarith [lO8 t]
  let G := dEl (2 * (1 - bTV t)) hb
  have hbij := G.aXJ (cJF e t) x
    (fun a b => jP3 e q t hx a b)
  obtain ⟨a, rfl⟩ := hbij.2 u
  obtain ⟨b, rfl⟩ := hbij.2 v
  rw [wVV e t D q hx,
    pvm e q hx, pvm e q hx]
  have hm := jP3 e q 0 hx a b
  rw [pu7, show bTV 0 = 0 by
    simp [bTV], ewc] at hm
  rw [hm]
  ring
theorem wVP (e : ahQ g) (t : ℝ)
    (D : aO (cJF e t))
    {z : amy} (hz : 2 < z.2) (u v : E3) :
    D.e4 (e.coordinate z) u v =
      (g.inner (e.coordinate z) u v - fderiv ℝ (ax0 e) (e.coordinate z) u *
        fderiv ℝ (ax0 e) (e.coordinate z) v) / 2 := by
  let c := chartAt E2 z.1
  let y : E3 := WithLp.toLp 2 ![(c z.1) 0, (c z.1) 1, z.2]
  have hh : bwb y = c z.1 := by
    ext i
    fin_cases i <;> simp [gFx, y]
  have hy : b6N z.1 y = z := by
    apply Prod.ext
    · change c.symm (bwb y) = z.1
      rw [hh]
      exact c.left_inv (mem_chart_source E2 z.1)
    · rfl
  have hx : bJu e z.1 y = e.coordinate z := congrArg e.coordinate hy
  have h := wVW e t D z.1
    (show 2 < y 2 from hz) u v
  exact (congrArg (fun p : E3 => D.e4 p u v =
    (g.inner p u v - fderiv ℝ (ax0 e) p u *
      fderiv ℝ (ax0 e) p v) / 2) hx).mp h
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wT0 (D : aO g)
    (f : M → ℝ) (x : M) {C : ℝ}
    (hbound : ∀ u v : Qd (𝓡 n) x,
      |D.k8 f x u v| ≤ C * g.cV x u * g.cV x v) :
    |D.laplacian f x| ≤ (n : ℝ) * C := by
  have hnorm (i : Fin (Module.finrank ℝ (Qd (𝓡 n) x))) :
      g.cV x (g.orthonormalBasis x i) = 1 := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Real.sqrt (inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = 1
    rw [real_inner_self_eq_norm_sq, (g.orthonormalBasis x).norm_eq_one]
    norm_num
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hbound (g.orthonormalBasis x i) (g.orthonormalBasis x i))
  simp only [hnorm, mul_one] at hsum
  have h := (Finset.abs_sum_le_sum_abs _ _).trans hsum
  simpa [laplacian, TangentSpace] using h
theorem wT1 (D : aO g)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qj (𝓡 n) (𝓡 n) ∞ e U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U)
    {f : M → ℝ} (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e x)) (c : ℝ)
    {a B1 B2 G : ℝ} (ha : 0 < a)
    (hell : ∀ v, a * ‖v‖ ^ 2 ≤ g.c7 e x v v)
    (fO : ‖fderiv ℝ (fun y => f (e y) - c) x‖ ≤ B1)
    (kJ : ‖fderiv ℝ (fderiv ℝ (fun y => f (e y) - c)) x‖ ≤ B2)
    (d7 : ‖fderiv ℝ (g.c7 e) x‖ ≤ G) :
    |D.laplacian f (e x)| ≤ (n : ℝ) * ((B2 + B1 * ((3 / (2 * a)) * G)) / a) := by
  have hcoeff : Qc ℝ ∞ (g.c7 e) U := fun y hy =>
    (g.aii (he.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  obtain ⟨h, Dh, V, hV, hxV, hVU, heq⟩ := RiemannianMetric.aIZ
    hU hx (g.c7 e) hcoeff
    (fun _ _ _ _ => g.symm _ _ _) (fun y hy v hv => by
      have hne : mfderiv (𝓡 n) (𝓡 n) e y v ≠ 0 := by
        intro hz
        apply hv
        apply (hinv y hy).injective
        rw [map_zero]
        convert! hz using 1
      exact g.pos (e y) (mfderiv (𝓡 n) (𝓡 n) e y v) hne)
  have acP : h.jd =ᶠ[𝓝 x] g.c7 e := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq y hy
  apply D.wT0
  apply Dh.nSz D c
    (he.contMDiffAt (hU.mem_nhds hx))
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact hinv y hy
  · filter_upwards [acP] with y hy
    exact fun v w => congrArg (fun B => B v w) hy
  · exact hf
  · exact ha
  · intro v
    exact (hell v).trans_eq (congrArg (fun B => B v v) (acP.eq_of_nhds)).symm
  · exact fO
  · exact kJ
  · rw [acP.fderiv_eq]
    exact d7
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [T3Space M] [Qp M] [Qw M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
set_option backward.isDefEq.respectTransparency false in
noncomputable def jO6
    (p : (aza R).point) (scale : ℝ) (jg : 0 < scale)
    (K : Set ℝ) (U : Set ((aza R).slice p.1).carrier)
    (hK : ∀ s ∈ K, p.1 + s / scale ∈ I.domain) :
    abI (aza R)
      ((aza R).slice p.1) p.1 scale K U := by
  let t0 : I.domain := ⟨p.1, bPX R p⟩
  let aSF := R.product.ag2 t0
  let phi (s : ℝ) (hs : s ∈ K) := R.product.ag2 ⟨p.1 + s / scale, hK s hs⟩
  refine {
    iO := jg
    forward := fun s hs => phi s hs ∘ aSF.symm
    inverse := fun s hs => aSF ∘ (phi s hs).symm
    aa6 := fun s hs => ((phi s hs).contMDiff.comp aSF.symm.contMDiff).contMDiffOn
    yF := fun s hs => (aSF.contMDiff.comp (phi s hs).symm.contMDiff).contMDiffOn
    tA := ?_
    z7 := ?_
    embedding := ?_
    aAZ := ?_
  }
  · intro s hs x _
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
  · intro s hs x _
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
  · let := eTR R.product
    let clock := (Homeomorph.mulRight₀ scale (ne_of_gt jg)).symm.trans
      (Homeomorph.addLeft p.1)
    have hc : Topology.IsEmbedding (fun s : K => p.1 + s.val / scale) := by
      simpa only [clock, Homeomorph.trans_apply, Homeomorph.mulRight₀_symm_apply,
        Homeomorph.coe_addLeft, Function.comp_def, div_eq_mul_inv] using
        clock.isEmbedding.comp (Topology.IsEmbedding.subtypeVal (p := (· ∈ K)))
    let f : K → I.domain := fun s => ⟨p.1 + s.val / scale, hK s.val s.property⟩
    have hf : Topology.IsEmbedding f := hc.codRestrict I.domain (fun s => hK s.val s.property)
    have hx : Topology.IsEmbedding (fun x : U => aSF.symm x.val) :=
      aSF.symm.toHomeomorph.isEmbedding.comp .subtypeVal
    have he := (flE R.product).symm.isEmbedding.comp (hf.prodMap hx)
    have hmap : (fun z : K × U =>
        (⟨p.1 + z.1.val / scale, phi z.1.val z.1.property (aSF.symm z.2.val)⟩ :
          (aza R).point)) =
        (flE R.product).symm ∘
          Prod.map f (fun x : U => aSF.symm x.val) := by
      funext z
      apply (iq8 R.product).injective
      exact R.product.b1d _ _
    change Topology.IsEmbedding (fun z : K × U =>
      (⟨p.1 + z.1.val / scale, phi z.1.val z.1.property (aSF.symm z.2.val)⟩ :
        (aza R).point))
    rw [hmap]
    exact he
  · intro s hs x _
    refine ⟨⟨()⟩, aSF.symm x, 1, zero_lt_one, ?_⟩
    intro s' hs' _
    exact ⟨hK s' hs', rfl⟩
theorem lM2
    (p : (aza R).point) (scale : ℝ) (jg : 0 < scale)
    (K : Set ℝ) (U : Set ((aza R).slice p.1).carrier)
    (hK : ∀ s ∈ K, p.1 + s / scale ∈ I.domain) (hzero : 0 ∈ K)
    (x : ((aza R).slice p.1).carrier) :
    (jO6 R p scale jg K U hK).aaF 0 hzero x = ⟨p.1, x⟩ := by
  apply wN8 R
  · change p.1 + 0 / scale = p.1
    simp only [zero_div, add_zero]
  · change (R.product.ag2 ⟨p.1 + 0 / scale, hK 0 hzero⟩
      ((R.product.ag2
        ⟨p.1, bPX R p⟩).symm x)).val.2 = x.val.2
    rw [R.product.b1d]
    exact lM3 R
      ⟨p.1, bPX R p⟩ x
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [T3Space M] [Qp M] [Qw M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
set_option backward.isDefEq.respectTransparency false in
theorem wOd
    (R : asF F.metric I)
    (C : ∀ t : I.domain,
      aI5 (F.metric t.val) (R.product.slices t.val).abN
        (R.product.ag2 t) 1)
    (p : (aza R).point) (kappa r0 : ℝ)
    (hvol : ∀ r : ℝ, 0 < r → r ≤ r0 → Ioc (p.1 - r ^ 2) p.1 ⊆ I.domain →
      (∀ s ∈ Ioc (p.1 - r ^ 2) p.1,
        ∀ q ∈ (F.metric p.1).ball (bwa R p) r,
          |(F.connection s).iQ q| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (kappa * r ^ 3) ≤ m7 (F.metric p.1)
        ((F.metric p.1).ball (bwa R p) r)) :
    chx (aza R) p kappa r0 := by
  intro r hr hrr hI e hzero kq
  let t : I.domain := ⟨p.1, bPX R p⟩
  have z9 := lM5 R.product t (C t)
    (bwa R p) r
  change m7 (R.product.slices p.1).abN
      ((R.product.slices p.1).abN.ball
        (R.product.ag2 t p.2.val.2) r) = _ at z9
  rw [ebq R t p.2] at z9
  change ENNReal.ofReal (kappa * r ^ 3) ≤
    m7 (R.product.slices p.1).abN
      ((R.product.slices p.1).abN.ball p.2 r)
  rw [z9]
  apply hvol r hr hrr hI
  intro s hs q hq
  let y := R.product.ag2 t q
  have hy : y ∈ ((aza R).metric p.1).ball p.2 r := by
    have hball := jO8 R.product t (C t)
      (bwa R p) r
    change R.product.ag2 t '' _ =
      (R.product.slices p.1).abN.ball
        (R.product.ag2 t p.2.val.2) r at hball
    rw [ebq R t p.2] at hball
    change y ∈ (R.product.slices p.1).abN.ball p.2 r
    rw [← hball]
    exact ⟨q, hq, rfl⟩
  have h0 : (0 : ℝ) ∈ Ioc (-r ^ 2) 0 := ⟨neg_neg_of_pos (sq_pos_of_pos hr), le_rfl⟩
  have hsr : s - p.1 ∈ Ioc (-r ^ 2) 0 := by
    constructor <;> linarith [hs.1, hs.2]
  have h := kq (s - p.1) hsr y hy
  rw [wOe R C] at h
  rw [wOf R p e isPreconnected_Ioc
    h0 (hzero h0) hy hsr] at h
  change |(F.connection (p.1 + (s - p.1) / 1)).iQ y.val.2| ≤ _ at h
  have lB : p.1 + (s - p.1) / 1 = s := by ring
  have ag1 : y.val.2 = q := congrArg Prod.snd (R.product.b1d t q)
  rwa [lB, ag1] at h
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [T3Space M] [Qp M] [Qw M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
theorem wN1
    (R : asF F.metric I)
    (C : ∀ t : I.domain,
      aI5 (F.metric t.val) (R.product.slices t.val).abN
        (R.product.ag2 t) 1)
    (_hI : I.domain ⊆ Ici 0)
    (hsec : ∀ t ∈ I.domain, (F.connection t).ahW) :
    lkt (aza R) := by
  have bBU (t : ℝ) (ht : t ∈ I.domain)
      (x : ((aza R).slice t).carrier) :
      0 ≤ (aza R).scalar ⟨t, x⟩ ∧
        ((aza R).connection t).agn x = 0 := by
    constructor
    · rw [lMV R C]
      exact M04.ffU (F.connection t) x.val.2
        (hsec t ht x.val.2)
    · have h := Proofs.M13.lM1 (C ⟨t, ht⟩)
        (irh R.product ⟨t, ht⟩) (F.connection t)
        (R.aIM.at1 t) x.val.2
      rw [ebq R ⟨t, ht⟩ x] at h
      exact h.trans (wN2
        (F.connection t) x.val.2 (hsec t ht x.val.2))
  refine ⟨bBU, ?_⟩
  intro t ht x
  obtain ⟨hscalar, hneg⟩ := bBU t ht x
  refine ⟨by linarith, ?_⟩
  intro hpos
  rw [hneg] at hpos
  exact (lt_irrefl 0 hpos).elim
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
theorem prL
    {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
    [T3Space M] [Qp M] [Qw M] [SecondCountableTopology M]
    {I : mO} {F : bY 3 M I.domain}
    (R : asF F.metric I)
    (C : ∀ t : I.domain,
      aI5 (F.metric t.val) (R.product.slices t.val).abN
        (R.product.ag2 t) 1)
    (b : (aza R).alS) {t : ℝ}
    (ht : t ∈ ((aza R).box b).interval)
    (x : ((aza R).box b).carrier.carrier) :
    (aza R).scalar
        ⟨t, ((aza R).box b).forward t ht x⟩ =
      (((aza R).box b).flow.connection t).aF x := by
  change (R.aIM.at1 t).aF
    (R.product.ag2 ⟨t, ht⟩ x) = (F.connection t).aF x
  simpa only [div_one] using (C ⟨t, ht⟩).scalar_eq (F.connection t)
    (R.aIM.at1 t) x
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [T3Space M] [Qp M] [Qw M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
variable {C : l5.{u}} {origin scale : ℝ}
  {K : Set ℝ} {U : Set C.carrier}
noncomputable def dpW
    (e : abI (G) C origin scale K U)
    (s0 : ℝ) (hs0 : s0 ∈ K) (x : C.carrier) : M :=
  bwa (I := I) (F := F) R (e.aaF s0 hs0 x)
theorem lM9
    (e : abI (G) C origin scale K U) {s0 : ℝ} (hs0 : s0 ∈ K) :
    Qj (𝓡 3) (𝓡 3) ∞ (dpW R e s0 hs0) U := by
  intro x hx
  let t : I.domain := ⟨origin + s0 / scale,
    bPX (I := I) (F := F) R (e.aaF s0 hs0 x)⟩
  have heq : dpW R e s0 hs0 =
      (R.product.ag2 t).symm ∘ e.forward s0 hs0 := by
    funext y
    exact (lM3 (I := I) (F := F) R t
      (e.forward s0 hs0 y)).symm
  rw [heq]
  exact ((R.product.ag2 t).symm.contMDiff.comp_contMDiffOn
    (e.aa6 s0 hs0)) x hx
theorem wPV
    (e : abI (G) C origin scale K U) (hK : IsPreconnected K)
    {s0 s : ℝ} (hs0 : s0 ∈ K) (hs : s ∈ K)
    (ht : origin + s / scale ∈ I.domain) :
    EqOn (e.forward s hs)
      ((R.product.ag2 ⟨origin + s / scale, ht⟩) ∘
        dpW R e s0 hs0) U := by
  intro x hx
  have hp := pr0 (I := I) (F := F) R e hK hx hs hs0
  exact (ebq (I := I) (F := F) R
    ⟨origin + s / scale, ht⟩ (e.forward s hs x)).symm.trans
      (congrArg (R.product.ag2 ⟨origin + s / scale, ht⟩) hp)
set_option backward.isDefEq.respectTransparency false in
theorem lNa
    (e : abI (G) C origin scale K U) (hU : IsOpen U) (hK : IsPreconnected K)
    {s0 s : ℝ} (hs0 : s0 ∈ K) (hs : s ∈ K) {x : C.carrier} (hx : x ∈ U)
    (v w : Qd (𝓡 3) x) :
    e.abL s hs x v w =
      scale * (F.metric (origin + s / scale)).inner
        (dpW R e s0 hs0 x)
        (mfderiv (𝓡 3) (𝓡 3) (dpW R e s0 hs0) x v)
        (mfderiv (𝓡 3) (𝓡 3) (dpW R e s0 hs0) x w) := by
  let t : I.domain := ⟨origin + s / scale,
    bPX (I := I) (F := F) R (e.aaF s hs x)⟩
  let f := dpW R e s0 hs0
  have heq := wPV R e hK hs0 hs t.property
  have hlocal : e.forward s hs =ᶠ[𝓝 x] (R.product.ag2 t) ∘ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq hy
  have hf := ((lM9 R e hs0 x hx).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := hlocal.mfderiv_eq.trans
    (mfderiv_comp x ((R.product.ag2 t).mdifferentiable (by simp) _) hf)
  unfold abI.abL
  rw [hd, heq hx]
  exact congrArg (fun a : ℝ => scale * a)
    (R.product.dBx t (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {I : mO} {F : bY n M I.domain}
  (R : asF F.metric I)
  (asq : a0G R.aIM)
noncomputable def gGf (T : ℝ) (gamma : ℝ → M) :
    ℝ → R.product.e9.Point := fun s =>
  R.product.amx.tol9
    ((R.product.oZ.interval I).aD4 (T - s), gamma s)
noncomputable def lQZ (T : ℝ) (gamma : ℝ → M) (s : ℝ) :
    R.product.e9.Horizontal (gGf R T gamma s) :=
  R.product.aGg.abS
    ((R.product.oZ.interval I).aD4 (T - s)) (gamma s)
    (jV gamma s)
theorem w1I (T : ℝ) (gamma : ℝ → M) {s : ℝ}
    (hs : T - s ∈ I.domain) :
    aD5 (aY6 R asq)
      (gGf R T gamma) (lQZ R T gamma) s =
      aBX F T gamma s := by
  let D := R.product.oZ.interval I
  let t := D.aD4 (T - s)
  have hscalar := jQE R F.connection t (gamma s)
  have d7 := lQX R.product t (gamma s)
    (jV gamma s) (jV gamma s)
  have htime : t.val = T - s := D.cgb hs
  rw [htime] at hscalar d7
  change Real.sqrt s * (afA R.aIM
      (R.product.amx.tol9 (t, gamma s)) +
    R.product.e9.q8.inner
      (R.product.amx.tol9 (t, gamma s))
      (R.product.aGg.abS t (gamma s) (jV gamma s))
      (R.product.aGg.abS t (gamma s) (jV gamma s))) = _
  rw [← hscalar, ← d7]
  rfl
theorem pxk {T a b : ℝ} (q : adA F T a b) :
    Qj (𝓘(ℝ, ℝ)) (gI n) 1
      (gGf R T q.curve) (Ioo a b) := by
  have lB := wRY (R.product.oZ.interval I) T
    (fun s hs => q.agF s (Ioo_subset_Icc_self hs))
  exact (R.product.amx.smooth.of_le (by simp)).comp_contMDiffOn
    ((lB.of_le (by simp)).prodMk q.regular)
set_option backward.isDefEq.respectTransparency false in
theorem w1J {T a b : ℝ} (q : adA F T a b)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    mfderiv (𝓘(ℝ, ℝ)) (gI n) (gGf R T q.curve) s 1 =
      -R.product.e9.ajt (gGf R T q.curve s) +
        (lQZ R T q.curve s).val := by
  have hq := (q.regular.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
    (by norm_num)
  have lB : HasDerivWithinAt (fun r => T - r) (-1) (Ioo a b) s := by
    simpa using ((hasDerivAt_id s).const_sub T).hasDerivWithinAt
  have hv := pt2 R.product.amx
    R.product.aGg hs (isOpen_Ioo.uniqueDiffWithinAt hs) lB
    (fun r hr => q.agF r (Ioo_subset_Icc_self hr)) hq.mdifferentiableWithinAt
  have hlift := (pxk R q).contMDiffAt
    (isOpen_Ioo.mem_nhds hs) |>.mdifferentiableAt (by norm_num)
  change MDifferentiableAt (𝓘(ℝ, ℝ)) (gI n)
    (fun r => R.product.amx.tol9
      ((R.product.oZ.interval I).aD4 (T - r), q.curve r)) s at hlift
  rw [mfderivWithin_eq_mfderiv (isOpen_Ioo.uniqueMDiffWithinAt hs) hlift,
    mfderivWithin_eq_mfderiv (isOpen_Ioo.uniqueMDiffWithinAt hs) hq] at hv
  rw [neg_one_smul] at hv
  convert! hv using 1
noncomputable def lQW {T a b : ℝ} (q : adA F T a b) :
    zH (aY6 R asq) T a b
      (R.product.amx.tol9
        ((⟨T - a, q.agF a ⟨le_rfl, q.ordered.le⟩⟩, q.curve a)))
      (R.product.amx.tol9
        ((⟨T - b, q.agF b ⟨q.ordered.le, le_rfl⟩⟩, q.curve b))) where
  akW := q.nonnegative
  ad4 := q.ordered
  a0H := R.product.amx.asE _
  bhl := R.product.amx.asE _
  curve := gGf R T q.curve
  aTy := by
    apply congrArg R.product.amx.tol9
    apply Prod.ext
    · exact Subtype.ext ((R.product.oZ.interval I).cgb
        (q.agF a ⟨le_rfl, q.ordered.le⟩))
    · rfl
  aQy := by
    apply congrArg R.product.amx.tol9
    apply Prod.ext
    · exact Subtype.ext ((R.product.oZ.interval I).cgb
        (q.agF b ⟨q.ordered.le, le_rfl⟩))
    · rfl
  ay6 := by
    intro s hs
    exact (R.product.amx.asE _).trans
      ((R.product.oZ.interval I).cgb (q.agF s hs))
  bqM := R.product.amx.smooth.continuous.comp_continuousOn
    (((R.product.oZ.interval I).ihV.comp
      (continuous_const.sub continuous_id).continuousOn q.agF).prodMk q.continuous)
  a2Y := pxk R q
  zP := lQZ R T q.curve
  a5B := fun s hs => w1J R q hs
  a7U := q.a1G.congr_uIoo (by
    rw [uIoo_of_le q.ordered.le]
    intro s hs
    exact (w1I R asq T q.curve
      (q.agF s (Ioo_subset_Icc_self hs))).symm)
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem hw6 (D : aO g)
    (B : Qo (Qa ℝ (Fin n)) M)
    (hB : Qj (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : Qj (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ B.source)
    {f : M → ℝ} (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (B x))
    (v w : Qa ℝ (Fin n)) :
    D.k8 f (B x) (mfderiv (𝓡 n) (𝓡 n) B x v)
        (mfderiv (𝓡 n) (𝓡 n) B x w) =
      fderiv ℝ (fderiv ℝ (f ∘ B)) x v w -
        fderiv ℝ (f ∘ B) x
          (abq.aaZ (g.c7 B) x v w) := by
  have hD : B.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hB.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ B.source) :
      (mfderiv (𝓡 n) (𝓡 n) B y).IsInvertible := ⟨hD.mfderiv hy, rfl⟩
  have hcoeff : Qc ℝ ∞ (g.c7 B) B.source := by
    intro y hy
    exact (g.aii
      (hB.contMDiffAt (B.open_source.mem_nhds hy))).contDiffWithinAt
  obtain ⟨gE, DE, V, hVo, hxV, _, hE⟩ :=
    RiemannianMetric.aIZ B.open_source hx
      (g.c7 B) hcoeff (fun y _ a b => g.symm _ _ _)
      (fun y hy a ha => by
        apply g.pos (B y)
        intro hzero
        apply ha
        apply (hi y hy).injective
        rw [map_zero]
        exact hzero)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 B := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) B y).IsInvertible :=
    Filter.mem_of_superset (B.open_source.mem_nhds hx) hi
  have d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qa ℝ (Fin n),
      gE.inner y a b = g.inner (B y)
        (mfderiv (𝓡 n) (𝓡 n) B y a) (mfderiv (𝓡 n) (𝓡 n) B y b) := by
    filter_upwards [heq] with y hy a b
    exact congrArg (fun C => C a b) hy
  have hΓ : abq.aaZ gE.jd x =
      abq.aaZ (g.c7 B) x := by
    simp only [abq.aaZ, heq.self_of_nhds, heq.fderiv_eq]
  rw [← DE.cx3 D
    (hB.contMDiffAt (B.open_source.mem_nhds hx)) hinv d7 hf,
    DE.cOA
      (contMDiffAt_iff_contDiffAt.mp
        (hf.comp x (hB.contMDiffAt (B.open_source.mem_nhds hx)))), hΓ]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
open Set Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace PoincareMT.aRH
open PoincareMT.ah8
variable {E : Type*} [Qh E] [Qr ℝ E]
theorem fHb {f : ℝ × ℝ → ℝ} {s t : ℝ} (hf : Qn ℝ f (s, t)) :
    Qf (fun σ => f (σ, t)) (fderiv ℝ f (s, t) ((1 : ℝ), (0 : ℝ))) s :=
  hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
theorem twQ {f : ℝ × ℝ → ℝ} {s t : ℝ} (hf : Qn ℝ f (s, t)) :
    deriv (fun σ => f (σ, t)) s = fderiv ℝ f (s, t) ((1 : ℝ), (0 : ℝ)) :=
  (fHb hf).deriv
theorem d4W {f : ℝ × ℝ → ℝ} {s t : ℝ} (hf : Qn ℝ f (s, t)) :
    Qf (fun τ => f (s, τ)) (fderiv ℝ f (s, t) ((0 : ℝ), (1 : ℝ))) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
section Regularity
variable {P : Type*} [Qh P] [Qr ℝ P]
theorem ocd {Γ : E → E →L[ℝ] E →L[ℝ] E} {u V : P → E}
    {U : Set E} {s : Set P} (hΓ : Qc ℝ 1 Γ U) (hu : Qg ℝ 2 u)
    (hV : Qg ℝ 2 V) (hmaps : Set.MapsTo u s U) (d : P) :
    Qc ℝ 1 (aco Γ u V d) s := by
  have h1 : Qg ℝ 1 (fun q : P => fderiv ℝ V q d) :=
    (hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h2 : Qc ℝ 1 (fun q : P => Γ (u q)) s :=
    hΓ.comp (hu.of_le (by norm_num)).contDiffOn hmaps
  have h3 : Qg ℝ 1 (fun q : P => fderiv ℝ u q d) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h4 : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have h : aco Γ u V d
      = fun q : P => fderiv ℝ V q d + Γ (u q) (fderiv ℝ u q d) (V q) := rfl
  rw [h]
  exact h1.contDiffOn.add ((h2.clm_apply h3.contDiffOn).clm_apply h4.contDiffOn)
theorem hMt {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : P → E}
    {U : Set E} {s : Set P} (hG : Qc ℝ 2 G U) (hu : Qg ℝ 3 u)
    (hmaps : Set.MapsTo u s U) (dt : P) :
    Qc ℝ 2 (a6t G u dt) s := by
  have hX : Qg ℝ 2 (fun q : P => fderiv ℝ u q dt) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hGu : Qc ℝ 2 (fun q : P => G (u q)) s :=
    hG.comp (hu.of_le (by norm_num)).contDiffOn hmaps
  have h : a6t G u dt
      = fun q : P => (1 / 2 : ℝ) * G (u q) (fderiv ℝ u q dt) (fderiv ℝ u q dt) := rfl
  rw [h]
  exact contDiffOn_const.mul ((hGu.clm_apply hX.contDiffOn).clm_apply hX.contDiffOn)
end Regularity
def dlx (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (u : ℝ × ℝ → E) (t : ℝ) : ℝ :=
  G (u (0, t))
      (aco Γ u (fun q => fderiv ℝ u q (1, 0)) (0, 1) (0, t))
      (aco Γ u (fun q => fderiv ℝ u q (1, 0)) (0, 1) (0, t))
    - G (u (0, t))
        (aWd Γ (u (0, t)) (fderiv ℝ u (0, t) (1, 0))
          (fderiv ℝ u (0, t) (0, 1)) (fderiv ℝ u (0, t) (0, 1)))
        (fderiv ℝ u (0, t) (1, 0))
def dyX (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (u : ℝ × ℝ → E) (t : ℝ) : ℝ :=
  G (u (0, t))
    (aco Γ u (fun q => fderiv ℝ u q (1, 0)) (1, 0) (0, t))
    (fderiv ℝ u (0, t) (0, 1))
section Piece
variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : ℝ × ℝ → E}
private def kU8 (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (u : ℝ × ℝ → E) : ℝ × ℝ → ℝ :=
  fun q => G (u q) (aco Γ u (fun r => fderiv ℝ u r ((1 : ℝ), (0 : ℝ)))
    ((1 : ℝ), (0 : ℝ)) q) (fderiv ℝ u q ((0 : ℝ), (1 : ℝ)))
private theorem oce {U : Set E} {s : Set (ℝ × ℝ)}
    (hG : Qc ℝ 2 G U) (hΓ : Qc ℝ 1 Γ U) (hu : Qg ℝ 3 u)
    (hmaps : Set.MapsTo u s U) : Qc ℝ 1 (kU8 G Γ u) s := by
  have hY2 : Qg ℝ 2 (fun r : ℝ × ℝ => fderiv ℝ u r ((1 : ℝ), (0 : ℝ))) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hcov : Qc ℝ 1 (aco Γ u
      (fun r : ℝ × ℝ => fderiv ℝ u r ((1 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ))) s :=
    ocd hΓ (hu.of_le (by norm_num)) hY2 hmaps _
  have hX1 : Qg ℝ 1 (fun q : ℝ × ℝ => fderiv ℝ u q ((0 : ℝ), (1 : ℝ))) :=
    ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).of_le (by norm_num)
  have hGu : Qc ℝ 1 (fun q : ℝ × ℝ => G (u q)) s :=
    (hG.of_le (by norm_num)).comp (hu.of_le (by norm_num)).contDiffOn hmaps
  exact (hGu.clm_apply hcov).clm_apply hX1.contDiffOn
theorem twR {U : Set E} {J : Set ℝ}
    (hG : Qc ℝ 2 G U) (hΓ : Qc ℝ 1 Γ U) (hu : Qg ℝ 3 u)
    (hJ : ∀ t ∈ J, u ((0 : ℝ), t) ∈ U) :
    Qc ℝ 1 (dyX G Γ u) J := by
  have hb : Qc ℝ 1 (kU8 G Γ u) (u ⁻¹' U) :=
    oce hG hΓ hu (fun q hq => hq)
  have w8 : Qg ℝ 1 (fun t : ℝ => ((0 : ℝ), t)) := contDiff_const.prodMk contDiff_id
  exact hb.comp w8.contDiffOn (fun t ht => hJ t ht)
theorem jnM {U : Set E} {J : Set ℝ} (hU : IsOpen U)
    (hG : Qc ℝ 2 G U) (hΓ : Qc ℝ 1 Γ U) (hu : Qg ℝ 3 u)
    (hJ : ∀ t ∈ J, u ((0 : ℝ), t) ∈ U) :
    Qs (dlx G Γ u) J := by
  have w8 : Qt (fun t : ℝ => ((0 : ℝ), t)) := continuous_const.prodMk continuous_id
  have jn1 : Set.MapsTo u (u ⁻¹' U) U := fun q hq => hq
  have twS : Set.MapsTo (fun t : ℝ => ((0 : ℝ), t)) J (u ⁻¹' U) := fun t ht => hJ t ht
  have hY2 : Qg ℝ 2 (fun r : ℝ × ℝ => fderiv ℝ u r ((1 : ℝ), (0 : ℝ))) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hT2 : Qg ℝ 2 (fun r : ℝ × ℝ => fderiv ℝ u r ((0 : ℝ), (1 : ℝ))) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hx : Qs (fun t : ℝ => u ((0 : ℝ), t)) J := (hu.continuous.comp w8).continuousOn
  have kU9 : Set.MapsTo (fun t : ℝ => u ((0 : ℝ), t)) J U := fun t ht => hJ t ht
  have hX : Qs (fun t : ℝ => fderiv ℝ u ((0 : ℝ), t) ((1 : ℝ), (0 : ℝ))) J :=
    (hY2.continuous.comp w8).continuousOn
  have hT : Qs (fun t : ℝ => fderiv ℝ u ((0 : ℝ), t) ((0 : ℝ), (1 : ℝ))) J :=
    (hT2.continuous.comp w8).continuousOn
  have hD : Qs (fun t : ℝ => aco Γ u
      (fun r : ℝ × ℝ => fderiv ℝ u r ((1 : ℝ), (0 : ℝ))) ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), t)) J :=
    (ocd hΓ (hu.of_le (by norm_num)) hY2 jn1 _).continuousOn.comp
      w8.continuousOn twS
  have hΓc : Qs (fun t : ℝ => Γ (u ((0 : ℝ), t))) J := hΓ.continuousOn.comp hx kU9
  have hdΓ : Qs (fun t : ℝ => fderiv ℝ Γ (u ((0 : ℝ), t))) J :=
    (hΓ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hx kU9
  have hGc : Qs (fun t : ℝ => G (u ((0 : ℝ), t))) J := hG.continuousOn.comp hx kU9
  have hR : Qs (fun t : ℝ => aWd Γ (u ((0 : ℝ), t))
      (fderiv ℝ u ((0 : ℝ), t) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ u ((0 : ℝ), t) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ u ((0 : ℝ), t) ((0 : ℝ), (1 : ℝ)))) J :=
    ((((hdΓ.clm_apply hX).clm_apply hT).clm_apply hT).sub
        (((hdΓ.clm_apply hT).clm_apply hX).clm_apply hT)
      |>.add ((hΓc.clm_apply hX).clm_apply ((hΓc.clm_apply hT).clm_apply hT)))
      |>.sub ((hΓc.clm_apply hT).clm_apply ((hΓc.clm_apply hX).clm_apply hT))
  exact ((hGc.clm_apply hD).clm_apply hD).sub ((hGc.clm_apply hR).clm_apply hX)
theorem twT {t : ℝ} {U : Set E} (hU : IsOpen U)
    (bK2 : ∀ x X Y, G x X Y = G x Y X)
    (bHS : ∀ x X Y, Γ x X Y = Γ x Y X)
    (lV : ∀ x ∈ U, cOJ G Γ x)
    (hG : Qc ℝ 2 G U) (hΓ : Qc ℝ 1 Γ U) (hu : Qg ℝ 3 u)
    (hmem : u ((0 : ℝ), t) ∈ U)
    (ow : aco Γ u (fun q => fderiv ℝ u q (0, 1)) (0, 1) (0, t) = 0) :
    deriv (fun σ : ℝ => deriv (fun ρ : ℝ => a6t G u ((0 : ℝ), (1 : ℝ)) (ρ, t)) σ) 0
      = deriv (dyX G Γ u) t + dlx G Γ u t := by
  have amu : IsOpen (u ⁻¹' U) := hU.preimage hu.continuous
  have jn1 : Set.MapsTo u (u ⁻¹' U) U := fun q hq => hq
  have hW0 : ((0 : ℝ), t) ∈ u ⁻¹' U := hmem
  have hMw : u ⁻¹' U ∈ 𝓝 ((0 : ℝ), t) := amu.mem_nhds hW0
  have hUnhds : U ∈ 𝓝 (u ((0 : ℝ), t)) := hU.mem_nhds hmem
  have hf2 : Qc ℝ 2 (a6t G u ((0 : ℝ), (1 : ℝ))) (u ⁻¹' U) :=
    hMt hG hu jn1 _
  have twU : IsOpen {σ : ℝ | (σ, t) ∈ u ⁻¹' U} :=
    amu.preimage (continuous_id.prodMk continuous_const)
  have hinner :
      (fun σ : ℝ => deriv (fun ρ : ℝ => a6t G u ((0 : ℝ), (1 : ℝ)) (ρ, t)) σ)
        =ᶠ[𝓝 (0 : ℝ)] fun σ : ℝ =>
          fderiv ℝ (a6t G u ((0 : ℝ), (1 : ℝ))) (σ, t) ((1 : ℝ), (0 : ℝ)) := by
    filter_upwards [twU.mem_nhds (show (0 : ℝ) ∈ {σ : ℝ | (σ, t) ∈ u ⁻¹' U} from hW0)]
      with σ hσ
    exact twQ
      ((hf2.contDiffAt (amu.mem_nhds hσ)).differentiableAt (by norm_num))
  have hg1 : Qc ℝ 1 (fun q : ℝ × ℝ =>
      fderiv ℝ (a6t G u ((0 : ℝ), (1 : ℝ))) q ((1 : ℝ), (0 : ℝ))) (u ⁻¹' U) :=
    (hf2.fderiv_of_isOpen amu (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have o9 : Qf
      (fun σ : ℝ => fderiv ℝ (a6t G u ((0 : ℝ), (1 : ℝ))) (σ, t) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fun q : ℝ × ℝ =>
          fderiv ℝ (a6t G u ((0 : ℝ), (1 : ℝ))) q ((1 : ℝ), (0 : ℝ)))
        ((0 : ℝ), t) ((1 : ℝ), (0 : ℝ))) 0 :=
    fHb (f := fun q : ℝ × ℝ =>
      fderiv ℝ (a6t G u ((0 : ℝ), (1 : ℝ))) q ((1 : ℝ), (0 : ℝ)))
      ((hg1.contDiffAt hMw).differentiableAt (by norm_num))
  rw [hinner.deriv_eq, o9.deriv]
  have hsv := twV (G := G) (Γ := Γ) (u := u) (p := ((0 : ℝ), t))
    (ds := ((1 : ℝ), (0 : ℝ))) (dt := ((0 : ℝ), (1 : ℝ)))
    bK2 (by filter_upwards [hUnhds] with x hx using lV x hx) bHS
    (hG.contDiffAt hUnhds) hu.contDiffAt
    ((hΓ.contDiffAt hUnhds).differentiableAt (by norm_num)) ow
  rw [hsv]
  have eKQ : deriv (dyX G Γ u) t
      = fderiv ℝ (fun q : ℝ × ℝ => G (u q)
          (aco Γ u (fun r => fderiv ℝ u r ((1 : ℝ), (0 : ℝ)))
            ((1 : ℝ), (0 : ℝ)) q) (fderiv ℝ u q ((0 : ℝ), (1 : ℝ))))
          ((0 : ℝ), t) ((0 : ℝ), (1 : ℝ)) :=
    (d4W (f := kU8 G Γ u)
      (((oce hG hΓ hu jn1).contDiffAt hMw).differentiableAt (by norm_num))).deriv
  rw [eKQ, dlx]
  ring
theorem twW {τ₀ τ₁ r : ℝ} {U : Set E}
    (hτ : τ₀ ≤ τ₁) (hr : 0 < r) (hU : IsOpen U)
    (bK2 : ∀ x X Y, G x X Y = G x Y X)
    (bHS : ∀ x X Y, Γ x X Y = Γ x Y X)
    (lV : ∀ x ∈ U, cOJ G Γ x)
    (hG : Qc ℝ 2 G U) (hΓ : Qc ℝ 1 Γ U)
    (hu : Qg ℝ 3 u)
    (b0n : ∀ p ∈ Set.Ioo (-r) r ×ˢ Set.Ioo (τ₀ - r) (τ₁ + r), u p ∈ U)
    (ow : ∀ t ∈ Set.Icc τ₀ τ₁,
      aco Γ u (fun q => fderiv ℝ u q (0, 1)) (0, 1) (0, t) = 0) :
    deriv (deriv (fun s => ∫ t in τ₀..τ₁, a6t G u (0, 1) (s, t))) 0
      = (dyX G Γ u τ₁ - dyX G Γ u τ₀)
        + ∫ t in τ₀..τ₁, dlx G Γ u t := by
  set J : Set ℝ := Set.Ioo (τ₀ - r) (τ₁ + r) with kVa
  have b0o : ∀ t ∈ J, u ((0 : ℝ), t) ∈ U := fun t ht =>
    b0n ((0 : ℝ), t) ⟨⟨by linarith, by linarith⟩, ht⟩
  have hsub : Set.uIcc τ₀ τ₁ ⊆ J := by
    rw [Set.uIcc_of_le hτ]
    exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf2 : Qc ℝ 2 (a6t G u ((0 : ℝ), (1 : ℝ)))
      (Set.Ioo ((0 : ℝ) - r) ((0 : ℝ) + r) ×ˢ Set.Ioo (τ₀ - r) (τ₁ + r)) := by
    refine hMt hG hu (fun p hp => b0n p ⟨?_, hp.2⟩) _
    have := hp.1
    simpa using this
  have agg : deriv (deriv
        (fun s : ℝ => ∫ t in τ₀..τ₁, a6t G u ((0 : ℝ), (1 : ℝ)) (s, t))) 0
      = ∫ t in τ₀..τ₁, deriv
          (fun σ : ℝ => deriv (fun ρ : ℝ => a6t G u ((0 : ℝ), (1 : ℝ)) (ρ, t)) σ) 0 :=
    twJ hτ hr hf2
  rw [agg]
  have hpt : ∀ t ∈ Set.uIcc τ₀ τ₁,
      deriv (fun σ : ℝ =>
          deriv (fun ρ : ℝ => a6t G u ((0 : ℝ), (1 : ℝ)) (ρ, t)) σ) 0
        = deriv (dyX G Γ u) t + dlx G Γ u t := by
    intro t ht
    have htJ : t ∈ J := hsub ht
    rw [Set.uIcc_of_le hτ] at ht
    exact twT hU bK2 bHS lV hG hΓ hu (b0o t htJ)
      (ow t ht)
  rw [intervalIntegral.integral_congr hpt]
  have hΦ1 : Qc ℝ 1 (dyX G Γ u) J :=
    twR hG hΓ hu b0o
  have hcΦ : Qs (deriv (dyX G Γ u)) J :=
    hΦ1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hcI : Qs (dlx G Γ u) J :=
    jnM hU hG hΓ hu b0o
  rw [intervalIntegral.integral_add ((hcΦ.mono hsub).intervalIntegrable)
    ((hcI.mono hsub).intervalIntegrable)]
  have d4X : (∫ t in τ₀..τ₁, deriv (dyX G Γ u) t)
      = dyX G Γ u τ₁ - dyX G Γ u τ₀ :=
    intervalIntegral.integral_deriv_eq_sub' _ rfl
      (fun x hx =>
        (hΦ1.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))).differentiableAt (by norm_num))
      (hcΦ.mono hsub)
  rw [d4X]
theorem twM {τ₀ τ₁ r : ℝ} {U : Set E}
    (hτ : τ₀ ≤ τ₁) (hr : 0 < r) (hU : IsOpen U)
    (bK2 : ∀ x X Y, G x X Y = G x Y X)
    (bHS : ∀ x X Y, Γ x X Y = Γ x Y X)
    (lV : ∀ x ∈ U, cOJ G Γ x)
    (hG : Qc ℝ 2 G U) (hΓ : Qc ℝ 1 Γ U)
    (hu : Qg ℝ 3 u)
    (b0n : ∀ p ∈ Set.Ioo (-r) r ×ˢ Set.Ioo (τ₀ - r) (τ₁ + r), u p ∈ U)
    (ow : ∀ t ∈ Set.Icc τ₀ τ₁,
      aco Γ u (fun q => fderiv ℝ u q (0, 1)) (0, 1) (0, t) = 0)
    (hj₀ : aco Γ u (fun q => fderiv ℝ u q (1, 0)) (1, 0) (0, τ₀) = 0)
    (hj₁ : aco Γ u (fun q => fderiv ℝ u q (1, 0)) (1, 0) (0, τ₁) = 0) :
    deriv (deriv (fun s => ∫ t in τ₀..τ₁, a6t G u (0, 1) (s, t))) 0
      = ∫ t in τ₀..τ₁, dlx G Γ u t := by
  have h₀ : dyX G Γ u τ₀ = 0 := by
    show G (u ((0 : ℝ), τ₀))
      (aco Γ u (fun q => fderiv ℝ u q ((1 : ℝ), (0 : ℝ)))
        ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), τ₀)) (fderiv ℝ u ((0 : ℝ), τ₀) ((0 : ℝ), (1 : ℝ))) = 0
    rw [hj₀]
    simp
  have h₁ : dyX G Γ u τ₁ = 0 := by
    show G (u ((0 : ℝ), τ₁))
      (aco Γ u (fun q => fderiv ℝ u q ((1 : ℝ), (0 : ℝ)))
        ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), τ₁)) (fderiv ℝ u ((0 : ℝ), τ₁) ((0 : ℝ), (1 : ℝ))) = 0
    rw [hj₁]
    simp
  rw [twW hτ hr hU bK2 bHS lV hG hΓ hu
    b0n ow, h₀, h₁]
  ring
end Piece
end PoincareMT.aRH
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
namespace PoincareMT.ah8
open abq aF4
variable {P E : Type*}
  [Qh P] [Qr ℝ P]
  [Qh E] [Qr ℝ E]
theorem e98
    (A : E → E →L[ℝ] E →L[ℝ] E) {u u' : P → E} (V : P → E)
    {p : P} (h : u =ᶠ[𝓝 p] u') (d : P) :
    aco A u V d p = aco A u' V d p := by
  simp only [aco, h.fderiv_eq, h.eq_of_nhds]
theorem n1Z
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {u V : P → E} {p : P}
    (hB : Qn ℝ B (u p)) (hC : Qn ℝ C (f (u p)))
    (aVs : (B (u p)).IsInvertible) (aHi : (C (f (u p))).IsInvertible)
    (a8J : ∀ᶠ y in 𝓝 (u p), ∀ a b, B y a b = B y b a)
    (bB9 : ∀ᶠ y in 𝓝 (f (u p)), ∀ a b, C y a b = C y b a)
    (hf : Ql ℝ ∞ f (u p))
    (hsurj : Function.Surjective (fderiv ℝ f (u p)))
    (d7 : ∀ᶠ y in 𝓝 (u p), ∀ a b,
      B y a b = C (f y) (fderiv ℝ f y a) (fderiv ℝ f y b))
    (hu : Qn ℝ u p) (hV : Qn ℝ V p) (d : P) :
    aco (aaZ C) (f ∘ u)
        (fun q => fderiv ℝ f (u q) (V q)) d p =
      fderiv ℝ f (u p) (aco (aaZ B) u V d p) := by
  have hDf := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have aaL := (hDf.hasFDerivAt.comp p hu.hasFDerivAt).clm_apply hV.hasFDerivAt
  simp only [Function.comp_def] at aaL
  have arx := (hf.differentiableAt (by simp)).hasFDerivAt.comp p hu.hasFDerivAt
  rw [aco, aaL.fderiv, arx.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply]
  rw [sZH hB hC aVs aHi a8J bB9 hf hsurj d7]
  simp only [aco, map_add]
  abel
section Manifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
private theorem s5N
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (h : B =ᶠ[𝓝 x] C) (u v w : E) :
    be2 B x u v w = be2 C x u v w := by
  have hΓ : ∀ᶠ y in 𝓝 x, ∀ a b,
      ajp B y a b = ajp C y a b := by
    filter_upwards [h.eventually_nhds] with y hy a b
    have hBC : B =ᶠ[𝓝 y] C := hy
    simp only [ajp, hBC.eq_of_nhds, hBC.fderiv_eq]
  have hΓ' (a b : E) : (fun y => ajp B y a b) =ᶠ[𝓝 x]
      (fun y => ajp C y a b) := hΓ.mono fun _ hy => hy a b
  simp only [be2, (hΓ' v w).fderiv_eq, (hΓ' u w).fderiv_eq,
    hΓ.self_of_nhds]
theorem dM0 (g : RiemannianMetric n M)
    (D : aO g) (a : M) {z : M}
    (hz : z ∈ (extChartAt (𝓡 n) a).source)
    (u v w : Qd (𝓡 n) z) :
    be2 (g.c7 (extChartAt (𝓡 n) a).symm)
      (extChartAt (𝓡 n) a z)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) z u)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) z v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) z w) =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) z (D.curvature z u v w) := by
  let c := extChartAt (𝓡 n) a
  let p := c z
  have hp : p ∈ c.target := c.map_source hz
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Qq (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, V, hVo, hpV, _, hE⟩ :=
    RiemannianMetric.aIZ (isOpen_extChartAt_target a) hp
      (g.c7 c.symm) (g.apf a)
      (fun y _ b d => g.symm _ _ _)
      (fun y hy b hb => by
        apply g.pos (c.symm y)
        intro hzero
        apply hb
        apply (hi y hy).injective
        rw [map_zero]
        exact hzero)
  have heq : gE.jd =ᶠ[𝓝 p] g.c7 c.symm := by
    filter_upwards [hVo.mem_nhds hpV] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' hp) hi
  have d7 : ∀ᶠ y in 𝓝 p, ∀ b d : Qa ℝ (Fin n),
      gE.inner y b d = g.inner (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y b)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y d) := by
    filter_upwards [heq] with y hy b d
    exact congrArg (fun B => B b d) hy
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hz
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have hid' (b : Qd (𝓡 n) z) :
      mfderiv (𝓡 n) (𝓡 n) c.symm p (mfderiv (𝓡 n) (𝓡 n) c z b) = b :=
    congrArg (fun L => L b) hid
  rw [← s5N heq,
    fa4 DE,
    DE.jf4 D (hc p hp) hinv d7]
  apply (hi p hp).injective
  rw [(hi p hp).self_apply_inverse, hid', hid', hid', hid']
  exact congrArg (fun y => D.curvature y u v w) (c.left_inv hz)
noncomputable def afs (g : RiemannianMetric n M)
    (u : P → M) (V : (q : P) → Qd (𝓡 n) (u q)) (d p : P) :
    Qd (𝓡 n) (u p) :=
  let c := extChartAt (𝓡 n) (u p)
  (mfderiv (𝓡 n) (𝓡 n) c (u p)).inverse
    (aco (aaZ (g.c7 c.symm))
      (c ∘ u)
      (fun q => mfderiv (𝓡 n) (𝓡 n) c (u q) (V q)) d p)
private theorem n10 (a b : M) {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) a).target)
    (hb : (extChartAt (𝓡 n) a).symm x ∈ (extChartAt (𝓡 n) b).source) :
    Ql ℝ ∞ ((extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hb)).comp x
    ((contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hx))
theorem kP5 (a b : M) {z : M}
    (ha : z ∈ (extChartAt (𝓡 n) a).source)
    (hb : z ∈ (extChartAt (𝓡 n) b).source) (v : Qd (𝓡 n) z) :
    fderiv ℝ ((extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm)
        (extChartAt (𝓡 n) a z) (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) z v) =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) z v := by
  have hleft := (extChartAt (𝓡 n) a).left_inv ha
  have hd := mfderiv_comp (extChartAt (𝓡 n) a z)
    (mdifferentiableAt_extChartAt (x := b)
      (by simpa only [hleft, extChartAt_source] using hb))
    (((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds
        ((extChartAt (𝓡 n) a).map_source ha))).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) ha
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have hv := congrArg (fun L => L v) hi
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm
    (extChartAt (𝓡 n) a z) (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) z v) = v at hv
  erw [hd, ContinuousLinearMap.comp_apply, hv]
  exact congrArg (fun y => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) y v) hleft
private theorem s5O (g : RiemannianMetric n M) (a b : M)
    {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) a).target)
    (hb : (extChartAt (𝓡 n) a).symm x ∈ (extChartAt (𝓡 n) b).source)
    (v w : Qa ℝ (Fin n)) :
    g.c7 (extChartAt (𝓡 n) a).symm x v w =
      g.c7 (extChartAt (𝓡 n) b).symm
        (((extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm) x)
        (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm) x v)
        (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm) x w) := by
  let f := (extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm
  have ha := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hx)
  have hf := n10 a b hx hb
  have hb' := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) b).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) b).mem_nhds
      ((extChartAt (𝓡 n) b).map_source hb))
  have heq : ((extChartAt (𝓡 n) b).symm ∘ f) =ᶠ[𝓝 x]
      (extChartAt (𝓡 n) a).symm := by
    filter_upwards [ha.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source b).mem_nhds hb)] with y hy
    exact (extChartAt (𝓡 n) b).left_inv hy
  have hd := mfderiv_comp x (hb'.mdifferentiableAt (by simp))
    (hf.differentiableAt (by simp)).mdifferentiableAt
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hd
  have hdv := congrArg (fun L => L v) hd
  have hdw := congrArg (fun L => L w) hd
  change g.inner ((extChartAt (𝓡 n) a).symm x)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm x v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm x w) = _
  erw [hdv, hdw]
  exact congrArg (fun y => g.inner y
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (f x) (fderiv ℝ f x v))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (f x) (fderiv ℝ f x w)))
    heq.self_of_nhds.symm
set_option maxHeartbeats 2000000 in
theorem kLt (g : RiemannianMetric n M) (a b : M)
    {u V : P → EuclideanSpace ℝ (Fin n)} {p : P}
    (ha : u p ∈ (extChartAt (𝓡 n) a).target)
    (hb : (extChartAt (𝓡 n) a).symm (u p) ∈ (extChartAt (𝓡 n) b).source)
    (hu : DifferentiableAt ℝ u p) (hV : DifferentiableAt ℝ V p) (d : P) :
    let f := (extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm
    aco (aaZ (g.c7 (extChartAt (𝓡 n) b).symm))
        (f ∘ u) (fun q => fderiv ℝ f (u q) (V q)) d p =
      fderiv ℝ f (u p)
        (aco (aaZ
          (g.c7 (extChartAt (𝓡 n) a).symm)) u V d p) := by
  let f := (extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm
  have d7 : ∀ᶠ x in 𝓝 (u p), ∀ v w,
      g.c7 (extChartAt (𝓡 n) a).symm x v w =
        g.c7 (extChartAt (𝓡 n) b).symm (f x)
          (fderiv ℝ f x v) (fderiv ℝ f x w) := by
    have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds ha)
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds ha,
      hc.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds hb)]
      with x hxa hxb v w
    exact s5O g a b hxa hxb v w
  have hb' := (extChartAt (𝓡 n) b).map_source hb
  exact n1Z
    (((g.apf a).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds ha)).differentiableAt (by simp))
    (((g.apf b).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) b).mem_nhds hb')).differentiableAt (by simp))
    (g.aDh a ha) (g.aDh b hb')
    (Eventually.of_forall fun _ v w => g.symm _ _ _)
    (Eventually.of_forall fun _ v w => g.symm _ _ _)
    (n10 a b ha hb)
    (faU (g.aDh a ha)
      d7.self_of_nhds) d7 hu hV d
theorem eJq (g : RiemannianMetric n M) (a : M)
    {u : P → M} {V : (q : P) → Qd (𝓡 n) (u q)} {p : P}
    (ha : u p ∈ (extChartAt (𝓡 n) a).source) (hu : ContinuousAt u p)
    (hcu : Qn ℝ ((extChartAt (𝓡 n) a) ∘ u) p)
    (hV : Qn ℝ
      (fun q => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (u q) (V q)) p)
    (d : P) :
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (u p)
        (afs g u V d p) =
      aco (aaZ
        (g.c7 (extChartAt (𝓡 n) a).symm))
        ((extChartAt (𝓡 n) a) ∘ u)
        (fun q => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (u q) (V q)) d p := by
  let b := u p
  let ca := extChartAt (𝓡 n) a
  let cb := extChartAt (𝓡 n) b
  let f := cb ∘ ca.symm
  let ua := ca ∘ u
  let Va := fun q => mfderiv (𝓡 n) (𝓡 n) ca (u q) (V q)
  have hb : u p ∈ cb.source := mem_extChartAt_source (u p)
  have iJ : ∀ᶠ q in 𝓝 p, u q ∈ ca.source ∧ u q ∈ cb.source :=
    hu.preimage_mem_nhds (inter_mem
      ((isOpen_extChartAt_source a).mem_nhds ha)
      ((isOpen_extChartAt_source b).mem_nhds hb))
  have hub : cb ∘ u =ᶠ[𝓝 p] f ∘ ua := by
    filter_upwards [iJ] with q hq
    simp only [f, ua, Function.comp_apply, ca.left_inv hq.1]
  have hVb : (fun q => mfderiv (𝓡 n) (𝓡 n) cb (u q) (V q)) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ f (ua q) (Va q)) := by
    filter_upwards [iJ] with q hq
    exact (kP5 a b hq.1 hq.2 (V q)).symm
  have hca : ca (u p) ∈ ca.target := ca.map_source ha
  have hcb : ca.symm (ca (u p)) ∈ cb.source := by
    simpa only [ca.left_inv ha] using hb
  have adx := kLt (P := P) g a b hca hcb hcu hV d
  change aco (aaZ (g.c7 cb.symm))
      (f ∘ ua) (fun q => fderiv ℝ f (ua q) (Va q)) d p =
      fderiv ℝ f (ua p)
        (aco (aaZ (g.c7 ca.symm)) ua Va d p)
    at adx
  have hvalue := kP5 a b ha hb
    ((mfderiv (𝓡 n) (𝓡 n) ca (u p)).inverse
      (aco (aaZ (g.c7 ca.symm)) ua Va d p))
  rw [(isInvertible_mfderiv_extChartAt ha).self_apply_inverse] at hvalue
  have heq : afs g u V d p =
      (mfderiv (𝓡 n) (𝓡 n) ca (u p)).inverse
        (aco (aaZ (g.c7 ca.symm)) ua Va d p) := by
    apply (isInvertible_mfderiv_extChartAt hb).injective
    change mfderiv (𝓡 n) (𝓡 n) cb (u p)
      ((mfderiv (𝓡 n) (𝓡 n) cb (u p)).inverse _) = _
    rw [(isInvertible_mfderiv_extChartAt hb).self_apply_inverse]
    change aco (aaZ (g.c7 cb.symm))
      (cb ∘ u) (fun q => mfderiv (𝓡 n) (𝓡 n) cb (u q) (V q)) d p = _
    rw [e98 _ _ hub, b4D _ _ hVb, adx]
    change fderiv ℝ ((extChartAt (𝓡 n) b) ∘ (extChartAt (𝓡 n) a).symm)
      (extChartAt (𝓡 n) a (u p)) _ = _
    exact hvalue
  rw [heq, (isInvertible_mfderiv_extChartAt ha).self_apply_inverse]
end Manifold
end PoincareMT.ah8
end
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
noncomputable def aJA
    (x : Qa ℝ (Fin n)) (i j : Fin n) : ℝ :=
  EuclideanSpace.proj j ((g.inner x).inverse (EuclideanSpace.proj i))
lemma kOK (i j : Fin n) :
    Qg ℝ ∞ (fun x ↦ g.aJA x i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hI := (g.akx x).contDiffAt_map_inverse.comp x
    (g.afL x)
  have h := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x
    (hI.clm_apply (contDiffAt_const (c := EuclideanSpace.proj (𝕜 := ℝ) i)))
  exact h
lemma hhW (x : Qa ℝ (Fin n)) (i j : Fin n) :
    g.aJA x i j = g.aJA x j i := by
  have h := g.symm x ((g.inner x).inverse (EuclideanSpace.proj i))
    ((g.inner x).inverse (EuclideanSpace.proj j))
  rw [(g.akx x).self_apply_inverse,
    (g.akx x).self_apply_inverse] at h
  exact h.symm
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
variable {E : Type*} [Qh E] [Qr ℝ E]
variable {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {x : E}
namespace cO1
variable (D : cO1 B U x)
private theorem sX0
    (hU : IsOpen U) (hB : Qc ℝ ∞ B U)
    (hinv : ∀ y ∈ U, (B y).IsInvertible)
    (hsymm : ∀ y ∈ U, ∀ u v, B y u v = B y v u)
    {v : E} (hv : v ∈ D.domain) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    B (D.trajectory v t).1 (D.trajectory v t).2 (D.trajectory v t).2 = B x v v := by
  have hd (s : ℝ) (hs : s ∈ Ioo (-2 : ℝ) 2) :
      Qf (fun r => B (D.trajectory v r).1
        (D.trajectory v r).2 (D.trajectory v r).2) 0 s := by
    have hm := D.faW hv hs
    exact gn1
      ((hB.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp))
      (hinv _ hm) (hsymm _ hm) (D.eJg hv hs).fst
      (D.eJg hv hs).snd
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-2 : ℝ) 2).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
  simpa only [D.gob hv] using hc
private theorem sX1
    {q u J : ℝ → E} {K : E} {t : ℝ}
    (hB : Qn ℝ B (q t)) (hinv : (B (q t)).IsInvertible)
    (hsymm : ∀ᶠ y in 𝓝 (q t), ∀ a b, B y a b = B y b a)
    (hq : Qf q (u t) t)
    (hu : Qf u (-ajp B (q t) (u t) (u t)) t)
    (hJ : Qf J K t) :
    Qf (fun s => B (q s) (u s) (J s))
      ((2⁻¹ : ℝ) * fderiv ℝ B (q t) (J t) (u t) (u t) + B (q t) (u t) K) t := by
  have hcomp := HasFDerivAt.comp_hasDerivAt (l := B) t hB.hasFDerivAt hq
  have o9 := (hcomp.clm_apply hu).clm_apply hJ
  apply o9.congr_deriv
  simp only [Function.comp_apply, add_apply, neg_apply, map_neg]
  have hD (a b c : E) : fderiv ℝ (fun y => B y a b) (q t) c =
      fderiv ℝ B (q t) c a b := by
    simpa using congrArg (fun L => L c)
      ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const a (q t))).clm_apply
        (hasFDerivAt_const b (q t))).fderiv
  have hf5 : fderiv ℝ B (q t) (u t) (J t) (u t) =
      fderiv ℝ B (q t) (u t) (u t) (J t) := by
    rw [← hD, ← hD]
    have heq : (fun y => B y (J t) (u t)) =ᶠ[𝓝 (q t)]
        (fun y => B y (u t) (J t)) :=
      hsymm.mono (fun _ h => h (J t) (u t))
    exact congrArg (fun L : E →L[ℝ] ℝ => L (u t)) heq.fderiv_eq
  have hK := congrArg (fun L : E →L[ℝ] ℝ => L (J t))
    (hinv.self_apply_inverse (asL (fderiv ℝ B (q t)) (u t) (u t)))
  change B (q t) (ajp B (q t) (u t) (u t)) (J t) = _ at hK
  simp only [asL, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul] at hK
  rw [hf5] at hK
  rw [hK]
  ring
private theorem sX2
    (hU : IsOpen U) (hB : Qc ℝ ∞ B U)
    (hinv : ∀ y ∈ U, (B y).IsInvertible)
    (hsymm : ∀ y ∈ U, ∀ u v, B y u v = B y v u)
    {v : E} (hv : v ∈ D.domain) (w : E)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    Qf (fun r => B (D.trajectory v r).1 (D.trajectory v r).2
      (aTj (D.goc hv w) r)) (B x v w) t := by
  let F := D.goc hv w
  let J := aTj F
  let K := fderiv ℝ (fun s => (F.phase (s, t)).2) 0 1
  have hF : Ql ℝ ∞ F.phase (0, t) :=
    F.smooth.contDiffAt (((D.jjt v w).prod isOpen_Ioo).mem_nhds
      ⟨D.hf6 hv w, ht⟩)
  have hs : Ql ℝ ∞ (fun s => F.phase (s, t)) 0 :=
    hF.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hqs : Qf (fun s => (F.phase (s, t)).1) (J t) 0 :=
    (hs.fst.differentiableAt (by simp)).hasDerivAt
  have hus : Qf (fun s => (F.phase (s, t)).2) K 0 :=
    (hs.snd.differentiableAt (by simp)).hasDerivAt
  have aIE : Qf J K t := by
    have hswap : Ql ℝ ∞ (fun p : ℝ × ℝ => (F.phase (p.2, p.1)).1) (t, 0) :=
      ContDiffAt.comp (f := fun p : ℝ × ℝ => (p.2, p.1))
        (g := fun p => (F.phase p).1) (t, 0) hF.fst
        (contDiffAt_snd.prodMk contDiffAt_fst)
    apply Poincare.Analysis.jju hswap
    filter_upwards [(D.jjt v w).mem_nhds
      (D.hf6 hv w)] with s hs
    exact (F.geodesic s hs t ht).fst
  have hm := D.faW hv ht
  have hBt : Qn ℝ B (D.trajectory v t).1 :=
    (hB.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)
  have sX3 : ∀ᶠ y in 𝓝 (D.trajectory v t).1, ∀ a b, B y a b = B y b a := by
    filter_upwards [hU.mem_nhds hm] with y hy
    exact hsymm y hy
  have hp := sX1
    (q := fun r => (D.trajectory v r).1) (u := fun r => (D.trajectory v r).2)
    hBt (hinv _ hm) sX3
    (D.eJg hv ht).fst (D.eJg hv ht).snd aIE
  apply hp.congr_deriv
  have hbase : F.phase (0, t) = D.trajectory v t := by
    simp [F, goc]
  have sX4 : DifferentiableAt ℝ B (F.phase (0, t)).1 := by rwa [hbase]
  have hcomp := HasFDerivAt.comp_hasDerivAt (l := B) 0 sX4.hasFDerivAt hqs
  have zQ := (hcomp.clm_apply hus).clm_apply hus
  have w8 : Qf (fun s : ℝ => v + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have oC := ((hasDerivAt_const (0 : ℝ) (B x)).clm_apply w8).clm_apply w8
  have heq : (fun s => B (F.phase (s, t)).1 (F.phase (s, t)).2 (F.phase (s, t)).2) =ᶠ[𝓝 0]
      (fun s : ℝ => B x (v + s • w) (v + s • w)) := by
    filter_upwards [(D.jjt v w).mem_nhds
      (D.hf6 hv w)] with s hs
    exact D.sX0 hU hB hinv hsymm hs ht
  have hval := zQ.unique (oC.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply, add_apply, zero_apply, zero_smul,
    add_zero, zero_add, hbase] at hval
  rw [hsymm _ hm K (D.trajectory v t).2] at hval
  have hx : x ∈ U := by
    have hm0 := D.faW hv (t := 0) (by norm_num)
    simpa [D.gob hv] using hm0
  rw [hsymm x hx w v] at hval
  dsimp [K] at hval ⊢
  linarith
private theorem sX5 {v : E} (hv : v ∈ D.domain) :
    fderiv ℝ D.exponential v v = (D.trajectory v 1).2 := by
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      D.exponential (s • v) = (D.trajectory v s).1 := by
    have h := congrArg Prod.fst (D.scaling (c := s)
      (by rw [abs_of_nonneg hs.1]; exact hs.2) hv D.agF)
    simpa only [exponential, endpoint, trajectory, jjv,
      smul_comm D.time⁻¹ s, mul_comm s D.time] using h
  have hd := (D.hf7.contDiffAt (D.cyL.mem_nhds hv)).differentiableAt
    (by simp)
  have w8 : Qf (fun s : ℝ => s • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hrad : Qf (fun s : ℝ => D.exponential (s • v))
      (fderiv ℝ D.exponential v v) 1 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 w8 (by simp)
  have htime : Qf (fun s => (D.trajectory v s).1) (D.trajectory v 1).2 1 :=
    (D.eJg hv (by norm_num)).fst
  have ars := htime.hasDerivWithinAt.congr heq (heq 1 (by norm_num))
  have huniq := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 1 (by norm_num)
  exact (hrad.hasDerivWithinAt.derivWithin huniq).symm.trans (ars.derivWithin huniq)
theorem sX6
    (hU : IsOpen U) (hB : Qc ℝ ∞ B U)
    (hinv : ∀ y ∈ U, (B y).IsInvertible)
    (hsymm : ∀ y ∈ U, ∀ u v, B y u v = B y v u)
    {v : E} (hv : v ∈ D.domain) (w : E) :
    B (D.exponential v) (fderiv ℝ D.exponential v v)
      (fderiv ℝ D.exponential v w) = B x v w := by
  let P := fun r => B (D.trajectory v r).1 (D.trajectory v r).2
    (aTj (D.goc hv w) r)
  have hd (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      Qf (fun r => P r - r * B x v w) 0 t := by
    convert! (D.sX2 hU hB hinv hsymm hv w ht).sub
      ((hasDerivAt_id t).mul_const (B x v w)) using 1
    simp
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-2 : ℝ) 2).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv)
    (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
    (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
  simp only [P, D.sX7 hv w, map_zero,
    D.sX8 hv w, D.fE5,
    ← D.sX5 hv, one_mul, zero_mul, sub_self] at hc
  exact sub_eq_zero.mp hc
end cO1
section Gauss
end Gauss
end PoincareMT.abq
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
theorem sX9
    (g : RiemannianMetric n M) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (closure (g.ball p R))) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let B := g.c7 c.symm
    ∃ L : E ≃L[ℝ] E, ∃ e : E → M,
      (∀ v w, B (c p) (L v) (L w) = inner ℝ v w) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧ e 0 = p ∧
      HasFDerivAt (fun v => c (e v)) L.toContinuousLinearMap 0 ∧
      ∀ v ∈ Metric.ball 0 R, ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
        g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧
        HasDerivAt (fun t => c (γ t)) (L v) 0 ∧ γ 1 = e v ∧
        (∀ t ∈ Ioo (-ε) (1 + ε),
          g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) = ‖v‖) ∧
        (∀ t ∈ Ioo (-ε) (1 + ε),
          g.edist p (γ t) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal |t|) := by
  dsimp only
  obtain ⟨L, hL⟩ := g.eJf p
  obtain ⟨f, hf, hf0, hfd, ow⟩ :=
    g.kOo p hR hcompact
  have hnorm (v : EuclideanSpace ℝ (Fin n)) :
      Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
        (extChartAt (𝓡 n) p p) (L v) (L v)) = ‖v‖ := by
    rw [hL, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have hmaps : MapsTo L (Metric.ball 0 R)
      {v | Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
        (extChartAt (𝓡 n) p p) v v) < R} := by
    intro v hv
    simpa only [mem_ofPred_eq, hnorm, Metric.mem_ball, dist_zero_right] using hv
  refine ⟨L, f ∘ L, hL, ?_, ?_, ?_, ?_⟩
  · exact hf.comp (contMDiff_iff_contDiff.mpr L.contDiff).contMDiffOn hmaps
  · simpa only [Function.comp_apply, map_zero] using hf0
  · have eoj : HasFDerivAt (fun v => extChartAt (𝓡 n) p (f v))
        (ContinuousLinearMap.id ℝ _) (L 0) := by
      simpa only [map_zero] using hfd
    have hd := eoj.comp 0 L.hasFDerivAt
    simpa only [map_zero, ContinuousLinearMap.id_comp, Function.comp_def] using hd
  · intro v hv
    obtain ⟨ε, hε, γ, hγ, hp, hd, j6, _⟩ := ow (L v) (hmaps hv)
    have hzero : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by
      constructor <;> linarith
    obtain ⟨C, hC⟩ := hγ.bxo (hzero.1.trans hzero.2)
    have hC0 := hC 0 hzero
    rw [hγ.bVJ hzero hp hd, hnorm] at hC0
    refine ⟨ε, hε, γ, hγ, hp, hd, j6, ?_, ?_⟩
    · intro t ht
      exact (hC t ht).trans hC0.symm
    · intro t ht
      simpa only [hnorm] using hγ.gmi hzero hp hd ht
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.atf
open aO.Dirichlet
variable {n : ℕ}
theorem s0P
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qg ℝ ∞ f)
    (hfc : Qi f) (v : Qa ℝ (Fin n)) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  have hd : Integrable (fun x => fderiv ℝ f x v) volume :=
    (((hf.fderiv_right (m := ∞) (by simp)).continuous).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ v)
  have aqU := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Qa ℝ (Fin n))))
    (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by
      simp only [fderiv_const_apply, zero_apply, zero_mul]
      exact integrable_zero _ _ _)
    (by simpa only [one_mul] using hd)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hfc)
    (fun x _ => differentiableAt_const (𝕜 := ℝ) (x := x) (1 : ℝ))
    (fun x _ => hf.differentiable (by simp) x)
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero]
    using aqU
variable {g : RiemannianMetric n (Qa ℝ (Fin n))}
def a7y (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  let B₀ : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  g.zR id x • (g.jd x).inverse.comp B₀
theorem s0Q (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qg ℝ ∞ f)
    (hfc : Qi f) (v : Qa ℝ (Fin n)) :
    (∫ x, g.inner x (D.gradient f x) (D.gradient (innerSL ℝ v) x) ∂g.e6) =
      ∫ x, fderiv ℝ f x
        ((a7y g x -
          ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) v) := by
  let E := Qa ℝ (Fin n)
  let e := OpenPartialHomeomorph.refl E
  let ρ := g.zR id
  let G : E → ℝ := fun x => g.inner x (D.gradient f x) (D.gradient (innerSL ℝ v) x)
  have hG : Qt G := (D.bBL
    (contMDiff_iff_contDiff.mpr hf)
    (contMDiff_iff_contDiff.mpr (innerSL ℝ v).contDiff)).continuous
  have hGc : Qi G := D.cXZ hfc _
  have hρ : Qt ρ := continuous_iff_continuousAt.mpr fun x =>
    (g.aFq contMDiffAt_id
      (by simpa using Function.injective_id)).1.continuousAt
  have hpull : azX e G = G := by
    funext x
    simp [azX, e]
    rfl
  have hint : (∫ x, G x ∂g.e6) = ∫ x, G x * ρ x := by
    simpa only [hpull, show (e : E → E) = id from rfl] using
      fFm (g := g) e contMDiffOn_id contMDiffOn_id hG
        (by simp [e])
  have hmf (F : E → ℝ) (x : E) : mvfderiv (𝓡 n) F x = fderiv ℝ F x := by
    ext u
    simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  have oR (x : E) : D.gradient (innerSL ℝ v) x =
      (g.jd x).inverse (innerSL ℝ v) := by
    unfold aO.gradient
    rw [hmf, ContinuousLinearMap.fderiv]
    rfl
  have hpoint (x : E) : G x * ρ x - fderiv ℝ f x v =
      fderiv ℝ f x ((a7y g x -
        ContinuousLinearMap.id ℝ E) v) := by
    dsimp only [G]
    rw [D.aha, hmf, oR]
    simp only [a7y, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      map_sub, map_smul, smul_eq_mul, ρ]
    change _ = g.zR id x *
      fderiv ℝ f x ((g.jd x).inverse (innerSL ℝ v)) - fderiv ℝ f x v
    exact congrArg (fun t : ℝ => t - fderiv ℝ f x v)
      (mul_comm (fderiv ℝ f x ((g.jd x).inverse (innerSL ℝ v)))
        (g.zR id x))
  have hGi : Integrable (fun x => G x * ρ x) volume :=
    (hG.mul hρ).integrable_of_hasCompactSupport hGc.mul_right
  have hdi : Integrable (fun x => fderiv ℝ f x v) volume :=
    (((hf.fderiv_right (m := ∞) (by simp)).continuous).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ v)
  change (∫ x, G x ∂g.e6) = _
  rw [hint, ← sub_zero (∫ x, G x * ρ x), ← s0P hf hfc v,
    ← integral_sub hGi hdi]
  exact integral_congr_ae (Eventually.of_forall hpoint)
theorem s0R (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qg ℝ ∞ f)
    (hfc : Qi f) (v : Qa ℝ (Fin n)) {ε : ℝ}
    (lZ : ∀ x ∈ tsupport f,
      ‖a7y g x -
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤ ε) :
    |∫ x, g.inner x (D.gradient f x) (D.gradient (innerSL ℝ v) x) ∂g.e6| ≤
      (ε * ‖v‖) * ∫ x, ‖fderiv ℝ f x‖ := by
  rw [s0Q D hf hfc v, ← Real.norm_eq_abs]
  have hdi : Integrable (fun x => ‖fderiv ℝ f x‖) volume :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuous.norm).integrable_of_hasCompactSupport
      (hfc.fderiv ℝ).norm
  have hbound (x : Qa ℝ (Fin n)) :
      ‖fderiv ℝ f x ((a7y g x -
          ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) v)‖ ≤
        (ε * ‖v‖) * ‖fderiv ℝ f x‖ := by
    by_cases hx : x ∈ tsupport f
    · calc
        _ ≤ ‖fderiv ℝ f x‖ * ‖(a7y g x -
            ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) v‖ :=
          (fderiv ℝ f x).le_opNorm _
        _ ≤ ‖fderiv ℝ f x‖ * (ε * ‖v‖) := by
          gcongr
          exact ((a7y g x -
            ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (lZ x hx) (norm_nonneg v))
        _ = _ := mul_comm _ _
    · have hz : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (tsupport_fderiv_subset ℝ ht))
      simp only [hz, zero_apply, norm_zero, mul_zero, le_refl]
  simpa only [integral_const_mul] using
    norm_integral_le_of_norm_le (hdi.const_mul (ε * ‖v‖)) (Eventually.of_forall hbound)
theorem s0S (D : aO g)
    {R a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε)
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ z : Qa ℝ (Fin n),
      a * ‖z‖ ^ 2 ≤ g.jd x z z ∧
        g.jd x z z ≤ b * ‖z‖ ^ 2)
    (lZ : ∀ x ∈ Metric.ball 0 R,
      ‖a7y g x -
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤ ε)
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qg ℝ ∞ f)
    (hfc : Qi f) (hfs : tsupport f ⊆ Metric.ball 0 R)
    (v : Qa ℝ (Fin n)) :
    |∫ x, g.inner x (D.gradient f x) (D.gradient (innerSL ℝ v) x) ∂g.e6| ≤
      (∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6) / 2 +
        (b / Real.sqrt (a ^ n)) * ε ^ 2 * ‖v‖ ^ 2 *
          volume.real (Metric.ball (0 : Qa ℝ (Fin n)) R) / 2 := by
  let E := Qa ℝ (Fin n)
  let ρ := g.zR id
  let G : E → ℝ := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  let B := b / Real.sqrt (a ^ n)
  let c := B * ε ^ 2 * ‖v‖ ^ 2 / 2
  have ha' : 0 < Real.sqrt (a ^ n) := Real.sqrt_pos.mpr (pow_pos ha n)
  have hB : 0 < B := div_pos hb ha'
  have hG : Qt G := (D.bBL
    (contMDiff_iff_contDiff.mpr hf) (contMDiff_iff_contDiff.mpr hf)).continuous
  have hGc : Qi G := D.cXZ hfc f
  have hGn (x : E) : 0 ≤ G x := by
    by_cases hz : D.gradient f x = 0
    · simp [G, hz]
    · exact (g.pos x _ hz).le
  have hρc : Qt ρ := continuous_iff_continuousAt.mpr fun x =>
    (g.aFq contMDiffAt_id
      (by simpa using Function.injective_id)).1.continuousAt
  have hGi : Integrable (fun x => G x * ρ x) volume :=
    (hG.mul hρc).integrable_of_hasCompactSupport hGc.mul_right
  have hint : (∫ x, G x ∂g.e6) = ∫ x, G x * ρ x := by
    let e := OpenPartialHomeomorph.refl E
    have hpull : azX e G = G := by
      funext x
      simp [azX, e]
      rfl
    simpa only [hpull, show (e : E → E) = id from rfl] using
      fFm (g := g) e contMDiffOn_id contMDiffOn_id hG
        (by simp [e])
  have hci : Integrable ((Metric.ball (0 : E) R).indicator (fun _ => c)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (C := c) measure_ball_ne_top)
  have hpoint (x : E) : (ε * ‖v‖) * ‖fderiv ℝ f x‖ ≤
      (G x * ρ x) / 2 + (Metric.ball (0 : E) R).indicator (fun _ => c) x := by
    by_cases hx : x ∈ Metric.ball 0 R
    · rw [Set.indicator_of_mem hx]
      have hdf := jjW D f x hb.le (fun z => (hell x hx z).2)
      have hd := (g.fDX x ha (hell x hx)).1
      change Real.sqrt (a ^ n) ≤ ρ x at hd
      change ‖fderiv ℝ f x‖ ^ 2 ≤ b * G x at hdf
      have hs : ‖fderiv ℝ f x‖ ^ 2 ≤ B * (G x * ρ x) := by
        dsimp only [B]
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ ha').mpr
        nlinarith [mul_le_mul_of_nonneg_left hdf ha'.le,
          mul_le_mul_of_nonneg_left hd (mul_nonneg hb.le (hGn x))]
      apply (mul_le_mul_iff_right₀ hB).mp
      dsimp only [c]
      nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - B * ε * ‖v‖)]
    · have hdf : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hfs (tsupport_fderiv_subset ℝ ht)))
      have hzero : G x = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hfs (D.jg1 f f ht)))
      simp only [hdf, hzero, norm_zero, mul_zero, zero_mul, zero_div,
        Set.indicator_of_notMem hx, add_zero, le_refl]
  have hi := integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (mul_nonneg hε (norm_nonneg v)) (norm_nonneg _))
    ((hGi.div_const 2).add hci) (Eventually.of_forall hpoint)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add (hGi.div_const 2) hci, integral_div,
    ← hint, integral_indicator_const _ measurableSet_ball, smul_eq_mul] at hi
  have hres := s0R D hf hfc v
    (fun x hx => lZ x (hfs hx))
  have hc : volume.real (Metric.ball (0 : E) R) * c =
      B * ε ^ 2 * ‖v‖ ^ 2 * volume.real (Metric.ball (0 : E) R) / 2 := by
    dsimp only [c]
    ring
  rw [hc] at hi
  exact hres.trans hi
theorem s0T (D : aO g)
    {R a b ε P : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε)
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ z : Qa ℝ (Fin n),
      a * ‖z‖ ^ 2 ≤ g.jd x z z ∧
        g.jd x z z ≤ b * ‖z‖ ^ 2)
    (lZ : ∀ x ∈ Metric.ball 0 R,
      ‖a7y g x -
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤ ε)
    (hP0 : 0 ≤ P) (hP : ckw D (Metric.ball 0 R) P)
    (q : aep D (Set.univ : Set (Qa ℝ (Fin n))))
    (v : Qa ℝ (Fin n))
    (hq : ∀ x ∈ Metric.ball 0 R, q x = inner ℝ v x) :
    aIA D (Metric.ball 0 R) (c8a D (Metric.ball 0 R) hP0 hP q.bSc)
        (c8a D (Metric.ball 0 R) hP0 hP q.bSc) ≤
      (b / Real.sqrt (a ^ n)) * ε ^ 2 * ‖v‖ ^ 2 *
        volume.real (Metric.ball (0 : Qa ℝ (Fin n)) R) := by
  let Ω : Set (Qa ℝ (Fin n)) := Metric.ball 0 R
  let c := (b / Real.sqrt (a ^ n)) * ε ^ 2 * ‖v‖ ^ 2 * volume.real Ω
  have hbound (u : aeI D Ω) :
      |aIA D Set.univ (q : aeI D Set.univ) (inclusion (subset_univ Ω) u)| ≤
        aIA D Ω u u / 2 + c / 2 := by
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      apply isClosed_le
      · fun_prop
      · fun_prop
    | ih f =>
      have heq : aIA D Set.univ (q : aeI D Set.univ)
          (inclusion (subset_univ Ω) (f : aeI D Ω)) =
          ∫ x, g.inner x (D.gradient f x) (D.gradient (innerSL ℝ v) x) ∂g.e6 := by
        rw [nZX, hh7]
        apply integral_congr_ae
        filter_upwards [] with x
        change g.inner x (D.gradient q x) (D.gradient f x) = _
        rw [g.symm x (D.gradient q x) (D.gradient f x)]
        by_cases hx : x ∈ Ω
        · have hloc : (q : Qa ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] innerSL ℝ v := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
            exact hq y hy
          have hg : D.gradient q x = D.gradient (innerSL ℝ v) x := by
            unfold aO.gradient
            rw [Poincare.aMc hloc]
          rw [hg]
        · have hz (k : Qa ℝ (Fin n) → ℝ) :
              g.inner x (D.gradient f x) (D.gradient k x) = 0 :=
            image_eq_zero_of_notMem_tsupport
              (f := fun y => g.inner y (D.gradient f y) (D.gradient k y))
              (fun ht => hx (f.support_subset (D.jg1 f k ht)))
          rw [hz, hz]
      rw [heq, hh7]
      exact s0S D ha hb hε hell lZ
        (contMDiff_iff_contDiff.mp f.smooth) f.hasCompactSupport f.support_subset v
  let w := c8a D Ω hP0 hP q.bSc
  have ho := nZY (subset_univ Ω) hP0 hP q w
  change aIA D Set.univ ((q : aeI D Set.univ) + inclusion (subset_univ Ω) w)
    (inclusion (subset_univ Ω) w) = 0 at ho
  simp only [map_add, add_apply, nZ0] at ho
  have mD : aIA D Set.univ (q : aeI D Set.univ)
      (inclusion (subset_univ Ω) w) = -aIA D Ω w w := by linarith
  have h := hbound w
  rw [mD, abs_neg, abs_of_nonneg (nZ1 w)] at h
  change aIA D Ω w w ≤ c
  linarith
theorem s0U [NeZero n] (D : aO g)
    {R a b ε : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε)
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ z : Qa ℝ (Fin n),
      a * ‖z‖ ^ 2 ≤ g.jd x z z ∧
        g.jd x z z ≤ b * ‖z‖ ^ 2)
    (lZ : ∀ x ∈ Metric.ball 0 R,
      ‖a7y g x -
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤ ε)
    (i : Fin n) :
    ∃ w : aeI D (Metric.ball 0 (R / 2)),
      (∀ f : aep D (Metric.ball 0 (R / 2)),
        (∫ x, (x i + (toL2 D (Metric.ball 0 (R / 2)) w) x) *
          D.laplacian f x ∂g.e6) = 0) ∧
      aIA D (Metric.ball 0 (R / 2)) w w ≤
        (b / Real.sqrt (a ^ n)) * ε ^ 2 *
          volume.real (Metric.ball (0 : Qa ℝ (Fin n)) (R / 2)) ∧
      ‖w‖ ^ 2 ≤ (Real.sqrt (b ^ n) * R ^ 2 * b / Real.sqrt (a ^ n) + 1) *
        ((b / Real.sqrt (a ^ n)) * ε ^ 2 *
          volume.real (Metric.ball (0 : Qa ℝ (Fin n)) (R / 2))) := by
  obtain ⟨q, _, _, hq⟩ := s0t (n := n) hR
  obtain ⟨c8b, hqc, _, hqeq, _, _⟩ := hq i
  have crt : 0 < R / 2 := by positivity
  have ahJ : Metric.ball (0 : Qa ℝ (Fin n)) (R / 2) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  let P := Real.sqrt (b ^ n) * R ^ 2 * b / Real.sqrt (a ^ n)
  have hP0 : 0 ≤ P := by dsimp only [P]; positivity
  have hP : ckw D (Metric.ball 0 (R / 2)) P := by
    have ckE : 2 * (R / 2) = R := by ring
    simpa only [ckE] using
      nT3 D crt ha hb.le (fun x hx => hell x (ahJ hx))
  let hh9 : aep D (Set.univ : Set (Qa ℝ (Fin n))) :=
    ⟨q i, contMDiff_iff_contDiff.mpr c8b, hqc, subset_univ _⟩
  let w := c8a D (Metric.ball 0 (R / 2)) hP0 hP hh9.bSc
  have s0V : ∀ x ∈ Metric.ball 0 (R / 2),
      hh9 x = inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) x := by
    intro x hx
    change q i x = _
    rw [hqeq x hx]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have zQ := s0T D ha hb hε
    (fun x hx => hell x (ahJ hx)) (fun x hx => lZ x (ahJ hx)) hP0 hP
    hh9 (EuclideanSpace.basisFun (Fin n) ℝ i) s0V
  simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one] at zQ
  have aaj : ∀ f : aep D (Metric.ball 0 (R / 2)),
      (∫ x, (q i x + (toL2 D (Metric.ball 0 (R / 2)) w) x) *
        D.laplacian f x ∂g.e6) = 0 :=
    (nZT hh9 w).mp
      (jjX hP0 hP hh9)
  refine ⟨w, ?_, zQ, ?_⟩
  · intro f
    calc
      _ = ∫ x, (q i x + (toL2 D (Metric.ball 0 (R / 2)) w) x) *
          D.laplacian f x ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x ∈ Metric.ball 0 (R / 2)
        · rw [hqeq x hx]
        · have hz := D.dML
            (f := (f : Qa ℝ (Fin n) → ℝ))
            (fun ht => hx (f.support_subset ht))
          simp only [hz, mul_zero]
      _ = 0 := aaj f
  · exact (kLC hP w).trans
      (mul_le_mul_of_nonneg_left zQ (by positivity))
end PoincareMT.atf
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Matrix Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ}
def a7y
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  g.zR id x • (g.jd x).inverse.comp (innerSL ℝ)
theorem hlE
    (g : RiemannianMetric n (Qa ℝ (Fin n))) :
    Qg ℝ ∞ g.a7y := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hginv : (g.jd x).IsInvertible := by
    convert! g.akx x
  have hρ := (g.aFq (x := x) contMDiffAt_id
    (by simpa using Function.injective_id)).1
  exact hρ.smul ((hginv.contDiffAt_map_inverse.comp x
    (g.afL x)).clm_comp contDiffAt_const)
end PoincareMT.RiemannianMetric
namespace PoincareMT.atf
theorem s31 {n : ℕ} :
    let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
      ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (x : EuclideanSpace ℝ (Fin n)),
        ‖g.jd x - B₀‖ < δ →
        ‖fderiv ℝ g.a7y x‖ ≤
          L * ‖fderiv ℝ g.jd x‖ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let V := E →L[ℝ] E →L[ℝ] ℝ
  let B₀ : V := innerSL ℝ
  let d : V → ℝ := fun B =>
    Matrix.det (fun i j : Fin n => B (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j))
  let ρ : V → ℝ := fun B => Real.sqrt (d B)
  let A : V → E →L[ℝ] E := fun B => ρ B • B.inverse.comp B₀
  have hd₀ : d B₀ = 1 := by
    have hm : (fun i j : Fin n => B₀ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      change inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) = _
      exact (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite i j
    dsimp only [d]
    rw [hm, Matrix.det_one]
  have hd : ContDiffAt ℝ ∞ d B₀ := by
    have heq : d = fun B : V =>
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∏ i, B (EuclideanSpace.basisFun (Fin n) ℝ (σ i))
            (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      funext B
      simp [d, Matrix.det_apply, Units.smul_def]
    rw [heq]
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    apply contDiffAt_prod
    intro i _
    fun_prop
  have hB : B₀.IsInvertible := by
    refine ⟨(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl
  have hA : ContDiffAt ℝ ∞ A B₀ :=
    (hd.sqrt (by rw [hd₀]; norm_num)).smul
      ((hB.contDiffAt_map_inverse (n := ∞)).clm_comp contDiffAt_const)
  have hbound : ∀ᶠ B in 𝓝 B₀,
      ‖fderiv ℝ A B‖ < ‖fderiv ℝ A B₀‖ + 1 :=
    (hA.continuousAt_fderiv (by simp)).norm.eventually
      (gt_mem_nhds (by linarith))
  have hdiff : ∀ᶠ B in 𝓝 B₀, ContDiffAt ℝ 1 A B :=
    (hA.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨δ, hδ, cO8⟩ := Metric.eventually_nhds_iff.mp (hbound.and hdiff)
  refine ⟨δ, ‖fderiv ℝ A B₀‖ + 1, hδ, by positivity, fun g x hx => ?_⟩
  have iJ := cO8 (y := g.jd x)
    (by simpa only [E, V, B₀, dist_eq_norm] using hx)
  have hρg (y : E) : ρ (g.jd y) = g.zR id y := by
    unfold ρ d RiemannianMetric.zR
    apply congrArg Real.sqrt
    apply congrArg Matrix.det
    ext i j
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, Matrix.of_apply]
    rfl
  have heq : g.a7y = A ∘ g.jd := by
    funext y
    simp only [Function.comp_apply, A, hρg, RiemannianMetric.a7y, B₀]
  rw [heq, fderiv_comp x ((iJ.2).differentiableAt (by norm_num))
    ((g.afL x).differentiableAt (by simp))]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right iJ.1.le (norm_nonneg _))
end PoincareMT.atf
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.atf
variable {E : Type*} [Qh E] [Qr ℝ E]
  [FiniteDimensional ℝ E]
theorem s4G
    {β : ℝ} (hβ : 0 ≤ β) (eJA : β ≤ 1 / 2)
    (F : Qo E E) (hF : Qc ℝ ∞ F F.source)
    {x : E} (hx : x ∈ F.target)
    (lZ : ‖fderiv ℝ F (F.symm x) - ContinuousLinearMap.id ℝ E‖ ≤ β) :
    ‖fderiv ℝ F.symm x‖ ≤ 2 ∧
      ‖fderiv ℝ F.symm x - ContinuousLinearMap.id ℝ E‖ ≤ 2 * β := by
  have hdiff := (hF.contDiffAt (F.open_source.mem_nhds (F.map_target hx))).differentiableAt
    (by simp)
  obtain ⟨A, hA⟩ := kOZ (lZ.trans eJA)
  have hderiv : HasFDerivAt F (A : E →L[ℝ] E) (F.symm x) := by
    simpa only [hA] using hdiff.hasFDerivAt
  have n1F : ‖(A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ β := by
    rw [hA]
    exact lZ
  have hnorm (v : E) : ‖A.symm v‖ ≤ 2 * ‖v‖ := by
    have h := (nZW
      (n1F.trans eJA) (A.symm v)).1
    simp only [ContinuousLinearEquiv.coe_coe, A.apply_symm_apply] at h
    linarith
  have yJ (v : E) : ‖A.symm v - v‖ ≤ (2 * β) * ‖v‖ := by
    calc
      _ = ‖((A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (A.symm v)‖ := by
        simp only [sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearEquiv.coe_coe, A.apply_symm_apply, norm_sub_rev]
      _ ≤ ‖(A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ * ‖A.symm v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ β * (2 * ‖v‖) := mul_le_mul n1F (hnorm v) (norm_nonneg _) hβ
      _ = (2 * β) * ‖v‖ := by ring
  rw [(F.hasFDerivAt_symm hx hderiv).fderiv]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    exact hnorm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    simpa only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe] using yJ v
end PoincareMT.atf
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ}
theorem s4H
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (eJA : β ≤ 1 / 2)
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (F : Qo (Qa ℝ (Fin n)) (Qa ℝ (Fin n)))
    (hF : Qc ℝ ∞ F F.source)
    {x : Qa ℝ (Fin n)} (hx : x ∈ F.target)
    (d7 : ∀ v : Qa ℝ (Fin n),
      |g.jd (F.symm x) v v - ‖v‖ ^ 2| ≤ α * ‖v‖ ^ 2)
    (lZ : ‖fderiv ℝ F (F.symm x) -
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤ β)
    (v : Qa ℝ (Fin n)) :
    |g.c7 F.symm x v v - ‖v‖ ^ 2| ≤ (4 * α + 6 * β) * ‖v‖ ^ 2 := by
  let A := fderiv ℝ F.symm x
  obtain ⟨bBT, s4I⟩ :=
    atf.s4G hβ eJA F hF hx lZ
  have hAv : ‖A v‖ ≤ 2 * ‖v‖ :=
    (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right bBT (norm_nonneg v))
  have s4J : ‖A v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg (A v))
      (by positivity : 0 ≤ 2 * ‖v‖)).mpr hAv
    nlinarith only [h]
  have s4K : ‖A v - v‖ ≤ (2 * β) * ‖v‖ := by
    exact ((A - ContinuousLinearMap.id ℝ _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right s4I (norm_nonneg v))
  have kPM : |‖A v‖ ^ 2 - ‖v‖ ^ 2| ≤ (6 * β) * ‖v‖ ^ 2 := by
    have hsub := (abs_norm_sub_norm_le (A v) v).trans s4K
    have hsum : ‖A v‖ + ‖v‖ ≤ 3 * ‖v‖ := by linarith
    rw [show ‖A v‖ ^ 2 - ‖v‖ ^ 2 = (‖A v‖ - ‖v‖) * (‖A v‖ + ‖v‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ ((2 * β) * ‖v‖) * (3 * ‖v‖) :=
        mul_le_mul hsub hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (6 * β) * ‖v‖ ^ 2 := by ring
  have hval : g.c7 F.symm x v v =
      g.jd (F.symm x) (A v) (A v) := by
    change g.inner _ (mfderiv _ _ _ _ _) (mfderiv _ _ _ _ _) = _
    rw [mfderiv_eq_fderiv]
    rfl
  calc
    _ = |(g.jd (F.symm x) (A v) (A v) - ‖A v‖ ^ 2) +
        (‖A v‖ ^ 2 - ‖v‖ ^ 2)| := by rw [hval]; congr 1; ring
    _ ≤ |g.jd (F.symm x) (A v) (A v) - ‖A v‖ ^ 2| +
        |‖A v‖ ^ 2 - ‖v‖ ^ 2| := by
      simpa only [Real.norm_eq_abs] using norm_add_le
        (g.jd (F.symm x) (A v) (A v) - ‖A v‖ ^ 2)
        (‖A v‖ ^ 2 - ‖v‖ ^ 2)
    _ ≤ α * ‖A v‖ ^ 2 + (6 * β) * ‖v‖ ^ 2 := add_le_add (d7 (A v)) kPM
    _ ≤ α * (4 * ‖v‖ ^ 2) + (6 * β) * ‖v‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left s4J hα) le_rfl
    _ = (4 * α + 6 * β) * ‖v‖ ^ 2 := by ring
theorem s4F
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (eJA : β ≤ 1 / 2)
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hF : ContDiffOn ℝ ∞ F F.source)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ F.target)
    (d7 : ∀ v : EuclideanSpace ℝ (Fin n),
      |g.jd (F.symm x) v v - ‖v‖ ^ 2| ≤ α * ‖v‖ ^ 2)
    (lZ : ‖fderiv ℝ F (F.symm x) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ β) :
    let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    ‖g.c7 F.symm x - B₀‖ ≤ 4 * α + 6 * β := by
  dsimp only
  apply atf.cyO _ (by positivity)
  · intro u v
    change g.inner _ (mfderiv _ _ _ _ u) (mfderiv _ _ _ _ v) - inner ℝ u v =
      g.inner _ (mfderiv _ _ _ _ v) (mfderiv _ _ _ _ u) - inner ℝ v u
    rw [g.symm, real_inner_comm]
  · intro v
    change |g.c7 F.symm x v v - inner ℝ v v| ≤ _
    rw [real_inner_self_eq_norm_sq]
    exact s4H hα hβ eJA g F hF hx d7 lZ v
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal
namespace PoincareMT.atf
open aO.Dirichlet
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem n0c
    {S : Set (Qa ℝ (Fin n))} (hS : Qm S)
    {a b : ℝ} (ha : 0 < a)
    (hell : ∀ x ∈ S, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
        g.jd x v v ≤ b * ‖v‖ ^ 2)
    {V : Qa ℝ (Fin n) → ℝ} (hV : Qt V) :
    (∫ x in S, V x ^ 2 ∂g.e6) ≤ Real.sqrt (b ^ n) * ∫ x in S, V x ^ 2 := by
  let E := Qa ℝ (Fin n)
  let e := OpenPartialHomeomorph.refl E
  have heq : (e : E → E) = id := rfl
  have himage : e '' S = S := by simp only [heq, image_id]
  have hint := g8C (g := g) e
    contMDiffOn_id contMDiffOn_id hS (by simp [e]) (hV.pow 2).measurable
  rw [himage] at hint
  simp only [heq, id_eq] at hint
  change (∫ x in S, V x ^ 2 ∂g.e6) =
    ∫ x in S, V x ^ 2 * g.zR id x at hint
  rw [hint, ← integral_const_mul]
  have hρ : Qt (g.zR id) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (g.aFq contMDiffAt_id
      (by simpa using Function.injective_id)).1.continuousAt
  apply setIntegral_mono_on
    (((hV.pow 2).mul hρ).continuousOn.integrableOn_compact hS)
    ((continuous_const.mul (hV.pow 2)).continuousOn.integrableOn_compact hS) hS.measurableSet
  intro x hx
  change V x ^ 2 * g.zR id x ≤ Real.sqrt (b ^ n) * V x ^ 2
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (g.fDX x ha (hell x hx)).2 (sq_nonneg (V x))
theorem s1u {η V : Qa ℝ (Fin n) → ℝ}
    {S : Set (Qa ℝ (Fin n))} (hS : MeasurableSet S)
    (hone : ∀ x ∈ S, η x = 1) (q : ℝ≥0∞) :
    eLpNorm V q (volume.restrict S) ≤ eLpNorm (fun x => η x * V x) q volume := by
  have heq : V =ᵐ[volume.restrict S] fun x => η x * V x := by
    filter_upwards [ae_restrict_mem hS] with x hx
    simp [hone x hx]
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self
end PoincareMT.atf
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.atf
open aO.Dirichlet
theorem s1K
    {n : ℕ} {R a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (hell : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
        g.jd x v v ≤ b * ‖v‖ ^ 2)
    {Ω K S : Set (Qa ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩR : Ω ⊆ Metric.ball 0 R)
    (hK : Qm K) (hΩK : Ω ⊆ K) (hS : Qm S) (hSΩ : S ⊆ Ω)
    (u : aeI D Ω) {U : Qa ℝ (Fin n) → ℝ}
    (hUs : Qc ℝ ∞ U Ω)
    (hU : U =ᵐ[g.e6.restrict Ω] (toL2 D Ω u : Qa ℝ (Fin n) → ℝ)) :
    (∫ x in S, ‖fderiv ℝ U x‖ ^ 2) ≤
      (n : ℝ) * (b / Real.sqrt (a ^ n)) * ‖u‖ ^ 2 := by
  let e := OpenPartialHomeomorph.refl (Qa ℝ (Fin n))
  let P : Fin n → Lp ℝ 2 (volume.restrict Ω) := fun i =>
    bR4 e contMDiffOn_id contMDiffOn_id hK (by simp [e]) hΩK
      (EuclideanSpace.single i 1) u
  have hderiv (i : Fin n) : (P i : Qa ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict Ω] fun x => fderiv ℝ U x (EuclideanSpace.single i 1) :=
    n0o hK hΩK hΩ subset_rfl u hUs hU i
  have jU (i : Fin n) :
      (∫ x in S, (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2) ≤
        (b / Real.sqrt (a ^ n)) * ‖u‖ ^ 2 := by
    have hp : (∫ x in Ω, (P i x) ^ 2) = ‖P i‖ ^ 2 := by
      simpa only [Lp.toLp_coeFn] using
        (Poincare.Analysis.Sobolev.jg4 (Lp.memLp (P i))).symm
    have cQ := (hderiv i).filter_mono
      (ae_mono (Measure.restrict_mono hSΩ (le_refl volume)))
    calc
      _ = ∫ x in S, (P i x) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [cQ] with x hx
        exact congrArg (fun t : ℝ => t ^ 2) hx.symm
      _ ≤ ∫ x in Ω, (P i x) ^ 2 :=
        setIntegral_mono_set (Lp.memLp (P i)).integrable_sq
          (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hSΩ)
      _ = ‖P i‖ ^ 2 := hp
      _ ≤ _ := by
        simpa only [PiLp.norm_single, norm_one, one_pow, mul_one] using
          s1L ha hb D hell hΩR hK hΩK
            (EuclideanSpace.single i 1) u
  have hpoint (x : Qa ℝ (Fin n)) : ‖fderiv ℝ U x‖ ^ 2 =
      ∑ i, (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2 := by
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).norm_dual (fderiv ℝ U x)
  have hi (i : Fin n) : IntegrableOn
      (fun x => (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2) S :=
    ((((hUs.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply
      continuousOn_const).pow 2).mono hSΩ).integrableOn_compact hS
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ ∑ _i : Fin n, (b / Real.sqrt (a ^ n)) * ‖u‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => jU i
    _ = _ := by simp [mul_assoc]
end PoincareMT.atf
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
universe u
namespace PoincareMT.aO
private theorem s41 {p : ℝ} (hp : 1 ≤ p)
    (h w e y z a : ℝ) :
    2 * h * w * e * y + a * (2 * h * w * e + (2 * p - 2) * h ^ 2 * z + h ^ 2 * y) ≤
      h ^ 2 * y ^ 2 / 2 + (p - 1) * h ^ 2 * z ^ 2 +
        5 * w ^ 2 * e ^ 2 + (p + 1) * h ^ 2 * a ^ 2 := by
  nlinarith only [sq_nonneg (h * y / 2 - 2 * w * e),
    sq_nonneg (h * y / 2 - h * a), sq_nonneg (w * e - h * a),
    mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (h * (z - a)))]
private theorem s42 {w : ℝ} (hw : 0 < w) (p : ℝ) :
    w ^ (2 * p - 2) * w ^ 2 = (w ^ p) ^ 2 := by
  rw [← Real.rpow_mul_natCast hw.le p 2, ← Real.rpow_two, ← Real.rpow_add hw]
  congr 1
  ring
private theorem s43 {E : Type*} [Qh E]
    [Qx ℝ E] (u v : E) :
    |inner ℝ u v| ≤ Real.sqrt (inner ℝ u u) * Real.sqrt (inner ℝ v v) := by
  rw [← norm_eq_sqrt_real_inner, ← norm_eq_sqrt_real_inner]
  exact abs_real_inner_le_norm u v
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem n1P (x : M) (v : Qd (𝓡 n) x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
theorem s3z (D : aO g)
    {T : r6 n M 2} (hT : vX T)
    (F : r6 n M 3)
    {η : M → ℝ} (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p) (x : M) :
    let w := fun y => Real.sqrt (g.aHk T T y + ε)
    let Z : r6 n M 2 :=
      fun y v => (η y ^ 2 * w y ^ (2 * p - 2)) * T y v
    (p - 1 / 2) * (η x ^ 2 * w x ^ (2 * p - 2) *
      g.inner x (D.gradient w x) (D.gradient w x)) ≤
      g.aZr (D.j7 T) (D.j7 Z) x -
      g.aZr F (D.j7 Z) x +
      5 * ((w x ^ p) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)) +
      (p + 1) * (η x ^ 2 * w x ^ (2 * p - 2) * g.aZr F F x) := by
  let w := fun y => Real.sqrt (g.aHk T T y + ε)
  let Z : r6 n M 2 :=
    fun y v => (η y ^ 2 * w y ^ (2 * p - 2)) * T y v
  let b := g.orthonormalBasis x
  let A := g.aZr (D.j7 T) (D.j7 T) x
  let B := g.aZr F F x
  let W := g.inner x (D.gradient w x) (D.gradient w x)
  let E := g.inner x (D.gradient η x) (D.gradient η x)
  let y := Real.sqrt A
  let a := Real.sqrt B
  let z := Real.sqrt W
  let e := Real.sqrt E
  let s := w x ^ (2 * p - 2)
  let t := w x ^ (2 * p - 3)
  let C := g.aZr F (D.j7 T) x
  let Tη := ∑ i, mvfderiv (𝓡 n) η x (b i) * g.b9q F T x ![b i]
  let Tw := ∑ i, mvfderiv (𝓡 n) w x (b i) * g.b9q F T x ![b i]
  let SF := g.aZr F (D.j7 Z) x
  let ST := g.aZr (D.j7 T) (D.j7 Z) x
  have ar3 : 0 < w x := goJ (g := g) T hε x
  have hw2 : w x ^ 2 = g.aHk T T x + ε :=
    Real.sq_sqrt (Real.sqrt_pos.mp ar3).le
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hW : 0 ≤ W := n1P x _
  have hE : 0 ≤ E := n1P x _
  have hy2 : y ^ 2 = A := Real.sq_sqrt hA
  have ha2 : a ^ 2 = B := Real.sq_sqrt hB
  have hz2 : z ^ 2 = W := Real.sq_sqrt hW
  have he2 : e ^ 2 = E := Real.sq_sqrt hE
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.rpow_nonneg ar3.le _
  have ht : 0 ≤ t := Real.rpow_nonneg ar3.le _
  have hq : 0 ≤ 2 * p - 2 := by linarith
  have hWA : W ≤ A := D.s4P hT hε x
  have hzy : z ≤ y := Real.sqrt_le_sqrt hWA
  have htw : t * w x = s := by
    dsimp [t, s]
    rw [← Real.rpow_add_one ar3.ne']
    congr 1
    ring
  have hsw : w x ^ (2 * p - 1) = s * w x := by
    dsimp [s]
    rw [← Real.rpow_add_one ar3.ne']
    congr 1
    ring
  have hsp : s * w x ^ 2 = (w x ^ p) ^ 2 := s42 ar3 p
  have cO6 : Real.sqrt (g.aHk T T x) ≤ w x := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨ar3.le, by linarith⟩
  have hC : |C| ≤ a * y := g.s4W F (D.j7 T) x
  have hTη : |Tη| ≤ e * a * w x :=
    (D.n1L η F T x).trans
      (mul_le_mul_of_nonneg_left cO6 (mul_nonneg he ha))
  have hTw : |Tw| ≤ z * a * w x :=
    (D.n1L w F T x).trans
      (mul_le_mul_of_nonneg_left cO6 (mul_nonneg hz ha))
  have mD : |g.inner x (D.gradient η x) (D.gradient w x)| ≤ e * y := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact (s43 (D.gradient η x) (D.gradient w x)).trans
      (mul_le_mul_of_nonneg_left hzy he)
  have hSF : SF = η x ^ 2 * s * C + 2 * η x * s * Tη +
      (2 * p - 2) * η x ^ 2 * t * Tw :=
    D.s4Y F hT hη hε p x
  have n1Q : |SF| ≤ s *
      (|η x| ^ 2 * a * y + 2 * |η x| * w x * e * a +
        (2 * p - 2) * |η x| ^ 2 * z * a) := by
    rw [hSF]
    calc
      _ ≤ |η x ^ 2 * s * C| + |2 * η x * s * Tη| +
          |(2 * p - 2) * η x ^ 2 * t * Tw| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = η x ^ 2 * s * |C| + 2 * |η x| * s * |Tη| +
          (2 * p - 2) * η x ^ 2 * t * |Tw| := by
        simp only [abs_mul, abs_of_nonneg (sq_nonneg (η x)), abs_of_nonneg hs,
          abs_of_nonneg ht, abs_of_nonneg hq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ η x ^ 2 * s * (a * y) + 2 * |η x| * s * (e * a * w x) +
          (2 * p - 2) * η x ^ 2 * t * (z * a * w x) := by gcongr
      _ = η x ^ 2 * s * (a * y) + 2 * |η x| * s * (e * a * w x) +
          (2 * p - 2) * η x ^ 2 * (t * w x) * (z * a) := by ring
      _ = _ := by rw [htw, sq_abs]; ring
  have kPf : |2 * η x * w x ^ (2 * p - 1) *
      g.inner x (D.gradient η x) (D.gradient w x)| ≤
      s * (2 * |η x| * w x * e * y) := by
    rw [hsw]
    simp only [abs_mul, abs_of_nonneg hs, abs_of_pos ar3,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * |η x| * (s * w x) * (e * y) := by gcongr
      _ = _ := by ring
  have hST := D.s4Z hT hη hε p x
  change ST = η x ^ 2 * s * A + (2 * p - 2) * η x ^ 2 * s * W +
    2 * η x * w x ^ (2 * p - 1) * g.inner x (D.gradient η x) (D.gradient w x) at hST
  have b9n := mul_le_mul_of_nonneg_left
    (s41 hp |η x| (w x) e y z a) hs
  rw [sq_abs, hy2, hz2, he2, ha2] at b9n
  rw [sq_abs] at n1Q
  have s44 := le_abs_self SF
  have fCU := neg_le_abs (2 * η x * w x ^ (2 * p - 1) *
    g.inner x (D.gradient η x) (D.gradient w x))
  have aqO := mul_le_mul_of_nonneg_left hWA (mul_nonneg (sq_nonneg (η x)) hs)
  change (p - 1 / 2) * (η x ^ 2 * s * W) ≤ ST - SF +
    5 * ((w x ^ p) ^ 2 * E) + (p + 1) * (η x ^ 2 * s * B)
  nlinarith only [hST, b9n, n1Q, kPf, s44, fCU,
    aqO, congrArg (fun q : ℝ => q * E) hsp]
end PoincareMT.aO
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
namespace PoincareMT.aO
private theorem s1x {E : Type*} [Qh E]
    [Qx ℝ E] (u v : E) :
    |inner ℝ u v| ≤ Real.sqrt (inner ℝ u u) * Real.sqrt (inner ℝ v v) := by
  rw [← norm_eq_sqrt_real_inner, ← norm_eq_sqrt_real_inner]
  exact abs_real_inner_le_norm u v
private theorem s1y {ι E : Type*} [Fintype ι]
    [Qh E] [Qx ℝ E] (A B : ι → E) :
    |∑ i, inner ℝ (A i) (B i)| ≤
      Real.sqrt (∑ i, inner ℝ (A i) (A i)) *
        Real.sqrt (∑ i, inner ℝ (B i) (B i)) := by
  simp_rw [real_inner_self_eq_norm_sq]
  calc
    _ ≤ ∑ i, |inner ℝ (A i) (B i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖A i‖ * ‖B i‖ := Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
private theorem n0h {ι E : Type*} [Fintype ι]
    [Qh E] [Qx ℝ E] (c : ι → ℝ) (A : ι → E) (v : E) :
    |∑ i, c i * inner ℝ (A i) v| ≤
      Real.sqrt (∑ i, c i ^ 2) * Real.sqrt (∑ i, inner ℝ (A i) (A i)) *
        Real.sqrt (inner ℝ v v) := by
  simp_rw [real_inner_self_eq_norm_sq]
  rw [Real.sqrt_sq (norm_nonneg v)]
  calc
    _ ≤ ∑ i, |c i * inner ℝ (A i) v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * (‖A i‖ * ‖v‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _ = (∑ i, |c i| * ‖A i‖) * ‖v‖ := by
      simp only [Finset.sum_mul, mul_assoc]
    _ ≤ (Real.sqrt (∑ i, |c i| ^ 2) * Real.sqrt (∑ i, ‖A i‖ ^ 2)) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _)
        (norm_nonneg _)
    _ = _ := by simp only [sq_abs]
private theorem s1z {p : ℝ} (hp : 1 ≤ p)
    (h w e y z a : ℝ) :
    2 * h * w * e * y + a * (2 * h * w * e + (2 * p - 2) * h ^ 2 * z + h ^ 2 * y) ≤
      h ^ 2 * y ^ 2 / 2 + (p - 1) * h ^ 2 * z ^ 2 +
        5 * w ^ 2 * e ^ 2 + (p + 1) * h ^ 2 * a ^ 2 := by
  nlinarith only [sq_nonneg (h * y / 2 - 2 * w * e),
    sq_nonneg (h * y / 2 - h * a), sq_nonneg (w * e - h * a),
    mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (h * (z - a)))]
private theorem kPe {w : ℝ} (hw : 0 < w) (p : ℝ) :
    w ^ (2 * p - 2) * w ^ 2 = (w ^ p) ^ 2 := by
  rw [← Real.rpow_mul_natCast hw.le p 2, ← Real.rpow_two,
    ← Real.rpow_add hw]
  congr 1
  ring
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem eJr (x : Qa ℝ (Fin n))
    (v : Qd (𝓡 n) x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
theorem s1A (D : aO g)
    {V X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ ∞ V) (hη : ContDiff ℝ ∞ η)
    {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin n)) :
    let w := fun y => Real.sqrt (g.inner y (V y) (V y) + ε)
    let Z := fun y => (η y ^ 2 * w y ^ (2 * p - 2)) • V y
    (p - 1 / 2) * (η x ^ 2 * w x ^ (2 * p - 2) *
      g.inner x (D.gradient w x) (D.gradient w x)) ≤
      (∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
        (D.connection Z x (g.orthonormalBasis x i))) +
      (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
        (D.connection Z x (g.orthonormalBasis x i))) +
      5 * ((w x ^ p) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)) +
      (p + 1) * (η x ^ 2 * w x ^ (2 * p - 2) *
        ∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
          (D.connection X x (g.orthonormalBasis x i))) := by
  let w := fun y => Real.sqrt (g.inner y (V y) (V y) + ε)
  let Z := fun y => (η y ^ 2 * w y ^ (2 * p - 2)) • V y
  let b := g.orthonormalBasis x
  let A := ∑ i, g.inner x (D.connection V x (b i)) (D.connection V x (b i))
  let B := ∑ i, g.inner x (D.connection X x (b i)) (D.connection X x (b i))
  let W := g.inner x (D.gradient w x) (D.gradient w x)
  let E := g.inner x (D.gradient η x) (D.gradient η x)
  let y := Real.sqrt A
  let a := Real.sqrt B
  let z := Real.sqrt W
  let e := Real.sqrt E
  let s := w x ^ (2 * p - 2)
  let t := w x ^ (2 * p - 3)
  let C := ∑ i, g.inner x (D.connection X x (b i)) (D.connection V x (b i))
  let Tη := ∑ i, mvfderiv (𝓡 n) η x (b i) * g.inner x (D.connection X x (b i)) (V x)
  let Tw := ∑ i, mvfderiv (𝓡 n) w x (b i) * g.inner x (D.connection X x (b i)) (V x)
  let SX := ∑ i, g.inner x (D.connection X x (b i)) (D.connection Z x (b i))
  let SV := ∑ i, g.inner x (D.connection V x (b i)) (D.connection Z x (b i))
  have hVs := contMDiff_vectorSpace_iff_contDiff.mpr hV
  have hηs := contMDiff_iff_contDiff.mpr hη
  have ar3 : 0 < w x := goy (g := g) V hε x
  have hw2 : w x ^ 2 = g.inner x (V x) (V x) + ε :=
    Real.sq_sqrt (Real.sqrt_pos.mp ar3).le
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => eJr x _
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => eJr x _
  have hW : 0 ≤ W := eJr x _
  have hE : 0 ≤ E := eJr x _
  have hy2 : y ^ 2 = A := Real.sq_sqrt hA
  have ha2 : a ^ 2 = B := Real.sq_sqrt hB
  have hz2 : z ^ 2 = W := Real.sq_sqrt hW
  have he2 : e ^ 2 = E := Real.sq_sqrt hE
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hs : 0 ≤ s := Real.rpow_nonneg ar3.le _
  have ht : 0 ≤ t := Real.rpow_nonneg ar3.le _
  have hq : 0 ≤ 2 * p - 2 := by linarith
  have hWA : W ≤ A := D.nSf hVs hε x
  have hzy : z ≤ y := Real.sqrt_le_sqrt hWA
  have htw : t * w x = s := by
    dsimp [t, s]
    rw [← Real.rpow_add_one ar3.ne']
    congr 1
    ring
  have hsw : w x ^ (2 * p - 1) = s * w x := by
    dsimp [s]
    rw [← Real.rpow_add_one ar3.ne']
    congr 1
    ring
  have hsp : s * w x ^ 2 = (w x ^ p) ^ 2 := kPe ar3 p
  have dNs : Real.sqrt (g.inner x (V x) (V x)) ≤ w x := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨ar3.le, by linarith⟩
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 n) : EuclideanSpace ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hC : |C| ≤ a * y :=
    s1y (fun i => D.connection X x (b i))
      (fun i => D.connection V x (b i))
  have hTη : |Tη| ≤ e * a * w x := by
    have h := n0h (fun i => mvfderiv (𝓡 n) η x (b i))
      (fun i => D.connection X x (b i)) (V x)
    change |Tη| ≤ Real.sqrt (∑ i, (mvfderiv (𝓡 n) η x (b i)) ^ 2) * a *
      Real.sqrt (g.inner x (V x) (V x)) at h
    rw [← D.d3p] at h
    exact h.trans (mul_le_mul_of_nonneg_left dNs (mul_nonneg he ha))
  have hTw : |Tw| ≤ z * a * w x := by
    have h := n0h (fun i => mvfderiv (𝓡 n) w x (b i))
      (fun i => D.connection X x (b i)) (V x)
    change |Tw| ≤ Real.sqrt (∑ i, (mvfderiv (𝓡 n) w x (b i)) ^ 2) * a *
      Real.sqrt (g.inner x (V x) (V x)) at h
    rw [← D.d3p] at h
    exact h.trans (mul_le_mul_of_nonneg_left dNs (mul_nonneg hz ha))
  have mD : |g.inner x (D.gradient η x) (D.gradient w x)| ≤ e * y :=
    (s1x (D.gradient η x) (D.gradient w x)).trans
      (mul_le_mul_of_nonneg_left hzy he)
  have hSX : SX = η x ^ 2 * s * C + 2 * η x * s * Tη +
      (2 * p - 2) * η x ^ 2 * t * Tw :=
    D.s1C X hVs hηs hε p x
  have n0i : |SX| ≤ s *
      (|η x| ^ 2 * a * y + 2 * |η x| * w x * e * a +
        (2 * p - 2) * |η x| ^ 2 * z * a) := by
    rw [hSX]
    calc
      _ ≤ |η x ^ 2 * s * C| + |2 * η x * s * Tη| +
          |(2 * p - 2) * η x ^ 2 * t * Tw| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = η x ^ 2 * s * |C| + 2 * |η x| * s * |Tη| +
          (2 * p - 2) * η x ^ 2 * t * |Tw| := by
        simp only [abs_mul, abs_of_nonneg (sq_nonneg (η x)), abs_of_nonneg hs,
          abs_of_nonneg ht, abs_of_nonneg hq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ η x ^ 2 * s * (a * y) + 2 * |η x| * s * (e * a * w x) +
          (2 * p - 2) * η x ^ 2 * t * (z * a * w x) := by gcongr
      _ = η x ^ 2 * s * (a * y) + 2 * |η x| * s * (e * a * w x) +
          (2 * p - 2) * η x ^ 2 * (t * w x) * (z * a) := by ring
      _ = _ := by rw [htw, sq_abs]; ring
  have kPf : |2 * η x * w x ^ (2 * p - 1) *
      g.inner x (D.gradient η x) (D.gradient w x)| ≤
      s * (2 * |η x| * w x * e * y) := by
    rw [hsw]
    simp only [abs_mul, abs_of_nonneg hs, abs_of_pos ar3,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * |η x| * (s * w x) * (e * y) := by gcongr
      _ = _ := by ring
  have hSV := D.s1D hVs hηs hε p x
  change SV = η x ^ 2 * s * A + (2 * p - 2) * η x ^ 2 * s * W +
    2 * η x * w x ^ (2 * p - 1) * g.inner x (D.gradient η x) (D.gradient w x) at hSV
  have b9n := mul_le_mul_of_nonneg_left
    (s1z hp |η x| (w x) e y z a) hs
  rw [sq_abs, hy2, hz2, he2, ha2] at b9n
  rw [sq_abs] at n0i
  have s1E := neg_le_abs SX
  have fCU := neg_le_abs (2 * η x * w x ^ (2 * p - 1) *
    g.inner x (D.gradient η x) (D.gradient w x))
  have aqO := mul_le_mul_of_nonneg_left hWA (mul_nonneg (sq_nonneg (η x)) hs)
  change (p - 1 / 2) * (η x ^ 2 * s * W) ≤ SV + SX +
    5 * ((w x ^ p) ^ 2 * E) + (p + 1) * (η x ^ 2 * s * B)
  nlinarith only [hSV, b9n, n0i, kPf, s1E, fCU,
    aqO, congrArg (fun q : ℝ => q * E) hsp]
private theorem s1F (x : Qa ℝ (Fin n))
    (u v : Qd (𝓡 n) x) :
    g.inner x (u + v) (u + v) ≤ 2 * g.inner x u u + 2 * g.inner x v v := by
  have h := eJr (g := g) x (u - v)
  simp only [map_sub, sub_apply] at h
  simp only [map_add, add_apply]
  rw [g.symm x v u] at h ⊢
  linarith
private theorem n0j (D : aO g)
    (x : Qa ℝ (Fin n)) (u v : Qd (𝓡 n) x) (c : ℝ) :
    D.e4 x u (c • v) = c * D.e4 x u v := by
  simp only [e4, jW, map_smul, smul_eq_mul, Finset.mul_sum]
theorem s1G (D : aO g)
    {f η : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ∞ f) (hX : ContDiff ℝ ∞ X) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {ε p κ L : ℝ}
    (hε : 0 < ε) (hp : 1 ≤ p) (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (ai3 : ∀ x ∈ tsupport η, D.laplacian f =ᶠ[𝓝 x] fun _ => 0)
    (m5 : ∀ x ∈ tsupport η,
      -κ * (g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x)
        ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x) + ε) ≤
        D.e4 x (D.gradient f x)
          ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x))
    (hconn : ∀ x ∈ tsupport η,
      (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
        (D.connection X x (g.orthonormalBasis x i))) ≤
          L * (g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x)
            ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x) + ε)) :
    let w := fun x => Real.sqrt
      (g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x)
        ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X x) + ε)
    (∫ x, g.inner x (D.gradient (fun y => η y * w y ^ p) x)
      (D.gradient (fun y => η y * w y ^ p) x) ∂g.e6) ≤
      22 * p ^ 2 * ((∫ x, (w x ^ p) ^ 2 *
        g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6) +
        (κ + L) * ∫ x, η x ^ 2 * (w x ^ p) ^ 2 ∂g.e6) := by
  let V := fun y => (show EuclideanSpace ℝ (Fin n) from D.gradient f y) - X y
  let w := fun y => Real.sqrt (g.inner y (V y) (V y) + ε)
  let Z := fun y => (η y ^ 2 * w y ^ (2 * p - 2)) • V y
  let F := fun x => η x ^ 2 * w x ^ (2 * p - 2) *
    g.inner x (D.gradient w x) (D.gradient w x)
  let G := fun x => (w x ^ p) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)
  let M := fun x => η x ^ 2 * (w x ^ p) ^ 2
  let SV := fun x => ∑ i, g.inner x (D.connection V x (g.orthonormalBasis x i))
    (D.connection Z x (g.orthonormalBasis x i))
  let SX := fun x => ∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
    (D.connection Z x (g.orthonormalBasis x i))
  let R := fun x => D.e4 x (D.gradient f x) (Z x)
  have hfs := contMDiff_iff_contDiff.mpr hf
  have hV : ContDiff ℝ ∞ V :=
    (contMDiff_vectorSpace_iff_contDiff.mp (D.bp1 hfs)).sub hX
  have hVs := contMDiff_vectorSpace_iff_contDiff.mpr hV
  have hXs := contMDiff_vectorSpace_iff_contDiff.mpr hX
  have hηs := contMDiff_iff_contDiff.mpr hη
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := gmh hVs hε
  have ar3 (x : EuclideanSpace ℝ (Fin n)) : 0 < w x :=
    goy (g := g) V hε x
  have hw2 (x : EuclideanSpace ℝ (Fin n)) : w x ^ 2 = g.inner x (V x) (V x) + ε :=
    Real.sq_sqrt (Real.sqrt_pos.mp (ar3 x)).le
  have hwp := d3P hw ar3 p
  have hwq := d3P hw ar3 (2 * p - 2)
  have hφ := (hηs.pow 2).mul hwq
  have hZ : ContDiff ℝ ∞ Z := (contMDiff_iff_contDiff.mp hφ).smul hV
  have hZs := contMDiff_vectorSpace_iff_contDiff.mpr hZ
  have b9m : HasCompactSupport (fun x => η x ^ 2) := by
    rw [show (fun x => η x ^ 2) = η * η by ext x; simp [pow_two]]
    exact hηc.mul_right
  have hZc : HasCompactSupport Z := b9m.mul_right.smul_right
  have hZη : tsupport Z ⊆ tsupport η := by
    exact (tsupport_smul_subset_left _ _).trans
      (tsupport_mul_subset_left.trans (by simpa only [pow_two] using tsupport_mul_subset_left))
  have hhZ := fun x hx => ai3 x (hZη hx)
  have hFi : Integrable F g.e6 :=
    (hφ.continuous.mul (D.bBL hw hw).continuous).integrable_of_hasCompactSupport
      b9m.mul_right.mul_right
  have hGi : Integrable G g.e6 :=
    ((hwp.pow 2).continuous.mul (D.bBL hηs hηs).continuous).integrable_of_hasCompactSupport
      (D.cXZ hηc η).mul_left
  have hMi : Integrable M g.e6 :=
    ((hηs.pow 2).continuous.mul (hwp.pow 2).continuous).integrable_of_hasCompactSupport
      b9m.mul_right
  have jka : Integrable SV g.e6 := D.goz hVs hZs hZc
  have jkb : Integrable SX g.e6 := D.goz hXs hZs hZc
  have hRi : Integrable R g.e6 := D.n0k hf hZ hZc hhZ
  have hFn (x) : 0 ≤ F x := mul_nonneg
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (ar3 x).le _)) (eJr x _)
  have hGn (x) : 0 ≤ G x := mul_nonneg (sq_nonneg _) (eJr x _)
  have hMn (x) : 0 ≤ M x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hF0 : 0 ≤ ∫ x, F x ∂g.e6 := integral_nonneg hFn
  have hG0 : 0 ≤ ∫ x, G x ∂g.e6 := integral_nonneg hGn
  have hM0 : 0 ≤ ∫ x, M x ∂g.e6 := integral_nonneg hMn
  have hB (x) : η x ^ 2 * w x ^ (2 * p - 2) *
      (∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
        (D.connection X x (g.orthonormalBasis x i))) ≤ L * M x := by
    by_cases hx : x ∈ tsupport η
    · have h := mul_le_mul_of_nonneg_left (hconn x hx)
        (mul_nonneg (sq_nonneg (η x)) (Real.rpow_nonneg (ar3 x).le (2 * p - 2)))
      change _ ≤ (η x ^ 2 * w x ^ (2 * p - 2)) * (L * (g.inner x (V x) (V x) + ε)) at h
      rw [← hw2] at h
      have heq := kPe (ar3 x) p
      dsimp only [M]
      nlinarith only [h, congrArg (fun z : ℝ => L * η x ^ 2 * z) heq]
    · simp [M, image_eq_zero_of_notMem_tsupport hx]
  have hpoint (x) : (p - 1 / 2) * F x ≤
      SV x + SX x + 5 * G x + ((p + 1) * L) * M x := by
    have h := D.s1A (X := X) hV hη hε hp x
    have hb := mul_le_mul_of_nonneg_left (hB x) (show 0 ≤ p + 1 by linarith)
    change (p - 1 / 2) * F x ≤ SV x + SX x + 5 * G x + _ at h
    linarith
  have hi := integral_mono (hFi.const_mul (p - 1 / 2))
    (((jka.add jkb).add (hGi.const_mul 5)).add (hMi.const_mul ((p + 1) * L))) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (f := fun x => SV x + SX x + 5 * G x)
      ((jka.add jkb).add (hGi.const_mul 5)) (hMi.const_mul ((p + 1) * L)),
    integral_add (f := fun x => SV x + SX x) (jka.add jkb) (hGi.const_mul 5),
    integral_add jka jkb,
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  have aaj := D.s1H hf hX hZ hZc hhZ
  change (∫ x, SV x ∂g.e6) = -(∫ x, R x ∂g.e6) -
    ∫ x, SX x ∂g.e6 at aaj
  have aeZo : -κ * (∫ x, M x ∂g.e6) ≤ ∫ x, R x ∂g.e6 := by
    rw [← integral_const_mul]
    apply integral_mono (hMi.const_mul (-κ)) hRi
    intro x
    by_cases hx : x ∈ tsupport η
    · have h := mul_le_mul_of_nonneg_left (m5 x hx)
        (mul_nonneg (sq_nonneg (η x)) (Real.rpow_nonneg (ar3 x).le (2 * p - 2)))
      change (η x ^ 2 * w x ^ (2 * p - 2)) * (-κ * (g.inner x (V x) (V x) + ε)) ≤ _ at h
      rw [← hw2] at h
      have heq := kPe (ar3 x) p
      change -κ * (η x ^ 2 * (w x ^ p) ^ 2) ≤ D.e4 x (D.gradient f x)
        ((η x ^ 2 * w x ^ (2 * p - 2)) • (show TangentSpace (𝓡 n) x from V x))
      rw [n0j]
      nlinarith only [h, congrArg (fun z : ℝ => κ * η x ^ 2 * z) heq]
    · change -κ * (η x ^ 2 * (w x ^ p) ^ 2) ≤ D.e4 x (D.gradient f x)
        ((η x ^ 2 * w x ^ (2 * p - 2)) • (show TangentSpace (𝓡 n) x from V x))
      rw [n0j]
      simp [image_eq_zero_of_notMem_tsupport hx]
  have aqO : (p - 1 / 2) * (∫ x, F x ∂g.e6) ≤
      5 * (∫ x, G x ∂g.e6) + (κ + (p + 1) * L) *
        ∫ x, M x ∂g.e6 := by linarith
  have dMp : (∫ x, F x ∂g.e6) ≤
      10 * (∫ x, G x ∂g.e6) + 4 * (κ + L) *
        ∫ x, M x ∂g.e6 := by
    apply (mul_le_mul_iff_right₀ (show 0 < p - 1 / 2 by linarith)).mp
    have hkM := mul_nonneg hκ hM0
    have hlM := mul_nonneg hL hM0
    nlinarith only [aqO, hkM,
      mul_nonneg (sub_nonneg.mpr hp) hG0,
      mul_nonneg (sub_nonneg.mpr hp) hkM,
      mul_nonneg (sub_nonneg.mpr hp) hlM]
  have g9t (x) : g.inner x (D.gradient (fun y => η y * w y ^ p) x)
      (D.gradient (fun y => η y * w y ^ p) x) ≤ 2 * G x + 2 * p ^ 2 * F x := by
    rw [D.biq ((hηs x).mdifferentiableAt (by simp))
      ((hwp x).mdifferentiableAt (by simp)), D.faD hw ar3]
    have h := s1F (g := g) x
      (η x • ((p * w x ^ (p - 1)) • D.gradient w x))
      ((w x ^ p) • D.gradient η x)
    have hpow : (w x ^ (p - 1)) ^ 2 = w x ^ (2 * p - 2) := by
      rw [← Real.rpow_mul_natCast (ar3 x).le]
      congr 1
      ring
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    dsimp only [F, G]
    nlinarith only [h, congrArg (fun z : ℝ =>
      2 * η x ^ 2 * p ^ 2 * z * g.inner x (D.gradient w x) (D.gradient w x)) hpow]
  have kPi := D.c66 (hηs.mul hwp) (hηs.mul hwp) hηc.mul_right
  have j8 := integral_mono kPi ((hGi.const_mul 2).add (hFi.const_mul (2 * p ^ 2))) g9t
  simp only [Pi.add_apply] at j8
  rw [integral_add (hGi.const_mul 2) (hFi.const_mul (2 * p ^ 2)),
    integral_const_mul, integral_const_mul] at j8
  change (∫ x, g.inner x (D.gradient (fun y => η y * w y ^ p) x)
    (D.gradient (fun y => η y * w y ^ p) x) ∂g.e6) ≤
      2 * (∫ x, G x ∂g.e6) + 2 * p ^ 2 * ∫ x, F x ∂g.e6 at j8
  have hmul := mul_le_mul_of_nonneg_left dMp (show 0 ≤ 2 * p ^ 2 by positivity)
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  have hKM := mul_nonneg (add_nonneg hκ hL) hM0
  change (∫ x, g.inner x (D.gradient (fun y => η y * w y ^ p) x)
    (D.gradient (fun y => η y * w y ^ p) x) ∂g.e6) ≤
    22 * p ^ 2 * ((∫ x, G x ∂g.e6) + (κ + L) * ∫ x, M x ∂g.e6)
  nlinarith only [j8, hmul, mul_nonneg (sub_nonneg.mpr hp2) hG0,
    mul_nonneg (sq_nonneg p) hKM]
end PoincareMT.aO
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qp M] [Qw M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem s0z
    (e : Qo (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    (u : aeI D Ω)
    {φ : Qa ℝ (Fin n) → ℝ} (hφ : Qg ℝ ∞ φ)
    (hc : Qi φ) (hs : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω)
    (hφK : tsupport φ ⊆ K) :
    (∫ x in K, ∑ i, ∑ j, as3 g e x i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      aIA D Ω u (aep.dj7 (D := D) e hei φ hφ hc hs) := by
  let T (j : Fin n) := bl6 (D := D) (Ω := Ω) e he hei hK hKs
    (EuclideanSpace.single j 1)
  let ψ (i j : Fin n) (x : Qa ℝ (Fin n)) :=
    as3 g e x i j * fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hψ (i j : Fin n) : MemLp (ψ i j) 2 (volume.restrict K) := by
    have hcont : Qs (ψ i j) K :=
      ((b4z e he hei i j).continuousOn.mono hKs).mul
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
    let : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    exact MemLp.of_bound (hcont.aestronglyMeasurable hK.measurableSet) C
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx)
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
      aIA D Ω (f k) h := by
    rw [hh7, jg7 e he hei hK hKs (f k) h hh]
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
  have hsum' : Tendsto (fun k => aIA D Ω (f k) h) atTop
      (𝓝 (∫ x in K, ∑ i, ∑ j, as3 g e x i j * T j u x *
        fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
    rw [heq]
    exact hsum.congr' (Eventually.of_forall fun k => (heq (f k)).symm.trans (hseq k))
  have hcont : Continuous (fun w : aeI D Ω => aIA D Ω w h) := by fun_prop
  exact tendsto_nhds_unique hsum' (hcont.continuousAt.tendsto.comp hf)
theorem s0A [PreconnectedSpace M]
    {Ω' : Set M} (hΩ : Ω ⊆ Ω') {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ckw D Ω P) (q : aep D Ω')
    (e : Qo (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    {φ : Qa ℝ (Fin n) → ℝ} (hφ : Qg ℝ ∞ φ)
    (hc : Qi φ) (hs : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω)
    (hφK : tsupport φ ⊆ K) :
    (∫ x in K, ∑ i, ∑ j, as3 g e x i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1)
        ((q : aeI D Ω') + inclusion hΩ (c8a D Ω hP0 hP q.bSc)) x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) = 0 := by
  have hs' : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω' :=
    fun x hx => ⟨(hs hx).1, hΩ (hs hx).2⟩
  have h := s0z e he hei hK hKs
    ((q : aeI D Ω') + inclusion hΩ (c8a D Ω hP0 hP q.bSc))
    hφ hc hs' hφK
  have hext : aep.dj7 (D := D) e hei φ hφ hc hs' =
      hh8 hΩ (aep.dj7 (D := D) e hei φ hφ hc hs) := by
    rfl
  rw [hext, ← nZX] at h
  exact h.trans (nZY hΩ hP0 hP q _)
theorem s0B
    (e : Qo (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K O : Set (Qa ℝ (Fin n))} (hK : Qm K)
    (hKs : K ⊆ e.source) (hOK : O ⊆ K) (u : aeI D Ω)
    {φ : Qa ℝ (Fin n) → ℝ} (hs : tsupport φ ⊆ O) :
    (∫ x in K, ∑ i, ∑ j, as3 g e x i j *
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
theorem s0c [PreconnectedSpace M]
    {Ω' : Set M} (hΩ : Ω ⊆ Ω') {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ckw D Ω P) (q : aep D Ω')
    (e : Qo (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K O : Set (Qa ℝ (Fin n))} (hK : Qm K)
    (hKs : K ⊆ e.source) (hOK : O ⊆ K) (hOΩ : e '' O ⊆ Ω)
    {φ : Qa ℝ (Fin n) → ℝ} (hφ : Qg ℝ ∞ φ)
    (hc : Qi φ) (hs : tsupport φ ⊆ O) :
    (∫ x in O, ∑ i, ∑ j, as3 g e x i j *
      bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1)
        ((q : aeI D Ω') + inclusion hΩ (c8a D Ω hP0 hP q.bSc)) x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) = 0 := by
  rw [← s0B e he hei hK hKs hOK _ hs]
  exact s0A hΩ hP0 hP q e he hei hK hKs hφ hc
    (fun x hx => ⟨hKs (hOK (hs hx)), hOΩ (mem_image_of_mem e (hs hx))⟩) (hs.trans hOK)
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.abq
variable {E : Type*} [Qh E] [Qr ℝ E]
def eJC (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x v : E) : E →L[ℝ] E :=
  let Γ := aaZ B
  ((fderiv ℝ Γ x).flip v).flip v - (fderiv ℝ Γ x v).flip v +
    (Γ x).flip (Γ x v v) - (Γ x v).comp ((Γ x).flip v)
theorem kPQ
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hΓ : Qn ℝ (aaZ B) x) (u v : E) :
    eJC B x v u = be2 B x u v v := by
  rw [dxM hΓ]
  rfl
set_option maxSynthPendingDepth 8 in
theorem n1R [CompleteSpace E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x v : E}
    (hB : Ql ℝ ∞ B x) (hinv : (B x).IsInvertible) :
    Ql ℝ ∞ (fun p : E × E => eJC B p.1 p.2) (x, v) := by
  have hΓ := aOg hB hinv
  have hd := hΓ.fderiv_right (m := ∞) (by simp)
  have hg : Ql ℝ ∞ (fun p : E × E => aaZ B p.1) (x, v) :=
    hΓ.comp (x, v) contDiffAt_fst
  have hdg : Ql ℝ ∞ (fun p : E × E => fderiv ℝ (aaZ B) p.1)
      (x, v) := hd.comp (x, v) contDiffAt_fst
  have hf : Qg ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] E => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).contDiff
  have hf' : Qg ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] E →L[ℝ] E => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] E)).contDiff
  unfold eJC
  fun_prop
end PoincareMT.abq
end
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {E : Type*} [Qh E] [Qr ℝ E]
  {F : Type*} [Qh F] [Qr ℝ F]
noncomputable def sXB
    [CompleteSpace E]
    (A B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : E × (E × (E →L[ℝ] E))) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E E E z.2.2).comp
      (abq.aaZ A z.1) -
    (abq.aaZ B z.2.1).bilinearComp z.2.2 z.2.2
@[simp] theorem aeZd
    [CompleteSpace E]
    (A B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x y : E) (D : E →L[ℝ] E) (u v : E) :
    sXB A B (x, (y, D)) u v =
      D (ajp A x u v) -
        ajp B y (D u) (D v) := by
  rfl
theorem gn5
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ) (D : E →L[ℝ] F)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hA : ∀ v : E, A v v ≤ C * ‖v‖ ^ 2)
    (hB : ∀ w : F, a * ‖w‖ ^ 2 ≤ B w w)
    (d7 : ∀ v w : E, B (D v) (D w) = A v w) :
    ‖D‖ ≤ Real.sqrt (C / a) := by
  have hratio : 0 ≤ C / a := div_nonneg hC ha.le
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have afR : a * ‖D v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    calc
      a * ‖D v‖ ^ 2 ≤ B (D v) (D v) := hB _
      _ = A v v := d7 v v
      _ ≤ C * ‖v‖ ^ 2 := hA v
  have hsq : ‖D v‖ ^ 2 ≤ (Real.sqrt (C / a) * ‖v‖) ^ 2 := by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    calc
      a * ‖D v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := afR
      _ = a * ((Real.sqrt (C / a) * ‖v‖) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt hratio]
        field_simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
theorem sXC
    {ι : Type*} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f : ι → E → E} {A B : ι → E → E →L[ℝ] E →L[ℝ] E}
    (hf : ∀ i, Qc ℝ ∞ (f i) U)
    (hA : ∀ i, Qc ℝ ∞ (A i) U)
    (hB : ∀ i, Qc ℝ ∞ (B i) V)
    (hmap : ∀ i, MapsTo (f i) U V)
    (hAj : ∀ n, aOZ n U A)
    (hBj : ∀ n, aOZ n V B)
    (hzero : ∃ C : ℝ, ∀ i x, x ∈ U → ‖f i x‖ ≤ C)
    (fO : ∃ C : ℝ, ∀ i x, x ∈ U → ‖fderiv ℝ (f i) x‖ ≤ C)
    (hEq : ∀ i x, x ∈ U → ∀ u v,
      fderiv ℝ (fderiv ℝ (f i)) x u v =
        fderiv ℝ (f i) x (A i x u v) -
          B i (f i x) (fderiv ℝ (f i) x u) (fderiv ℝ (f i) x v)) :
    ∀ n, aOZ n U f := by
  let D := fun i => fderiv ℝ (f i)
  have hD : ∀ i, Qc ℝ ∞ (D i) U :=
    fun i => (hf i).fderiv_of_isOpen hU (by simp)
  have hBc : ∀ i, Qc ℝ ∞ (fun x => B i (f i x)) U :=
    fun i => (hB i).comp (hf i) (hmap i)
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E E).toLinearIsometry.toContinuousLinearMap
  have hDj : ∀ n, aOZ n U D := by
    intro n
    induction n with
    | zero =>
        intro m hm
        have : m = 0 := Nat.eq_zero_of_le_zero hm
        subst m
        simpa only [norm_iteratedFDeriv_zero] using fO
    | succ n ih =>
        have hfj : aOZ n U f :=
          (aOZ.c71 hzero ih).b4F (Nat.le_succ n)
        have fE1 : aOZ n U (fun i x => B i (f i x)) :=
          hfj.comp hU hV (hBj n)
            (fun i => (hf i).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
            (fun i => (hB i).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) hmap
        have hpost := ih.clm hU hD (ContinuousLinearMap.compL ℝ E E E)
        have faT : ∀ i, Qc ℝ ∞
            (fun x => ContinuousLinearMap.compL ℝ E E E (D i x)) U :=
          fun i => (ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn (hD i)
        have hleft := hpost.clm_comp hU (hAj n) faT hA
        have hpre := fE1.clm_comp hU ih hBc hD
        have dxf : ∀ i, Qc ℝ ∞ (fun x => (B i (f i x)).comp (D i x)) U :=
          fun i => (hBc i).clm_comp (hD i)
        have aCw := hpre.clm hU dxf flipL
        have d38 : ∀ i, Qc ℝ ∞
            (fun x => flipL ((B i (f i x)).comp (D i x))) U :=
          fun i => flipL.contDiff.comp_contDiffOn (dxf i)
        have cyK := aCw.clm_comp hU ih d38 hD
        have eoh : ∀ i, Qc ℝ ∞
            (fun x => (flipL ((B i (f i x)).comp (D i x))).comp (D i x)) U :=
          fun i => (d38 i).clm_comp (hD i)
        have hright := cyK.clm hU eoh flipL
        have dNg : ∀ i, Qc ℝ ∞
            (fun x => (ContinuousLinearMap.compL ℝ E E E (D i x)).comp (A i x)) U :=
          fun i => (faT i).clm_comp (hA i)
        have d39 : ∀ i, Qc ℝ ∞
            (fun x => flipL ((flipL ((B i (f i x)).comp (D i x))).comp (D i x))) U :=
          fun i => flipL.contDiff.comp_contDiffOn (eoh i)
        apply aOZ.c71 fO
        apply (hleft.sub hU hright dNg d39).congr hU
        intro i x hx
        ext u v
        exact (hEq i x hx u v).symm
  intro n
  exact (aOZ.c71 hzero (hDj n)).b4F (Nat.le_succ n)
theorem jfY
    {d : ℕ} {U V : Set (Qa ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (gn6 : Bornology.IsBounded V)
    {A B : ℕ → Qa ℝ (Fin d) →
      Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin d) →L[ℝ] ℝ}
    {f : ℕ → Qa ℝ (Fin d) → Qa ℝ (Fin d)}
    (hA : ∀ i, Qc ℝ ∞ (A i) U)
    (hB : ∀ i, Qc ℝ ∞ (B i) V)
    (hf : ∀ i, Qc ℝ ∞ (f i) U)
    (hAsymm : ∀ i x, x ∈ U → ∀ u v, A i x u v = A i x v u)
    (a8J : ∀ i x, x ∈ V → ∀ u v, B i x u v = B i x v u)
    {a : ℝ} (ha : 0 < a)
    (bK8 : ∀ i x, x ∈ U → ∀ v, a * ‖v‖ ^ 2 ≤ A i x v v)
    (bp7 : ∀ i x, x ∈ V → ∀ v, a * ‖v‖ ^ 2 ≤ B i x v v)
    (qO : ∀ m : ℕ, ∃ C : ℝ,
      (∀ i x, x ∈ U → ‖iteratedFDeriv ℝ m (A i) x‖ ≤ C) ∧
      (∀ i x, x ∈ V → ‖iteratedFDeriv ℝ m (B i) x‖ ≤ C))
    (hmap : ∀ i, MapsTo (f i) U V)
    (d7 : ∀ i x, x ∈ U → ∀ u v,
      B i (f i x) (fderiv ℝ (f i) x u) (fderiv ℝ (f i) x v) = A i x u v) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ i x, x ∈ U →
      ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C := by
  let E := Qa ℝ (Fin d)
  let ΓA : ℕ → E → E →L[ℝ] E →L[ℝ] E :=
    fun i => abq.aaZ (A i)
  let ΓB : ℕ → E → E →L[ℝ] E →L[ℝ] E :=
    fun i => abq.aaZ (B i)
  have hAj : ∀ n, aOZ n U A := by
    intro n m hm
    obtain ⟨C, hCA, _⟩ := qO m
    exact ⟨C, fun i x hx => hCA i x hx⟩
  have hBj : ∀ n, aOZ n V B := by
    intro n m hm
    obtain ⟨C, _, hCB⟩ := qO m
    exact ⟨C, fun i x hx => hCB i x hx⟩
  obtain ⟨C0, hC0⟩ := gn6.exists_norm_le
  have hzero : ∃ C : ℝ, ∀ i x, x ∈ U → ‖f i x‖ ≤ C :=
    ⟨C0, fun i x hx => hC0 (f i x) (hmap i hx)⟩
  obtain ⟨CA, hCA⟩ := (hAj 0) 0 le_rfl
  have fO : ∃ C : ℝ, ∀ i x, x ∈ U → ‖fderiv ℝ (f i) x‖ ≤ C := by
    refine ⟨Real.sqrt (max CA 0 / a), fun i x hx => ?_⟩
    apply gn5 (A i x) (B i (f i x))
      (fderiv ℝ (f i) x) ha (le_max_right _ _)
      (fun v => ?_) (bp7 i (f i x) (hmap i hx)) (d7 i x hx)
    have hnorm : ‖A i x‖ ≤ max CA 0 :=
      (by simpa only [norm_iteratedFDeriv_zero] using hCA i x hx : ‖A i x‖ ≤ CA).trans
        (le_max_left _ _)
    calc
      A i x v v ≤ ‖A i x v v‖ := le_abs_self _
      _ ≤ ‖A i x‖ * (‖v‖ * ‖v‖) := by
        simpa only [mul_assoc] using (A i x).le_opNorm₂ v v
      _ ≤ max CA 0 * (‖v‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hnorm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = max CA 0 * ‖v‖ ^ 2 := by rw [pow_two]
  have hΓA : ∀ n, aOZ n U ΓA := by
    intro n
    exact nYo hU hA hAj ha bK8 n
  have hΓB : ∀ n, aOZ n V ΓB := by
    intro n
    exact nYo hV hB hBj ha bp7 n
  have sXD : ∀ i, Qc ℝ ∞ (ΓA i) U := by
    intro i; exact nYp hU hA ha bK8 i
  have sXE : ∀ i, Qc ℝ ∞ (ΓB i) V := by
    intro i; exact nYp hV hB ha bp7 i
  have hF := sXC hU hV hf
    sXD sXE hmap hΓA hΓB hzero fO
    (fun i x hx u v => by
      have hAi := fun y hy => bu6 ha (bK8 i y hy)
      have hBi := fun y hy => bu6 ha (bp7 i y hy)
      have hH := kOg hU hV (hA i) (hB i)
        hAi hBi (a8J i) (hf i) (hmap i)
        (fun y hy => faU (hAi y hy)
          (fun u v => (d7 i y hy u v).symm))
        (fun y hy u v => (d7 i y hy u v).symm) hx
      simpa [ΓA, ΓB] using congrArg (fun L => L u v) hH)
  intro m
  obtain ⟨C, hC⟩ := hF m m le_rfl
  exact ⟨C, fun i x hx => hC i x hx⟩
end PoincareMT.aF4
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
universe u
namespace PoincareMT.aO.Dirichlet
theorem nST
    {n : ℕ} {M : Type u} [Qb M]
    [Qp M] [Qw M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hn : 0 < n) {Ω : Set M} (hΩ : IsOpen Ω)
    (u : aeI D Ω) (lambda : ℝ)
    (bxu : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ = (1 + lambda) * ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ) :
    ∃ U : M → ℝ,
      Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω ∧
      U =ᵐ[g.e6.restrict Ω] (toL2 D Ω u : M → ℝ) ∧
      ∀ x ∈ Ω, -D.laplacian U x = lambda * U x := by
  have fDP : ∃ U : M → ℝ,
      Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω ∧
      U =ᵐ[g.e6.restrict Ω] (toL2 D Ω u : M → ℝ) := by
    apply fDO hΩ (toL2 D Ω u)
    intro x hx
    obtain ⟨e, he, hei, K, hK, hKs, O, hO, hOK, xQ, hOΩ, -⟩ :=
      kKL (n := n) hΩ hx
    have hOs := hOK.trans hKs
    let p (i : Fin n) := bR4 (D := D) (Ω := Ω)
      e he hei hK hKs hOK (EuclideanSpace.single i 1) u
    have enB : MemLp (fun y => toL2 D Ω u (e y)) 2 (volume.restrict O) :=
      (g.kKW e he hei (toL2 D Ω u) hK hKs).mono_measure
        (Measure.restrict_mono hOK le_rfl)
    have g8H (i : Fin n) : MemLp (p i) 2 (volume.restrict O) := Lp.memLp (p i)
    have aaj (i : Fin n) (φ : Qa ℝ (Fin n) → ℝ)
        (hφ : Qg ℝ ∞ φ) (hc : Qi φ) (hs : tsupport φ ⊆ O) :
        (∫ y in O, toL2 D Ω u (e y) * fderiv ℝ φ y (EuclideanSpace.single i 1)) =
          -(∫ y in O, p i y * φ y) :=
      gmp e he hei hK hKs hOK hO u i hφ hc hs
    have hdiv (φ : Qa ℝ (Fin n) → ℝ)
        (hφ : Qg ℝ ∞ φ) (hc : Qi φ) (hs : tsupport φ ⊆ O) :
        (∫ y in O, ∑ i, ∑ j, as3 g e y i j * p j y *
          fderiv ℝ φ y (EuclideanSpace.single i 1)) =
          ∫ y in O, (lambda * g.zR e y) * toL2 D Ω u (e y) * φ y :=
      sIK e he hei hK hKs hOK hOΩ u lambda bxu hφ hc hs
    obtain ⟨V, hVs, dxw⟩ : ∃ V : Qa ℝ (Fin n) → ℝ,
        Qc ℝ ∞ V O ∧
          V =ᵐ[volume.restrict O] (fun y => toL2 D Ω u (e y)) := by
      apply Poincare.Analysis.Elliptic.jhb hn hO
        (as3 g e) (fun y => lambda * g.zR e y)
        (fun y => toL2 D Ω u (e y)) (fun i y => p i y)
      · intro i j
        exact (b4z e he hei i j).mono hOs
      · intro y hy
        apply Matrix.PosDef.of_dotProduct_mulVec_pos
        · ext i j
          change as3 g e y j i = as3 g e y i j
          exact eIf e he hei (hOs hy) j i
        · intro v hv
          have hv' : (WithLp.toLp 2 v : Qa ℝ (Fin n)) ≠ 0 := by
            intro hz
            apply hv
            exact congrArg WithLp.ofLp hz
          have hpos := eIg (g := g) e he hei (hOs hy)
            (WithLp.toLp 2 v) hv'
          simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
            Finset.mul_sum, PiLp.toLp_apply, mul_left_comm, mul_comm, mul_assoc] using hpos
      · intro y hy
        have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
          ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
        exact (contDiffAt_const.mul
          (g.aFq
            (he.contMDiffAt (e.open_source.mem_nhds (hOs hy)))
            (hD.mfderiv_injective (hOs hy))).1).contDiffWithinAt
      · intro K _ hKO
        exact enB.mono_measure (Measure.restrict_mono hKO le_rfl)
      · intro i K _ hKO
        exact (g8H i).mono_measure (Measure.restrict_mono hKO le_rfl)
      · exact aaj
      · exact hdiv
    obtain ⟨F, hFs, bBY⟩ := g.kKK
      e he hei hO hOs (toL2 D Ω u) hVs dxw
    exact ⟨e '' O, e.isOpen_image_of_subset_source hO hOs, xQ, hOΩ, F, hFs, bBY⟩
  obtain ⟨U, hUs, hU⟩ := fDP
  exact ⟨U, hUs, hU, sIz hΩ u lambda bxu hUs hU⟩
end PoincareMT.aO.Dirichlet
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} {M : Type*} [Qb M]
  [Qp M] [Qw M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
local notation "E" => EuclideanSpace ℝ (Fin n)
private theorem g8D {K : Set E} (hK : Qm K)
    {F : E → ℝ} (hF : Qs F K) : MemLp F 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  exact MemLp.of_bound (hF.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx)
private theorem tnL (u : aeI D Ω)
    {f : ℕ → aep D Ω}
    (hf : Tendsto (fun k => (f k : aeI D Ω)) atTop (𝓝 u))
    (h : aep D Ω) :
    Tendsto (fun k => ∫ x, g.inner x (D.gradient (f k) x) (D.gradient h x)
      ∂g.e6) atTop
      (𝓝 (⟪u, (h : aeI D Ω)⟫_ℝ - ⟪toL2 D Ω u, aEN D Ω h⟫_ℝ)) := by
  have aCX : Tendsto (fun k => aEN D Ω (f k)) atTop (𝓝 (toL2 D Ω u)) := by
    simpa only [Function.comp_def, toL2_coe] using
      (toL2 D Ω).continuous.continuousAt.tendsto.comp hf
  have ht := (hf.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (h : aeI D Ω)))).sub
    (aCX.inner (𝕜 := ℝ) (tendsto_const_nhds (x := aEN D Ω h)))
  apply ht.congr'
  exact Eventually.of_forall fun k => by
    dsimp only
    rw [UniformSpace.Completion.inner_coe, aep.inner_eq, bHM,
      d3v, add_sub_cancel_left]
private theorem tnM
    (e : OpenPartialHomeomorph E M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ e.source)
    (u : aeI D Ω) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω)
    (hφK : tsupport φ ⊆ K) :
    let h := aep.dj7 (D := D) e hei φ hφ hc hs
    ⟪u, (h : aeI D Ω)⟫_ℝ - ⟪toL2 D Ω u, aEN D Ω h⟫_ℝ =
      ∫ x in K, ∑ i, ∑ j, as3 g e x i j *
        bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
        fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  let T (j : Fin n) := bl6 (D := D) (Ω := Ω) e he hei hK hKs
    (EuclideanSpace.single j 1)
  let ψ (i j : Fin n) (x : E) :=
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
        E → ℝ) =ᵐ[volume.restrict K] _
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
  exact tendsto_nhds_unique (tnL u hf h) hsum'
private theorem tnN
    (e : Qo E M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set E} (hK : Qm K) (hKs : K ⊆ e.source)
    (u : aeI D Ω) (f : Lp ℝ 2 g.e6)
    (adR : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ = ⟪f, toL2 D Ω v⟫_ℝ)
    {φ : E → ℝ} (hφ : Qg ℝ ∞ φ) (hc : Qi φ)
    (hs : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω) (hφK : tsupport φ ⊆ K) :
    (∫ z in K, ∑ i, ∑ j, as3 g e z i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1) u z *
      fderiv ℝ φ z (EuclideanSpace.single i 1)) =
      ∫ z in K, g.zR e z * f (e z) * φ z := by
  let h : aep D Ω := aep.dj7 e hei φ hφ hc hs
  have hh : tsupport (h : M → ℝ) ⊆ e '' K :=
    (dj8 e hc (hs.trans inter_subset_left)).trans
      (image_mono hφK)
  have hpair := tnM e he hei hK hKs u hφ hc hs hφK
  have heq := adR (h : aeI D Ω)
  rw [toL2_coe] at heq
  change ⟪u, (h : aeI D Ω)⟫_ℝ - ⟪toL2 D Ω u, aEN D Ω h⟫_ℝ = _ at hpair
  rw [hpair] at heq
  rw [heq, ← e9V,
    kKS e he hei hK hKs f h hh]
  apply setIntegral_congr_fun hK.measurableSet
  intro z hz
  dsimp only
  rw [show h (e z) = φ z from aep.jg9 e hei φ hφ hc hs (hKs hz)]
  ring
theorem tnC
    (e : Qo E M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K O : Set E} (hK : Qm K)
    (hKs : K ⊆ e.source) (hOK : O ⊆ K) (hOΩ : e '' O ⊆ Ω)
    (u : aeI D Ω) (f : Lp ℝ 2 g.e6)
    (adR : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ = ⟪f, toL2 D Ω v⟫_ℝ)
    {φ : E → ℝ} (hφ : Qg ℝ ∞ φ)
    (hc : Qi φ) (hs : tsupport φ ⊆ O) :
    (∫ z in O, ∑ i, ∑ j, as3 g e z i j *
      bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u z *
      fderiv ℝ φ z (EuclideanSpace.single i 1)) =
      ∫ z in O, g.zR e z * f (e z) * φ z := by
  have hs' : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω :=
    fun z hz => ⟨hKs (hOK (hs hz)), hOΩ (mem_image_of_mem e (hs hz))⟩
  have hcompact := tnN e he hei hK hKs u f adR
    hφ hc hs' (hs.trans hOK)
  have hleft : (∫ z in K, ∑ i, ∑ j, as3 g e z i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1) u z *
      fderiv ℝ φ z (EuclideanSpace.single i 1)) =
      ∫ z in O, ∑ i, ∑ j, as3 g e z i j *
        bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u z *
        fderiv ℝ φ z (EuclideanSpace.single i 1) := by
    calc
      _ = ∫ z in O, ∑ i, ∑ j, as3 g e z i j *
          bl6 e he hei hK hKs (EuclideanSpace.single j 1) u z *
          fderiv ℝ φ z (EuclideanSpace.single i 1) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hOK
        intro z hz
        have hd (i : Fin n) : fderiv ℝ φ z (EuclideanSpace.single i 1) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
            (fun ht => hz.2 (hs (tsupport_fderiv_apply_subset ℝ _ ht)))
        simp only [hd, mul_zero, Finset.sum_const_zero]
      _ = _ := by
        have hae : ∀ᵐ z ∂volume.restrict O, ∀ j : Fin n,
            bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u z =
              bl6 e he hei hK hKs (EuclideanSpace.single j 1) u z := by
          apply ae_all_iff.mpr
          intro j
          exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
            (by simpa only [one_smul] using Measure.restrict_mono hOK (le_refl volume)) _
        apply integral_congr_ae
        filter_upwards [hae] with z hz
        simp only [hz]
  have hright : (∫ z in K, g.zR e z * f (e z) * φ z) =
      ∫ z in O, g.zR e z * f (e z) * φ z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hOK
    intro z hz
    simp only [image_eq_zero_of_notMem_tsupport (fun ht => hz.2 (hs ht)), mul_zero]
  rw [hleft, hright] at hcompact
  exact hcompact
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qp M] [Qw M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
variable (D : aO g) (Ω : Set M) (hn : 0 < n)
  (hΩ : IsOpen Ω) (hc : Qm (closure Ω))
def fGE (i : a5g D Ω) : ℝ≥0 :=
  ⟨eigenvalue D Ω i, n7U D Ω hn hΩ hc i⟩
def bEY (t : ℝ≥0) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] Lp ℝ 2 (g.e6.restrict Ω) :=
  Poincare.Analysis.Dirichlet.Spectral.aKK (aWc D Ω hn hΩ hc)
    (fGE D Ω hn hΩ hc) t
@[simp] theorem aeZE :
    bEY D Ω hn hΩ hc 0 = ContinuousLinearMap.id ℝ _ :=
  Poincare.Analysis.Dirichlet.Spectral.hD7 _ _
theorem hA8 (t : ℝ≥0) :
    IsSelfAdjoint (bEY D Ω hn hΩ hc t) :=
  Poincare.Analysis.Dirichlet.Spectral.tmR _ _ _
theorem n8R (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    Qt (fun t : ℝ≥0 => bEY D Ω hn hΩ hc t f) :=
  Poincare.Analysis.Dirichlet.Spectral.tmS _ _ _
end PoincareMT.aO.Dirichlet
end
end
section
open Set MeasureTheory Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qp M] [Qw M] [T3Space M]
  [Qe (Qa ℝ (Fin (n + 1))) M]
  [Qk (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M}
  (D : aO g)
  {f : M → ℝ} (hf : Qu (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
include hreg in
omit [Qp M] [Qw M] [T3Space M] in
private theorem kVF (x : M) (hx : x ∈ U) : 0 < D.aiZ f x := by
  have h := (g.b8S f x).mpr (hreg x hx)
  exact Real.sqrt_pos.mp h
theorem tzi
    {h : M → ℝ} (hh : Qu (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (hc : Qi h) (hs : tsupport h ⊆ U)
    {η : ℝ → ℝ} (hη : Qg ℝ ∞ η) :
    (∫ c, η c * ∫ z, D.dlB f h (aai f U c z)
      ∂g.awL hf U hreg c) =
      -(∫ c, deriv η c * ∫ z, h (aai f U c z)
        ∂g.awL hf U hreg c) := by
  let s := fun x => g.cV x (g.gradient f x)
  let φ := fun x => η (f x) * h x
  have hq (x : M) (hx : x ∈ tsupport h) : 0 < D.aiZ f x :=
    D.kVF U hreg x (hs hx)
  have hφ : Qu (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ φ :=
    (hη.contMDiff.comp hf).mul hh
  have hφs : tsupport φ ⊆ tsupport h := tsupport_mul_subset_right
  have hφc : Qi φ := hc.mul_left
  have hp := D.kVD hf hh hq
  have hpc := D.kVC (f := f) hc
  have hps := (D.joo f h).trans hs
  have hi := D.tzj hφ hf hφc (fun x hx => hq x (hφs hx))
  have heq (x : M) :
      φ x * D.a3M f x +
        g.inner x (D.gradient φ x) (D.gradient f x) / Real.sqrt (D.aiZ f x) =
      η (f x) * D.dlB f h x * s x + deriv η (f x) * h x * s x := by
    by_cases hx : x ∈ tsupport h
    · have hqx := hq x hx
      rw [D.ocO hf x hqx]
      rw [show φ = fun y => (η ∘ f) y * h y from rfl,
        D.biq ((hη.contMDiff.comp hf x).mdifferentiableAt (by simp))
          ((hh x).mdifferentiableAt (by simp)),
        D.cx0 ((hf x).mdifferentiableAt (by simp))
          (hη.differentiable (by simp) (f x))]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        Function.comp_apply]
      change _ = η (f x) * _ * Real.sqrt (D.aiZ f x) +
        deriv η (f x) * h x * Real.sqrt (D.aiZ f x)
      change η (f x) * h x * D.a3M f x +
        (η (f x) * g.inner x (D.gradient h x) (D.gradient f x) +
          h x * (deriv η (f x) * D.aiZ f x)) / Real.sqrt (D.aiZ f x) = _
      have yT := Real.sq_sqrt hqx.le
      have hsne := (Real.sqrt_pos.2 hqx).ne'
      field_simp
      linear_combination -(η (f x) * g.inner x (D.gradient h x) (D.gradient f x) +
        h x * deriv η (f x) * D.aiZ f x) * yT
    · rw [D.kVB hx,
        D.bVB (fun h => hx (hφs h))]
      simp [φ, image_eq_zero_of_notMem_tsupport hx]
  simp_rw [heq] at hi
  have hsi := g.cqP hf
  have hpi : Integrable (fun x => η (f x) * D.dlB f h x * s x)
      g.e6 :=
    (((hη.continuous.comp hf.continuous).mul hp.continuous).mul hsi).integrable_of_hasCompactSupport
      hpc.mul_left.mul_right
  have hhi : Integrable (fun x => deriv η (f x) * h x * s x) g.e6 :=
    ((((hη.continuous_deriv (by simp)).comp hf.continuous).mul hh.continuous).mul hsi).integrable_of_hasCompactSupport
      hc.mul_left.mul_right
  rw [integral_add hpi hhi] at hi
  rw [← g.jon hf U hreg hp.continuous hpc hps hη.continuous,
    ← g.jon hf U hreg hh.continuous hc hs
      (hη.continuous_deriv (by simp))]
  exact eq_neg_of_add_eq_zero_left hi
theorem kVE
    {h : M → ℝ} (hh : Qu (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (hc : Qi h) (hs : tsupport h ⊆ U) (t : ℝ) :
    Qf (fun c => ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c)
      (∫ z, D.dlB f h (aai f U t z)
        ∂g.awL hf U hreg t) t := by
  let p := fun c => ∫ z, D.dlB f h (aai f U c z)
    ∂g.awL hf U hreg c
  let q := fun c => ∫ z, h (aai f U c z)
    ∂g.awL hf U hreg c
  have hp : Qt p := g.eHh hf U hreg
    (D.kVD hf hh (fun x hx => D.kVF U hreg x (hs hx))).continuous
    (D.kVC hc) ((D.joo f h).trans hs)
  have hq : Qt q := g.eHh hf U hreg hh.continuous hc hs
  have heq : q =ᶠ[𝓝 t] fun x => (∫ c in t..x, p c) + q t := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (t - 1) (t + 1) by constructor <;> linarith)]
      with x hx
    have avp := Poincare.Analysis.crZ.tzk
      hp.continuousOn hq.continuousOn
      (fun η hη _ _ => D.tzi hf U hreg hh hc hs hη)
      (show t ∈ Ioo (t - 1) (t + 1) by constructor <;> linarith) hx
    exact (sub_eq_iff_eq_add.mp avp.symm)
  exact ((intervalIntegral.integral_hasDerivAt_right
    (hp.intervalIntegrable t t) (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt).add_const
      (q t)).congr_of_eventuallyEq heq
include D in
theorem tzh
    {h : M → ℝ} (hh : Qu (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (hc : Qi h) (hs : tsupport h ⊆ U) :
    Qg ℝ ∞ (fun c => ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing h with
  | zero =>
      exact contDiff_zero.mpr (g.eHh hf U hreg hh.continuous hc hs)
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t => (D.kVE hf U hreg hh hc hs t).differentiableAt,
        by simp, ?_⟩
      have hd : deriv (fun c => ∫ z, h (aai f U c z)
          ∂g.awL hf U hreg c) =
          fun c => ∫ z, D.dlB f h (aai f U c z)
            ∂g.awL hf U hreg c :=
        funext fun t => (D.kVE hf U hreg hh hc hs t).deriv
      rw [hd]
      exact ih (D.kVD hf hh
        (fun x hx => D.kVF U hreg x (hs hx)))
        (D.kVC hc) ((D.joo f h).trans hs)
end PoincareMT.aO
end
section
noncomputable section
open scoped Topology ContDiff
namespace PoincareMT.q6
open ah8 aRH
variable {P E : Type*}
  [Qh P] [Qr ℝ P]
  [Qh E] [Qr ℝ E]
theorem nU8
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {u V : P → E} (p d : P)
    (hB : Qn ℝ B (u p))
    (lV : cOJ B Γ (u p))
    (a8J : ∀ a b, B (u p) a b = B (u p) b a)
    (bHS : ∀ a b, Γ (u p) a b = Γ (u p) b a) :
    Qf
      (fun s : ℝ => (1 / 2 : ℝ) *
        B (u p + s • V p) (fderiv ℝ u p d + s • fderiv ℝ V p d)
          (fderiv ℝ u p d + s • fderiv ℝ V p d))
      (B (u p) (aco Γ u V d p) (fderiv ℝ u p d)) 0 := by
  have hu : Qf (fun s : ℝ => u p + s • V p) (V p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V p)).const_add (u p)
  have hv : Qf
      (fun s : ℝ => fderiv ℝ u p d + s • fderiv ℝ V p d)
      (fderiv ℝ V p d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ V p d)).const_add
      (fderiv ℝ u p d)
  have hB' : HasFDerivAt B (fderiv ℝ B (u p)) (u p + (0 : ℝ) • V p) := by
    simpa using hB.hasFDerivAt
  have hcoef := hB'.comp_hasDerivAt (l := B)
    (f := fun s : ℝ => u p + s • V p) 0 hu
  have h := ((hcoef.clm_apply hv).clm_apply hv).const_mul (1 / 2 : ℝ)
  convert! h using 1
  simp only [Function.comp_apply, zero_smul, add_zero, bp4, map_add,
    add_apply]
  rw [lV (V p) (fderiv ℝ u p d) (fderiv ℝ u p d)]
  rw [bHS (V p), a8J (fderiv ℝ u p d),
    a8J (fderiv ℝ u p d)]
  ring
end PoincareMT.q6
end
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT
namespace RiemannianMetric
noncomputable def aFI (n : ℕ) :
    RiemannianMetric n (Qa ℝ (Fin n)) :=
  { riemannianMetricVectorSpace (Qa ℝ (Fin n)) with
    contMDiff := (riemannianMetricVectorSpace
      (Qa ℝ (Fin n))).contMDiff.of_le le_top }
@[simp] lemma a8E {n : ℕ} (x v w : EuclideanSpace ℝ (Fin n)) :
    (aFI n).inner x v w = inner ℝ v w := rfl
@[simp] lemma dMG {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) :
    (aFI n).cV x v = ‖v‖ := by
  simp only [cV, a8E, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]
@[simp] lemma nPG {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    abq.aaZ (aFI n).jd x =
      0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change (innerSL ℝ).inverse (asL
    (fderiv ℝ (fun _ : Qa ℝ (Fin n) => innerSL ℝ) x) v w) = 0
  simp [asL]
end RiemannianMetric
namespace aO
variable {n : ℕ} (D : aO (RiemannianMetric.aFI n))
lemma kKi
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Ql ℝ ∞ f x) (v w : Qa ℝ (Fin n)) :
    D.k8 f x v w = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [D.cOA hf,
    RiemannianMetric.nPG]
  simp
lemma nR1
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Ql ℝ ∞ f x) :
    D.laplacian f x = ∑ i, fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have hfm : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x := contMDiffAt_iff_contDiffAt.mpr hf
  rw [D.kKj hfm
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [← D.kKi hf, D.aHf hfm]
  change ((EuclideanSpace.basisFun (Fin n) ℝ).repr
    (D.connection (D.gradient f) x (EuclideanSpace.basisFun (Fin n) ℝ i))) i = _
  rw [RiemannianMetric.a8E, EuclideanSpace.inner_basisFun_real]
  rfl
end aO
end PoincareMT
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter
open Poincare.Geometry.Riemannian.Convexity
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
noncomputable def aBx
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (f : M → ℝ) (x : M) : Qd (𝓡 n) x :=
  (g.inner x (D.gradient f x) (D.gradient f x))⁻¹ • D.gradient f x
private theorem nSi
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (f : M → ℝ) (x : M) :
    D.aBx f x = -fDL D f x := by
  simp only [aBx, fDL, neg_smul, neg_neg]
private theorem sH3
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : l ≤ g.cV x (D.gradient f x))
    (v : Qd (𝓡 n) x) (hv : mvfderiv (𝓡 n) f x v = 0)
    (agQ : D.k8 f x v v ≤ H * g.inner x v v) :
    g.inner x (D.connection (D.aBx f) x v) v ≤
      (H / l ^ 2) * g.inner x v v := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hq : l ^ 2 ≤ g.inner x (D.gradient f x) (D.gradient f x) := by
    change l ^ 2 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
    rw [real_inner_self_eq_norm_sq]
    exact (sq_le_sq₀ hl.le (norm_nonneg _)).mpr oR
  have hqpos := (sq_pos_of_pos hl).trans_le hq
  have aaL := (D.aH7 hf).mdifferentiableAt (by simp)
  have hpair : Qy (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x :=
    aaL.inner_bundle aaL
  have hinv : Qy (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (g.inner y (D.gradient f y) (D.gradient f y))⁻¹) x :=
    (differentiableAt_inv hqpos.ne').mdifferentiableAt.comp x hpair
  unfold aBx
  rw [nSj D hf hinv v hv]
  calc
    _ = D.k8 f x v v / g.inner x (D.gradient f x) (D.gradient f x) := by ring
    _ ≤ (H * g.inner x v v) / g.inner x (D.gradient f x) (D.gradient f x) :=
      div_le_div_of_nonneg_right agQ hqpos.le
    _ = (H / g.inner x (D.gradient f x) (D.gradient f x)) * g.inner x v v := by ring
    _ ≤ (H / l ^ 2) * g.inner x v v :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hH (sq_pos_of_pos hl) hq)
        (show 0 ≤ inner ℝ v v from real_inner_self_nonneg)
private theorem sH4
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g) {f : Qa ℝ (Fin n) → ℝ}
    {γ : ℝ → Qa ℝ (Fin n)} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (γ t))
    (l7 : ∀ t ∈ Icc a b,
      g.inner (γ t) (D.gradient f (γ t)) (D.gradient f (γ t)) ≠ 0)
    (hγ : ∀ t ∈ Icc a b, Qf γ (D.aBx f (γ t)) t) :
    ∀ t ∈ Icc a b, f (γ t) = f (γ a) + (t - a) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) : Qf (f ∘ γ) 1 t := by
    have hcomp := ((contMDiffAt_iff_contDiffAt.mp (hf t ht)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have he : mvfderiv (𝓡 n) f (γ t) (D.aBx f (γ t)) = 1 := by
      simp only [aBx, map_smul, smul_eq_mul, ← D.aha]
      exact inv_mul_cancel₀ (l7 t ht)
    have he' : fderiv ℝ f (γ t) (D.aBx f (γ t)) = 1 := by
      simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace] at he
      convert! he using 1
    exact hcomp.congr_deriv he'
  have hl (t : ℝ) : Qf (fun s => f (γ a) + (s - a)) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_add (f (γ a))
  exact eq_of_has_deriv_right_eq
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t _ => (hl t).hasDerivWithinAt)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t _ => (hl t).continuousAt.continuousWithinAt) (by simp)
theorem sH5
    {n : ℕ} {g : PoincareMT.RiemannianMetric n (Qa ℝ (Fin n))}
    (D : PoincareMT.aO g)
    {f : Qa ℝ (Fin n) → ℝ} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hf : Qc ℝ ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qa ℝ (Fin n),
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    ∃ (V : Set (Qa ℝ (Fin n))) (δ : ℝ)
      (Φ : ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ 0 < δ ∧
      Qc ℝ ∞ Φ (Ioo (-δ) δ ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, ∀ t ∈ Ioo (-δ) δ, Φ (t, y) ∈ U ∧
        Qf (fun s => Φ (s, y)) (D.aBx f (Φ (t, y))) t) ∧
      ∀ y ∈ V, ∀ t ∈ Ico 0 δ,
        f (Φ (t, y)) = f y + t ∧
        ∀ v : Qa ℝ (Fin n), mvfderiv (𝓡 n) f y v = 0 →
          g.inner (Φ (t, y)) (fderiv ℝ (fun z => Φ (t, z)) y v)
            (fderiv ℝ (fun z => Φ (t, z)) y v) ≤
          g.inner y v v * Real.exp (2 * (H / l ^ 2) * t) := by
  let : Bundle.RiemannianBundle
      (Qd (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have l7 (y : Qa ℝ (Fin n)) (hy : y ∈ U) :
      0 < g.inner y (D.gradient f y) (D.gradient f y) := by
    change 0 < inner ℝ (D.gradient f y) (D.gradient f y)
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (hl.trans_le (oR y hy))
  obtain ⟨V, δ, q, hV, hxV, hVU, hδ, hq, oC, an1⟩ :=
    sH6 D hU hf
      (fun y hy => (l7 y hy).ne') hx
  let Φ : ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun p => q (-p.1, p.2)
  have hneg (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : -t ∈ Ioo (-δ) δ := by
    constructor <;> linarith [ht.1, ht.2]
  have hΦ : Qc ℝ ∞ Φ (Ioo (-δ) δ ×ˢ V) :=
    hq.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn
      (fun p hp => ⟨hneg p.1 hp.1, hp.2⟩)
  have hΦ0 (y : Qa ℝ (Fin n)) (hy : y ∈ V) : Φ (0, y) = y := by
    simpa only [Φ, neg_zero] using oC y hy
  have eH8 (y : Qa ℝ (Fin n)) (hy : y ∈ V)
      (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      Φ (t, y) ∈ U ∧ Qf (fun s => Φ (s, y))
        (D.aBx f (Φ (t, y))) t := by
    refine ⟨(an1 y hy (-t) (hneg t ht)).1, ?_⟩
    have hd := (an1 y hy (-t) (hneg t ht)).2.scomp t ((hasDerivAt_id t).neg)
    simpa only [Φ, Function.comp_def, neg_smul, one_smul,
      nSi] using hd
  have oW (y : Qa ℝ (Fin n)) (hy : y ∈ V)
      (t : ℝ) (ht : t ∈ Ico 0 δ) : f (Φ (t, y)) = f y + t := by
    have hsub : Icc (0 : ℝ) t ⊆ Ioo (-δ) δ := fun s hs =>
      ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
    have he := sH4 D
      (fun s hs => contMDiffAt_iff_contDiffAt.mpr
        (hf.contDiffAt (hU.mem_nhds (eH8 y hy s (hsub hs)).1)))
      (fun s hs => (l7 _ (eH8 y hy s (hsub hs)).1).ne')
      (fun s hs => (eH8 y hy s (hsub hs)).2) t ⟨ht.1, le_rfl⟩
    simpa only [hΦ0 y hy, sub_zero] using he
  refine ⟨V, δ, Φ, hV, hxV, hVU, hδ, hΦ, hΦ0, eH8, ?_⟩
  intro y hy t ht
  refine ⟨oW y hy t ht, ?_⟩
  intro v hv
  have hsub : Icc (0 : ℝ) t ⊆ Ioo (-δ) δ := fun s hs =>
    ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
  have eH9 : Icc (0 : ℝ) t ⊆ Ico 0 δ := fun s hs =>
    ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hqs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : Ql ℝ ∞ Φ (s, y) :=
    hΦ.contDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hsub hs, hy⟩)
  let w := fun s => fderiv ℝ (fun z => Φ (s, z)) y v
  have aks (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      mvfderiv (𝓡 n) f (Φ (s, y)) (w s) = 0 := by
    have he : (fun z => f (Φ (s, z))) =ᶠ[𝓝 y] fun z => f z + s := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact oW z hz s (eH9 hs)
    have hqd : Qn ℝ (fun z => Φ (s, z)) y :=
      ((hqs s hs).differentiableAt (by simp)).comp y
        (differentiableAt_const s |>.prodMk differentiableAt_id)
    have hfd := (hf.contDiffAt (hU.mem_nhds (eH8 y hy s (hsub hs)).1)).differentiableAt
      (by simp)
    have hfy := (hf.contDiffAt (hU.mem_nhds (hVU hy))).differentiableAt (by simp)
    have hleft := hfd.hasFDerivAt.comp y hqd.hasFDerivAt
    have hright := hfy.hasFDerivAt.add_const s
    have heq := congrArg (fun A => A v) (hleft.unique (hright.congr_of_eventuallyEq he))
    have heq' : mvfderiv (𝓡 n) f (Φ (s, y)) (w s) = mvfderiv (𝓡 n) f y v := by
      simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
      convert! heq using 1
    exact heq'.trans hv
  let L := fun s => g.inner (Φ (s, y)) (w s) (w s)
  let L' := fun s => 2 * g.inner (Φ (s, y))
    (D.connection (D.aBx f) (Φ (s, y)) (w s)) (w s)
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : Qf L (L' s) s := by
    have dMJ : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (Φ (s, y)) :=
      contMDiffAt_iff_contDiffAt.mpr
        (hf.contDiffAt (hU.mem_nhds (eH8 y hy s (hsub hs)).1))
    have sH7 := (l7 _ (eH8 y hy s (hsub hs)).1).ne'
    have aaL : Qn ℝ (D.aBx f) (Φ (s, y)) := by
      have heq : D.aBx f = fun z => -fDL D f z := by
        funext z
        exact nSi D f z
      rw [heq]
      exact (sH8 D dMJ sH7).neg
    apply nSk D (hqs s hs) aaL
    filter_upwards [hV.mem_nhds hy] with z hz
    exact (eH8 z hz s (hsub hs)).2
  have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) t) :
      L' s ≤ -2 * (-(H / l ^ 2)) * L s := by
    have hs' : s ∈ Icc (0 : ℝ) t := ⟨hs.1, hs.2.le⟩
    have hloc := (eH8 y hy s (hsub hs')).1
    have hh := sH3 D
      (contMDiffAt_iff_contDiffAt.mpr (hf.contDiffAt (hU.mem_nhds hloc)))
      hl hH (oR _ hloc) (w s) (aks s hs') (agQ _ hloc _ (aks s hs'))
    dsimp only [L, L']
    linarith
  have uj := sH9
    (q := L) (q' := L') (c := -(H / l ^ 2))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s ⟨hs.1, hs.2.le⟩) hbound t ⟨ht.1, le_rfl⟩
  have he : (fun z => Φ (0, z)) =ᶠ[𝓝 y] id := by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact hΦ0 z hz
  have hzero : w 0 = v := by
    dsimp only [w]
    rw [he.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  dsimp only [L] at uj
  rw [hzero, hΦ0 y hy] at uj
  simpa only [w, sub_zero, mul_neg, neg_mul, neg_neg] using uj
end PoincareMT.aO
end
end
section
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sIr (D : aO g)
    {e : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U)
    (he : ∀ y ∈ U, Qq (𝓡 n) (𝓡 n) ∞ e y)
    (hi : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e x))
    (v w : Qa ℝ (Fin n)) :
    D.k8 f (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) =
      fderiv ℝ (fderiv ℝ (f ∘ e)) x v w -
        fderiv ℝ (f ∘ e) x
          (abq.aaZ (g.c7 e) x v w) := by
  obtain ⟨gE, DE, V, hVo, hxV, _, hE⟩ :=
    RiemannianMetric.aIZ hU hx
      (g.c7 e)
      (fun y hy => (g.aii (he y hy)).contDiffWithinAt)
      (fun y _ b d => g.symm _ _ _)
      (fun y hy b hb => by
        apply g.pos (e y)
        intro hzero
        apply hb
        apply (hi y hy).injective
        rw [map_zero]
        exact hzero)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 e := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible :=
    (hU.eventually_mem hx).mono fun y hy => hi y hy
  have d7 : ∀ᶠ y in 𝓝 x, ∀ b d : Qa ℝ (Fin n),
      gE.inner y b d = g.inner (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y b) (mfderiv (𝓡 n) (𝓡 n) e y d) := by
    filter_upwards [heq] with y hy b d
    exact congrArg (fun B => B b d) hy
  have hΓ : abq.aaZ gE.jd x =
      abq.aaZ (g.c7 e) x := by
    simp only [abq.aaZ, heq.self_of_nhds, heq.fderiv_eq]
  rw [← DE.cx3 D (he x hx) hinv d7 hf,
    DE.cOA
      (contMDiffAt_iff_contDiffAt.mp (hf.comp x (he x hx))), hΓ]
theorem gmn (D : aO g) {f : M → ℝ} (a : M)
    {x : Qa ℝ (Fin n)} (hx : x ∈ (extChartAt (𝓡 n) a).target)
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ((extChartAt (𝓡 n) a).symm x))
    (v w : Qa ℝ (Fin n)) :
    D.k8 f ((extChartAt (𝓡 n) a).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm x v)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm x w) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 n) a).symm)) x v w -
        fderiv ℝ (f ∘ (extChartAt (𝓡 n) a).symm) x
          (abq.aaZ
            (g.c7 (extChartAt (𝓡 n) a).symm) x v w) := by
  let c := extChartAt (𝓡 n) a
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Qq (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  exact D.sIr (isOpen_extChartAt_target a) hc hi hx hf v w
end PoincareMT.aO
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
open Dirichlet
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qp M] [Qw M]
  [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sVp
    (D : aO g) (hn : 0 < n) {f : M → ℝ} (hf : Qt f)
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal)
    (aaj : ∀ ψ : M → ℝ, Qu (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ →
      Qi ψ → (∫ y, f y * D.laplacian ψ y ∂g.e6) = 0) :
    Qu (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := by
  intro a
  obtain ⟨r, hr, hball, enB, p, hp, hpartial⟩ :=
    g.sVq zO a
  let e := (chartAt (Qa ℝ (Fin n)) a).symm
  let O := Metric.ball (extChartAt (𝓡 n) a a) r
  have hO : IsOpen O := Metric.isOpen_ball
  have hOs : O ⊆ e.source := by
    simpa only [O, e, OpenPartialHomeomorph.symm_source,
      extChartAt_target, modelWithCornersSelf_coe_symm,
      modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] using hball
  have he : Qj (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
  have hei : Qj (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
  have hcont : Qs (fun x => f (e x)) O :=
    hf.comp_continuousOn (e.continuousOn.mono hOs)
  have hsmooth : Qc ℝ ∞ (fun x => f (e x)) O := by
    refine Poincare.Analysis.Elliptic.sVr
      hn hO (as3 g e)
      (fun i j => (b4z e he hei i j).mono hOs)
      ?_ (fun x => f (e x)) hcont p enB hp hpartial ?_
    · intro x hx
      apply Matrix.PosDef.of_dotProduct_mulVec_pos
      · ext i j
        exact eIf e he hei (hOs hx) j i
      · intro v hv
        have hv' : (WithLp.toLp 2 v : Qa ℝ (Fin n)) ≠ 0 := by
          intro hz
          apply hv
          exact congrArg WithLp.ofLp hz
        have hpos := eIg (g := g) e he hei (hOs hx)
          (WithLp.toLp 2 v) hv'
        simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
          Finset.mul_sum, PiLp.toLp_apply, mul_left_comm, mul_comm, mul_assoc] using hpos
    · intro φ hφ hc hs
      exact D.sVo
        hf aaj e he hei hOs hφ hc hs
  rw [contMDiffAt_iff_source]
  simpa only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ,
    extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, e] using
    (hsmooth.contDiffAt (hO.mem_nhds (Metric.mem_ball_self hr))).contMDiffAt
theorem sVs
    (D : aO g) (hn : 0 < n) {f : M → ℝ} (hf : Qt f)
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal)
    (aaj : ∀ ψ : M → ℝ, Qu (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ →
      Qi ψ → (∫ y, f y * D.laplacian ψ y ∂g.e6) = 0) :
    Qu (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, D.laplacian f x = 0 := by
  have hs := D.sVp hn hf zO aaj
  refine ⟨hs, fun x => ?_⟩
  exact ji7 isOpen_univ hs.contMDiffOn
    (fun ψ => aaj ψ ψ.smooth ψ.hasCompactSupport) x (mem_univ x)
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT
namespace Poincare.l9.Realization
noncomputable def ma5 {n : ℕ} {X : Type u} [Qb X]
    [T2Space X] [SecondCountableTopology X] (A : apE n X) :
    bDt A where
  oZ := dV5
  foR := qkV
  e9 := bYd A
  slices := eXX A
  cga := ezj A
  ic6 := fun _ _ ↦ rfl
  ic5 := deP A
  dnp := fun b ↦ mnL (ezj A b)
  jZf := qkW A
  dV4 := fun b t ht ↦ cKJ (A.box b) t ht
  mnH := fun _ _ _ _ ↦ rfl
  j4w := iGk A
  mnI := zpu A
  jZc := fun L t ↦ ⟨zpv A L t⟩
  mnJ := zpw (bYd A)
  compatible := j4x.{u, u} A
  fNs := j4x.{u, 0} A
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Topology
universe u
open PoincareMT
namespace Poincare.l9.Realization
noncomputable def zpt {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [Nonempty M]
    (g : ℝ → RiemannianMetric n M) (I : mO)
    (hg : RiemannianMetric.ahF g I.domain) :
    aYX g I where
  oZ := dV5
  e9 := bYd (bDF g I hg)
  slices := eXX (bDF g I hg)
  aLW := drN g I hg
  c0K := fun _ ↦ rfl
  mfa := qlF g I hg
  amx := eX0 g I hg
  bIM := fun _ ↦ rfl
  aGg := zqH g I hg
  dQ4 := rfl
  ag2 := fqr g I hg
  b1d := fun _ _ ↦ rfl
  dBx := zqI g I hg
  compatible := j4x.{u, u} (bDF g I hg)
  fNs := j4x.{u, 0} (bDF g I hg)
end Poincare.l9.Realization
end
section
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding
variable {E M : Type*} [Qh E] [Qr Real E]
  [FiniteDimensional Real E] [Qb M]
omit [Qr Real E] [FiniteDimensional Real E] in
private theorem zH7
    (q : E × Real → M) (hq : Qt q) {L : Set E} (hL : Qm L)
    {W : Set M} (hW : IsOpen W) (hzero : ∀ x ∈ L, q (x, 0) ∈ W) :
    ∃ δ : Real, 0 < δ ∧ δ < 1 ∧
      ∀ x ∈ L, ∀ t ∈ Icc (0 : Real) δ, q (x, t) ∈ W := by
  have hLW : L ×ˢ {0} ⊆ q ⁻¹' W := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact hzero x hx
  obtain ⟨U, V, _, hV, hLU, h0V, hUV⟩ :=
    generalized_tube_lemma hL isCompact_singleton (hW.preimage hq) hLW
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  refine ⟨min r (1 / 2), lt_min hr (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro x hx t ht
  apply hUV
  refine ⟨hLU hx, hrV ?_⟩
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2.trans (min_le_left _ _)
private def mto :
    Qv 𝓘(Real, E × Real) 𝓘(Real, E × Real) (E × Real) (E × Real) ∞ where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff
variable {H A : Type*} [Qh A] [Qr Real A]
  [Qb H] [Qe H M] [T2Space M]
  {I : ModelWithCorners Real A H}
theorem zH8
    (C : Opens M) (e : Qv I 𝓘(Real, E × Real) C (E × Real) ∞)
    {B D W O : Set M} (hB : Qm B) (hW : IsOpen W) (hO : IsOpen O)
    (abC : B ∩ C = (fun p => (e.symm p : M)) ''
      {p : E × Real | 0 ≤ p.2 ∧ p.2 ≤ 1})
    (hzero : D ∩ C = (fun p => (e.symm p : M)) '' {p : E × Real | p.2 = 0})
    (u6 : B \ C ⊆ D) (hDW : D ⊆ W) (hBO : B ⊆ O) :
    ∃ a : E → Real, Qg Real ∞ a ∧ Qi a ∧
      (∀ x, -1 < a x ∧ a x ≤ 0) ∧
      ∃ K : Set M, Qm K ∧ K ⊆ O ∧ Disjoint K D ∧
        ∃ F : Qv I I M M ∞,
          (∀ x ∉ K, F x = x) ∧ F '' B ⊆ B ∩ W ∧
          ∃ G : Qv 𝓘(Real, E × Real) 𝓘(Real, E × Real)
              (E × Real) (E × Real) ∞,
            (∀ p, (G p).1 = p.1) ∧
            (∀ x, G (x, 0) = (x, 0)) ∧
            (∀ x, G (x, 1) = (x, 1 + a x)) ∧
            (∀ p, F (e.symm p : M) = (e.symm (G p) : M)) := by
  let q : E × Real → M := fun p => (e.symm p : M)
  have hq : Qt q := continuous_subtype_val.comp e.symm.continuous
  have bMZ : Function.Injective q := Subtype.val_injective.comp e.symm.injective
  have hqB (p : E × Real) (hp : 0 ≤ p.2 ∧ p.2 ≤ 1) : q p ∈ B :=
    (show q p ∈ B ∩ C from abC.symm ▸ mem_image_of_mem q hp).1
  have hqD (x : E) : q (x, 0) ∈ D :=
    (show q (x, 0) ∈ D ∩ C from
      hzero.symm ▸ mem_image_of_mem q (show (x, (0 : Real)).2 = 0 from rfl)).1
  obtain ⟨χ, hχ, hχc, bn7, _, awy, _⟩ :=
    qpP C e.toHomeomorph hB hW abC (u6.trans hDW)
  obtain ⟨δ, hδ, hδ1, cQ⟩ :=
    zH7 q hq hχc hW (fun x _ => hDW (hqD x))
  let a : E → Real := fun x => (δ - 1) * χ x
  have ha : Qg Real ∞ a := contDiff_const.mul hχ
  have hac : Qi a := hχc.mul_left
  have bzQ (x : E) : δ - 1 ≤ a x ∧ a x ≤ 0 := by
    have hx := bn7 x
    dsimp [a]
    constructor
    · simpa only [mul_one] using
        mul_le_mul_of_nonpos_left hx.2 (sub_nonpos.mpr hδ1.le)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ1.le) hx.1
  let e' := e.trans (mto (E := E)).symm
  let q' : E × Real → M := fun p => (e'.symm p : M)
  have hq' (p : E × Real) : q' p = q (p.1, p.2 + 1) := rfl
  have iHh : Qt q' := continuous_subtype_val.comp e'.symm.continuous
  let U : Set (E × Real) := q' ⁻¹' O ∩ {p | 0 < p.2 + 1}
  have hU : IsOpen U := (hO.preimage iHh).inter
    (isOpen_lt continuous_const (continuous_snd.add continuous_const))
  have htrace (x : E) (_ : x ∈ tsupport a) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      (x, t * a x) ∈ U := by
    have hx := bzQ x
    have nW : δ ≤ t * a x + 1 := by
      have hh := mul_le_mul_of_nonpos_right ht.2 hx.2
      linarith [hx.1]
    have apz : t * a x + 1 ≤ 1 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hx.2]
    exact ⟨hBO (hqB _ ⟨hδ.le.trans nW, apz⟩), hδ.trans_le nW⟩
  obtain ⟨K₀, hK₀, eAc, G, cvQ, atp, eYk, _⟩ :=
    mp4 a ha hac hU htrace
  have eeH (x : E) : G (x, -1) = (x, -1) := by
    apply atp
    intro hx
    have hpos := (eAc hx).2
    norm_num at hpos
  have hmono (x : E) : Monotone (fun z : Real => (G (x, z)).2) :=
    (fqV G.toHomeomorph cvQ hK₀ atp x).monotone
  let K : Set M := q' '' K₀
  have hK : Qm K := hK₀.image iHh
  have hKO : K ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (eAc hp).1
  have hKC : K ⊆ C := by
    rintro _ ⟨p, _, rfl⟩
    exact (e'.symm p).property
  have hKD : Disjoint K D := by
    apply disjoint_left.mpr
    rintro y ⟨p, hp, rfl⟩ hy
    obtain ⟨z, hz, he⟩ :=
      (show q' p ∈ q '' {p : E × Real | p.2 = 0} from
        hzero ▸ ⟨hy, (e'.symm p).property⟩)
    have he' : z = (p.1, p.2 + 1) := bMZ he
    have ju : p.2 + 1 = 0 := by
      change z.2 = 0 at hz
      simpa only [he'] using hz
    exact (ne_of_gt (eAc hp).2) ju
  let f : Qv I I C C ∞ := (e'.trans G).trans e'.symm
  have byU (x : C) (hx : (x : M) ∉ K) : f x = x := by
    have hn : e' x ∉ K₀ := by
      intro hp
      exact hx ⟨e' x, hp, by simp [q']⟩
    change e'.symm (G (e' x)) = x
    rw [atp _ hn, e'.symm_apply_apply]
  obtain ⟨F, hF, arE⟩ :=
    Diffeomorph.fZg C f hK hKC byU
  have jU (p : E × Real) : F (q' p) = q' (G p) := by
    rw [hF]
    change (e'.symm (G (e' (e'.symm p))) : M) = (e'.symm (G p) : M)
    rw [e'.apply_symm_apply]
  let G' := ((mto (E := E)).symm.trans G).trans (mto (E := E))
  have hG' (p : E × Real) :
      G' p = ((G (p.1, p.2 - 1)).1, (G (p.1, p.2 - 1)).2 + 1) := rfl
  have zH9 (p : E × Real) : (G' p).1 = p.1 := by
    change (G (p.1, p.2 - 1)).1 = p.1
    exact cvQ _
  have kLz (x : E) : G' (x, 0) = (x, 0) := by
    rw [hG']
    simp only [zero_sub, eeH, neg_add_cancel]
  have zIa (x : E) : G' (x, 1) = (x, 1 + a x) := by
    rw [hG']
    simp only [sub_self, eYk, add_comm]
  have bVx (p : E × Real) : F (q p) = q (G' p) := by
    have hqr : q' (p.1, p.2 - 1) = q p := by simp [hq']
    calc
      F (q p) = F (q' (p.1, p.2 - 1)) := congrArg F hqr.symm
      _ = q' (G (p.1, p.2 - 1)) := jU _
      _ = q (G' p) := rfl
  have mtp (x : E) : -1 < a x ∧ a x ≤ 0 :=
    ⟨by linarith [(bzQ x).1], (bzQ x).2⟩
  refine ⟨a, ha, hac, mtp, K, hK, hKO, hKD, F, arE, ?_,
    G', zH9, kLz, zIa, bVx⟩
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyC : y ∈ C
  · obtain ⟨p, hp, rfl⟩ := (show y ∈ q '' {p : E × Real | 0 ≤ p.2 ∧ p.2 ≤ 1}
        from abC ▸ ⟨hy, hyC⟩)
    let r : E × Real := (p.1, p.2 - 1)
    have hqr : q' r = q p := by simp [hq', r]
    rw [← hqr, jU, hq', cvQ]
    have hlo := hmono p.1 (show (-1 : Real) ≤ p.2 - 1 by linarith [hp.1])
    have hhi := hmono p.1 (show p.2 - 1 ≤ 0 by linarith [hp.2])
    change (G (p.1, -1)).2 ≤ (G r).2 at hlo
    change (G r).2 ≤ (G (p.1, 0)).2 at hhi
    rw [eeH] at hlo
    rw [eYk] at hhi
    change -1 ≤ (G r).2 at hlo
    change (G r).2 ≤ a p.1 at hhi
    have ju : 0 ≤ (G r).2 + 1 ∧ (G r).2 + 1 ≤ 1 := by
      have hh := (bzQ p.1).2
      constructor <;> linarith
    have hmem := hqB (p.1, (G r).2 + 1) ju
    refine ⟨hmem, ?_⟩
    by_cases hχp : χ p.1 = 1
    · have hsupport : p.1 ∈ tsupport χ := subset_tsupport χ (by simp [hχp])
      apply cQ p.1 hsupport _ ⟨ju.1, ?_⟩
      dsimp [a] at hhi
      rw [hχp] at hhi
      linarith
    · by_contra hn
      exact hχp (awy (p.1, (G r).2 + 1) ⟨hmem, hn⟩)
  · rw [arE y (fun hk => hyC (hKC hk))]
    exact ⟨hy, hDW (u6 ⟨hy, hyC⟩)⟩
end Poincare.Manifold.kG.Rounding
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem qr0
    {ι : Type*} [Finite ι] {a b : Real} (hab : a ≤ b)
    (f : ι → Real × sphere (0 : Qa Real (Fin 2)) 1 →
      Qa Real (Fin 2))
    (hf : ∀ i, Qu (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ (f i))
    (hemb : ∀ i t, t ∈ Icc a b → _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      (fun p : sphere (0 : Qa Real (Fin 2)) 1 => f i (t, p)))
    (hdisjoint : ∀ t ∈ Icc a b, Function.Injective
      (fun z : ι × sphere (0 : Qa Real (Fin 2)) 1 => f z.1 (t, z.2))) :
    ∃ dQ : Real → Qv (𝓡 2) (𝓡 2)
        (Qa Real (Fin 2)) (Qa Real (Fin 2)) ∞,
      (∀ x, dQ a x = x) ∧
      Qg Real ∞ (fun z : Real × Qa Real (Fin 2) => dQ z.1 z.2) ∧
      (∃ K : Set (Qa Real (Fin 2)), Qm K ∧
        ∀ t x, x ∉ K → dQ t x = x) ∧
      ∀ i t, t ∈ Icc a b → ∀ p : sphere (0 : Qa Real (Fin 2)) 1,
        dQ t (f i (a, p)) = f i (t, p) := by
  classical
  choose G hG heq using fun i => msM
    (T := Icc a b) isCompact_Icc (f i) (hf i)
  have iIt (i : ι) : ∀ t ∈ Icc a b, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      (fun p : S1 => G i (t, p)) := by
    intro t ht
    simpa only [funext (heq i t ht)] using hemb i t ht
  have aev (i : ι) : ∃ W : Real × E2 → E2,
      Qg Real ∞ W ∧ Qi W ∧
      ∀ t ∈ Icc a b, ∀ x ∈ sphere (0 : E2) 1,
        W (t, G i (t, x)) = fderiv Real (G i) (t, x) (1, 0) := by
    obtain ⟨e, he, _, _, hei, _, hagree⟩ :=
      msN isCompact_Icc (G i) (hG i) (iIt i)
    exact gOq (isCompact_sphere 0 1)
      (G i) (hG i) e he hei (fun t ht x hx => hagree t ht ⟨x, hx⟩)
  choose V hV hVc iIv using aev
  let T : ι → Set (Real × E2) := fun i =>
    (fun z : Real × E2 => (z.1, G i z)) '' (Icc a b ×ˢ sphere (0 : E2) 1)
  have hT (i : ι) : Qm (T i) :=
    (isCompact_Icc.prod (isCompact_sphere 0 1)).image (continuous_fst.prodMk (hG i).continuous)
  have dWq : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨t, x⟩, ⟨ht, hx⟩, hix⟩ ⟨⟨s, y⟩, ⟨hs, hy⟩, hjy⟩
    have he : (t, G i (t, x)) = (s, G j (s, y)) := hix.trans hjy.symm
    have hts : t = s := congrArg Prod.fst he
    subst s
    have hxy : f i (t, ⟨x, hx⟩) = f j (t, ⟨y, hy⟩) := by
      rw [← heq i t ht ⟨x, hx⟩, ← heq j t ht ⟨y, hy⟩]
      exact congrArg Prod.snd he
    exact hij (congrArg Prod.fst ((hdisjoint t ht)
      (a₁ := (i, ⟨x, hx⟩)) (a₂ := (j, ⟨y, hy⟩)) hxy))
  obtain ⟨W, hW, hWc, cIi⟩ :=
    zGF T hT dWq V hV hVc
  have zGG (i : ι) (t : Real) (ht : t ∈ Icc a b)
      (x : E2) (hx : x ∈ sphere (0 : E2) 1) :
      W (t, G i (t, x)) = fderiv Real (G i) (t, x) (1, 0) := by
    have hmem : (t, G i (t, x)) ∈ T i := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    exact (cIi i (t, G i (t, x)) hmem).trans (iIv i t ht x hx)
  have hzero : ∀ t x, x ∉ Prod.snd '' tsupport W → W (t, x) = 0 := by
    intro t x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun hp => hx ⟨(t, x), hp, rfl⟩
  obtain ⟨dQ, hi, hs, ho, hfix⟩ := dr6
    W hW (hWc.isCompact.image continuous_snd) hzero
  refine ⟨dQ a, hi a, hs a,
    ⟨Prod.snd '' tsupport W, hWc.isCompact.image continuous_snd, hfix a⟩, ?_⟩
  intro i t ht p
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hWc hW (by simp)
  have zO (s : Real) : LipschitzWith L (fun y => W (s, y)) := by
    convert! hL.comp (LipschitzWith.prodMk_left s) using 1
    simp
  have abf (s : Real) : Qf (fun r => G i (r, p))
      (fderiv Real (G i) (s, p) (1, 0)) s := by
    exact ((hG i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (p : E2)))
  have msR := ODE_solution_unique zO
    (HasDerivAt.continuousOn (fun s _ => ho a (G i (a, p)) s))
    (fun s _ => (ho a (G i (a, p)) s).hasDerivWithinAt)
    ((hG i).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s hst => by
      change HasDerivWithinAt (fun r => G i (r, p)) (W (s, G i (s, p))) (Ici s) s
      rw [zGG i s (Ico_subset_Icc_self hst) p p.property]
      exact (abf s).hasDerivWithinAt)
    (hi a (G i (a, p)))
  simpa only [Function.comp_apply, id_eq, heq i a ⟨le_rfl, hab⟩ p, heq i t ht p]
    using msR ht
end Poincare.Manifold.kG
end
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E : Type*} [Qh E] [Qr Real E]
  [FiniteDimensional Real E]
theorem iIr
    {a b : Real} {K U : Set E} (hK : Qm K) (hU : IsOpen U)
    (G : Real × E -> E) (hG : Qg Real ∞ G)
    (e : Qo (Real × E) (Real × E))
    (he : Icc a b ×ˢ K ⊆ e.source)
    (hei : Qj 𝓘(Real, Real × E) 𝓘(Real, Real × E) ∞ e.symm e.target)
    (hagree : ∀ t ∈ Icc a b, ∀ x ∈ K, e (t, x) = (t, G (t, x)))
    (htrace : ∀ t ∈ Icc a b, ∀ x ∈ K, G (t, x) ∈ U) :
    ∃ S : Set E, Qm S ∧ S ⊆ U ∧
      ∃ dQ : Real -> Qv 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∀ x, dQ a x = x) ∧
      Qg Real ∞ (fun p : Real × E => dQ p.1 p.2) ∧
      (∀ t x, x ∉ S -> dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ K, dQ t (G (a, x)) = G (t, x) := by
  obtain ⟨W, hW, hWc, cIi⟩ := gOq
    hK G hG e he hei hagree
  let T : Set E := G '' (Icc a b ×ˢ K)
  have hT : Qm T := (isCompact_Icc.prod hK).image hG.continuous
  have hTU : T ⊆ U := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact htrace t ht x hx
  obtain ⟨S, hS, hTS, hSU⟩ := exists_compact_between hT hU hTU
  obtain ⟨oF, alb, c7N, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(Real, E) hT.isClosed hTS (n := ⊤)
  let V : Real × E -> E := fun p => oF p.2 • W p
  have hV : Qg Real ∞ V := (oF.contMDiff.contDiff.comp contDiff_snd).smul hW
  have hVc : Qi V := hWc.smul_left
  have hzero (t : Real) (x : E) (hx : x ∉ S) : V (t, x) = 0 := by
    simp only [V, c7N x hx, zero_smul]
  have iIv (t : Real) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ K) :
      V (t, G (t, x)) = fderiv Real G (t, x) (1, 0) := by
    have hp : G (t, x) ∈ T := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    change oF (G (t, x)) • W (t, G (t, x)) = _
    rw [alb.self_of_nhdsSet _ hp, one_smul, cIi t ht x hx]
  obtain ⟨dQ, hi, hs, ho, hfix⟩ :=
    dr6 V hV hS hzero
  refine ⟨S, hS, hSU, dQ a, hi a, hs a, hfix a, ?_⟩
  intro t ht x hx
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  have zO (s : Real) : LipschitzWith L (fun y => V (s, y)) := by
    convert! hL.comp (LipschitzWith.prodMk_left s) using 1
    simp
  have abf (s : Real) : Qf (fun r => G (r, x))
      (fderiv Real G (s, x) (1, 0)) s := by
    exact (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have heq := ODE_solution_unique zO
    (HasDerivAt.continuousOn (fun s _ => ho a (G (a, x)) s))
    (fun s _ => (ho a (G (a, x)) s).hasDerivWithinAt)
    (hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s hs => by
      change HasDerivWithinAt (fun r => G (r, x)) (V (s, G (s, x))) (Ici s) s
      rw [iIv s (Ico_subset_Icc_self hs) x hx]
      exact (abf s).hasDerivWithinAt)
    (hi a (G (a, x)))
  exact heq ht
theorem zGr
    {a b : Real} {K U : Set E} (hK : Qm K) (hU : IsOpen U)
    (G : Real × E -> E) (hG : Qg Real ∞ G)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun x => G (t, x)) K)
    (hder : ∀ t ∈ Icc a b, ∀ x ∈ K,
      Function.Bijective (fderiv Real (fun y => G (t, y)) x))
    (htrace : ∀ t ∈ Icc a b, ∀ x ∈ K, G (t, x) ∈ U) :
    ∃ S : Set E, Qm S ∧ S ⊆ U ∧
      ∃ dQ : Real -> Qv 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∀ x, dQ a x = x) ∧
      Qg Real ∞ (fun p : Real × E => dQ p.1 p.2) ∧
      (∀ t x, x ∉ S -> dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ K, dQ t (G (a, x)) = G (t, x) := by
  obtain ⟨e, he, heq, _, hei⟩ :=
    f3B hK G hG hinj hder
  exact iIr hK hU G hG e he hei
    (fun t ht x hx => heq (he ⟨ht, hx⟩)) htrace
end Poincare.Manifold.kG
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E : Type*} [Qh E] [Qr Real E]
  [FiniteDimensional Real E]
theorem qtj
    (l : E →L[Real] Real) (v : E) (hlv : l v = 1) (c : Real)
    (H H' : Qv 𝓘(Real, E) 𝓘(Real, E) E E ∞)
    (ju : ∀ x, l (H x) = l x)
    (hagree : EqOn H' H {x | c ≤ l x}) {C : Set E} (hC : Qm C) :
    ∃ K : Set E, Qm K ∧
      ∃ G : Qv 𝓘(Real, E) 𝓘(Real, E) E E ∞,
        (∀ x ∉ K, G x = x) ∧ EqOn G id {x | c ≤ l x} ∧
        (∀ x ∈ C, G (H x) = H' x) ∧ G '' (H '' C) = H' '' C := by
  let F := H.symm.trans H'
  have hF : EqOn F id {x | c ≤ l x} := by
    intro x hx
    have hh := ju (H.symm x)
    rw [H.apply_symm_apply] at hh
    change H' (H.symm x) = x
    rw [hagree (by change c ≤ l (H.symm x); rw [← hh]; exact hx),
      H.apply_symm_apply]
  obtain ⟨K, hK, G, hfix, kF, heq⟩ :=
    j63 l v hlv c F hF (hC.image H.continuous)
  have hpoint (x : E) (hx : x ∈ C) : G (H x) = H' x := by
    rw [heq (mem_image_of_mem H hx)]
    change H' (H.symm (H x)) = H' x
    rw [H.symm_apply_apply]
  refine ⟨K, hK, G, hfix, kF, hpoint, ?_⟩
  rw [image_image]
  exact image_congr hpoint
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
def dG9 (v : E3) (p : S2) : Real :=
  if inner Real v (p : E3) < 0 then cUx (inner Real v (p : E3))
  else aKu v p
private theorem qul {v : E3} (hv : ‖v‖ = 1) (p : S2) :
    inner Real v (p : E3) ∈ Icc (-1 : Real) 1 := by
  apply abs_le.mp
  simpa [hv] using abs_real_inner_le_norm v (p : E3)
theorem qum {v : E3} (hv : ‖v‖ = 1) (p : S2) :
    0 < dG9 v p := by
  unfold dG9
  split_ifs with hp
  · exact qun ⟨(qul hv p).1, hp.le⟩
  · exact ciu v p
theorem j7h {v : E3} (p : S2)
    (hp : 0 ≤ inner Real v (p : E3)) :
    dG9 v p = aKu v p :=
  if_neg (not_lt_of_ge hp)
theorem qup {v : E3} (p : S2)
    (hp : inner Real v (p : E3) ∈ Ioo (-9 / 11 : Real) (1 / 2)) :
    dG9 v p = (Real.sqrt (1 - inner Real v (p : E3) ^ 2))⁻¹ := by
  unfold dG9
  split_ifs with hn
  · exact quq hp.1
  · exact gOu v p
      (abs_le.mpr ⟨by linarith, hp.2.le⟩)
theorem qur {v : E3} (hv : ‖v‖ = 1) :
    Qu (𝓡 2) 𝓘(Real, Real) ∞ (dG9 v) := by
  have hh : Qu (𝓡 2) 𝓘(Real, Real) ∞ (fun p : S2 => inner Real v (p : E3)) :=
    (innerSL Real v).contMDiff.comp (fun p => contMDiff_coe_sphere (n := 2) p)
  intro p
  by_cases hp : inner Real v (p : E3) < 0
  · have hs : Qq (𝓡 2) 𝓘(Real, Real) ∞
        (fun q : S2 => cUx (inner Real v (q : E3))) p :=
      (zJo
        ⟨by linarith [(qul hv p).1], by linarith⟩).contMDiffAt.comp p (hh p)
    apply hs.congr_of_eventuallyEq
    filter_upwards [(hh p).continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact if_pos hq
  · by_cases hp0 : 0 < inner Real v (p : E3)
    · apply (gOv v p).congr_of_eventuallyEq
      filter_upwards [(hh p).continuousAt.eventually (lt_mem_nhds hp0)] with q hq
      exact if_neg (not_lt_of_ge hq.le)
    · have heq : inner Real v (p : E3) = 0 := le_antisymm (le_of_not_gt hp0) (le_of_not_gt hp)
      apply (gOv v p).congr_of_eventuallyEq
      have hn : ∀ᶠ q : S2 in 𝓝 p, inner Real v (q : E3) ∈ Ioo (-1 / 2 : Real) (1 / 2) :=
        (hh p).continuousAt.eventually (isOpen_Ioo.mem_nhds (by
          change inner Real v (p : E3) ∈ Ioo (-1 / 2 : Real) (1 / 2)
          rw [heq]
          norm_num))
      filter_upwards [hn] with q hq
      rw [qup q ⟨by linarith [hq.1], hq.2⟩,
        gOu v q (abs_le.mpr ⟨by linarith [hq.1], hq.2.le⟩)]
theorem zJp {v : E3} (hv : ‖v‖ = 1) :
    ∃ F : Qv (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∃ K : Set E3, Qm K ∧ ∀ y ∉ K, F y = y) ∧
      (∀ p : S2, F p = dG9 v p • (p : E3)) ∧
      (∀ p : S2, 0 ≤ inner Real v (p : E3) →
        F p = aKu v p • (p : E3)) ∧
      frontier (F '' closedBall (0 : E3) 1) = F '' sphere (0 : E3) 1 := by
  obtain ⟨F, hsupport, hF⟩ := qs7 (dG9 v)
    (qur hv) (qum hv)
  refine ⟨F, hsupport, hF, ?_, ?_⟩
  · intro p hp
    rw [hF, j7h p hp]
  · change frontier (F.toHomeomorph '' closedBall (0 : E3) 1) =
      F.toHomeomorph '' sphere (0 : E3) 1
    rw [← F.toHomeomorph.image_frontier, frontier_closedBall (0 : E3) (by norm_num : (1 : Real) ≠ 0)]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E : Type*} [Qh E] [Qx Real E]
  [FiniteDimensional Real E]
theorem zRP
    (P : Qv 𝓘(Real, E) 𝓘(Real, E) E E ∞)
    (hball : P '' ball (0 : E) 1 = ball (0 : E) 1)
    {ε : Real} (hε : 0 < ε) (hε1 : ε < 1)
    (ad6 : ∀ x : E, |‖x‖ - 1| < ε → ‖P x‖ = ‖x‖) :
    ∃ K : Set (E × Real), Qm K ∧ K ⊆ ball (0 : E) 1 ×ˢ Ioi 0 ∧
      ∃ F : Qv 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞,
        (∀ p, (F p).1 = p.1) ∧
        (∀ p ∉ K, F p = p) ∧
        ∀ x ∈ ball (0 : E) 1,
          F (x, bYq (‖P.symm x‖ ^ 2)) =
            (x, bYq (‖x‖ ^ 2)) := by
  obtain ⟨b, hb, hbc, frC, efg, _⟩ :=
    zRU P hball hε hε1 ad6
  let α : E → Real := fun x => bYq (‖P.symm x‖ ^ 2)
  have lU (x : E) (hx : x ∈ ball (0 : E) 1) : P.symm x ∈ ball (0 : E) 1 := by
    rw [← hball] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  have hα : Qs α (tsupport b) := by
    intro x hx
    exact ((mwg
      (mem_ball_zero_iff.mp (lU x (frC hx)))).comp x
      P.symm.contMDiff.contDiff.contDiffAt).continuousAt.continuousWithinAt
  have hpos (x : E) (hx : x ∈ ball (0 : E) 1) :
      0 < bYq (‖x‖ ^ 2) := by
    have hn := mem_ball_zero_iff.mp hx
    have := j8a (sq_nonneg ‖x‖)
      (show ‖x‖ ^ 2 < 1 by nlinarith [norm_nonneg x])
    linarith
  have hadd (x : E) (hx : x ∈ ball (0 : E) 1) :
      α x + b x = bYq (‖x‖ ^ 2) := by
    rw [efg x hx]
    dsimp [α]
    ring
  obtain ⟨K, hK, hKO, F, fgH, arE, gOW⟩ :=
    qyG α b hb hbc hα
      (isOpen_ball.prod isOpen_Ioi) (fun x hx t ht => by
        refine ⟨frC hx, ?_⟩
        change 0 < α x + t * b x
        have h0 : 0 < α x := hpos _ (lU x (frC hx))
        have h1 : 0 < α x + b x := by rw [hadd x (frC hx)]; exact hpos x (frC hx)
        by_cases hb0 : 0 ≤ b x
        · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg ht.1 hb0)
        · have hmul := mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge hb0)
          nlinarith)
  refine ⟨K, hK, hKO, F, fgH, arE, ?_⟩
  intro x hx
  simpa only [hadd x hx] using gOW x
end Poincare.Manifold.kG
end
end
