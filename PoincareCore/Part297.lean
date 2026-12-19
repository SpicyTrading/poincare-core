/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PoincareCore.Part293
import PoincareCore.Part294
import PoincareCore.Part295
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => ContDiffAt
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ContDiffOn
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => ContDiff
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => HasDerivWithinAt
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => IsCompact
local notation:max "Qo" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ ι
noncomputable def auE {g : RiemannianMetric n M}
    (D : aO g) (e : M → W) (p : M)
    (v w : Qf (𝓡 n) p) : W :=
  WithLp.toLp 2 (fun i => D.k8 (fun q => e q i) p v w)
theorem kYH {g : RiemannianMetric n M}
    (D : aO g) {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    (p q : M) (hq : q ∈ (chartAt E p).source) (u v : E) :
    let f : E → W := e ∘ (chartAt E p).symm
    auE D e q (aaf p u q) (aaf p v q) =
      fderiv ℝ (fderiv ℝ f) ((chartAt E p) q) u v -
        fderiv ℝ f ((chartAt E p) q)
          (ajp (g.c7 (chartAt E p).symm)
            ((chartAt E p) q) u v) := by
  let c := chartAt E p
  let f : E → W := e ∘ c.symm
  have hy : c q ∈ c.target := c.map_source hq
  have hf : ContDiffOn ℝ ∞ f c.target :=
    (he.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))).contDiffOn
  ext i
  let L : W →L[ℝ] ℝ := EuclideanSpace.proj i
  let A : (E →L[ℝ] W) →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.compL ℝ E W ℝ L
  have hei : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => e x i) :=
    L.contDiff.contMDiff.comp he
  have hD (y : E) (hy : y ∈ c.target) :
      fderiv ℝ (L ∘ f) y = A (fderiv ℝ f y) :=
    (L.hasFDerivAt.comp y
      ((hf.contDiffAt (c.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have kYI : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (c q)) (c q) :=
    (((hf.contDiffAt (c.open_target.mem_nhds hy)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)).hasFDerivAt
  have heq : fderiv ℝ (L ∘ f) =ᶠ[𝓝 (c q)] A ∘ fderiv ℝ f := by
    filter_upwards [c.open_target.mem_nhds hy] with y hyt
    exact hD y hyt
  have hDD : fderiv ℝ (fderiv ℝ (L ∘ f)) (c q) =
      A.comp (fderiv ℝ (fderiv ℝ f) (c q)) :=
    ((A.hasFDerivAt.comp (c q) kYI).congr_of_eventuallyEq heq).fderiv
  have hh := ogY D hei p q hq u v
  change D.k8 (fun x => e x i) q (aaf p u q) (aaf p v q) =
    fderiv ℝ (fderiv ℝ (L ∘ f)) (c q) u v -
      fderiv ℝ (L ∘ f) (c q)
        (ajp (g.c7 c.symm) (c q) u v) at hh
  rw [hD _ hy, hDD] at hh
  exact hh
theorem fHs {a b : ℝ}
    (F : bY n M (Icc a b)) {e : M → W}
    (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {V : Type w} [Qh V] [Qm ℝ V]
    {U : Set V} (hU : IsOpen U) {ρ : V → M}
    (hρ : Qi 𝓘(ℝ, V) (𝓡 n) ∞ ρ U) :
    Qg ℝ ∞
      (fun z : (ℝ × V) × V => auE (F.connection z.1.1) e (ρ z.1.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)) ((Icc a b ×ˢ U) ×ˢ univ) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  have hei : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => e x i) :=
    (EuclideanSpace.proj i).contDiff.contMDiff.comp he
  exact (cG1 F hU hρ hei).2
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {Z : Type w} [Qb Z] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tGu
    (F : bY n M (Icc a b)) {tau : ℝ} (kB : tau ∈ Icc a b)
    {L0 : ℝ} (hL0 : 0 < L0)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (gamma : Z → ℝ → M)
    (p8 : ∀ z, Function.Periodic (gamma z) L0)
    (hC2 : ∀ z, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    (ajq : ∀ z x, jV (n := n) (gamma z) x ≠ 0)
    (hzero : Continuous (fun p : Z × ℝ => e (gamma p.1 p.2)))
    (fO : Continuous (fun p : Z × ℝ =>
      deriv (fun y => e (gamma p.1 y)) p.2))
    (kJ : Continuous (fun p : Z × ℝ =>
      deriv (deriv (fun y => e (gamma p.1 y))) p.2)) :
    let v := fun (z : Z) (x : ℝ) => oc F (fun y _ => gamma z y) tau x
    let m := fun z => (∫ x in (0 : ℝ)..L0, v z x) / L0
    (∀ z, 0 < m z) ∧ Continuous m ∧
      ∃ phi : Z → (ℝ ≃o ℝ),
        let q := fun (z : Z) (x : ℝ) => e (gamma z ((phi z).symm x))
        (∀ z,
          (∀ x, phi z x = (m z)⁻¹ * ∫ y in (0 : ℝ)..x, v z y) ∧
          ContDiff ℝ 2 (phi z : ℝ → ℝ) ∧
          ContDiff ℝ 2 ((phi z).symm : ℝ → ℝ) ∧
          phi z 0 = 0 ∧
          (∀ x, phi z (x + L0) = phi z x + L0) ∧
          (∀ x, (phi z).symm (x + L0) = (phi z).symm x + L0) ∧
          (∀ x, 0 < deriv (phi z : ℝ → ℝ) x ∧
            0 < deriv ((phi z).symm : ℝ → ℝ) x)) ∧
        Continuous (fun p : Z × ℝ => phi p.1 p.2) ∧
        Continuous (fun p : Z × ℝ => deriv (phi p.1 : ℝ → ℝ) p.2) ∧
        Continuous (fun p : Z × ℝ => deriv (deriv (phi p.1 : ℝ → ℝ)) p.2) ∧
        Continuous (fun p : Z × ℝ => (phi p.1).symm p.2) ∧
        Continuous (fun p : Z × ℝ => deriv ((phi p.1).symm : ℝ → ℝ) p.2) ∧
        Continuous (fun p : Z × ℝ =>
          deriv (deriv ((phi p.1).symm : ℝ → ℝ)) p.2) ∧
        (∀ z,
          Function.Periodic (fun x => gamma z ((phi z).symm x)) L0 ∧
          ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun x => gamma z ((phi z).symm x)) ∧
          (∀ x, jV (n := n) (fun y => gamma z ((phi z).symm y)) x ≠ 0) ∧
          (∀ x, oc F (fun y _ => gamma z ((phi z).symm y)) tau x = m z) ∧
          (∀ x, gamma z ((phi z).symm (phi z x)) = gamma z x)) ∧
        Continuous (fun p : Z × ℝ => q p.1 p.2) ∧
        Continuous (fun p : Z × ℝ => deriv (q p.1) p.2) ∧
        Continuous (fun p : Z × ℝ => deriv (deriv (q p.1)) p.2) := by
  classical
  let : Fact (0 < L0) := ⟨hL0⟩
  let f : Z → ℝ → W := fun z x => e (gamma z x)
  let p : Z → ℝ → W := fun z => deriv (f z)
  let r : Z → ℝ → W := fun z => deriv (p z)
  let v : Z → ℝ → ℝ := fun z x => oc F (fun y _ => gamma z y) tau x
  let m : Z → ℝ := fun z => (∫ x in (0 : ℝ)..L0, v z x) / L0
  have hf (z : Z) : ContDiff ℝ 2 (f z) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hC2 z)).contDiff
  have hfd (z : Z) (x : ℝ) : HasDerivAt (f z) (p z x) x :=
    ((hf z).differentiable (by norm_num) x).hasDerivAt
  have hpd (z : Z) (x : ℝ) : HasDerivAt (p z) (r z x) x :=
    (((hf z).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt
  have hpush (z : Z) (x : ℝ) : p z x =
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z x)
        (jV (n := n) (gamma z) x) : W) := by
    have hchain : fderiv ℝ (f z) x =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z x)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (gamma z) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((hC2 z x).mdifferentiableAt (by norm_num))
    exact congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain
  let O : Set (W × W) := U ×ˢ univ
  have hO : IsOpen O := hU.prod isOpen_univ
  let G : W × W → ℝ := fun z => (F.metric tau).inner (ρ z.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2)
  have hG0 := (cG1 F hU hρ
    (contMDiff_const (c := (0 : ℝ)))).1
  have hG : ContDiffOn ℝ ∞ G O :=
    hG0.comp (s := O)
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨⟨kB, hz.1⟩, hz.2⟩)
  have hleft := (boq he hU heU hρ hρe).2.2
  have bsS (z : Z) (x : ℝ) : G (f z x, p z x) =
      (F.metric tau).inner (gamma z x)
        (jV (n := n) (gamma z) x) (jV (n := n) (gamma z) x) := by
    dsimp only [G, f]
    rw [hpush]
    erw [hleft (gamma z x) (jV (n := n) (gamma z) x), hρe (gamma z x)]
  have bbN (z : Z) (x : ℝ) : 0 < G (f z x, p z x) := by
    rw [bsS]
    exact (F.metric tau).pos _ _ (ajq z x)
  have bvh (z : Z) (x : ℝ) : v z x = Real.sqrt (G (f z x, p z x)) := by
    rw [bsS]
    rfl
  have alA (z : Z) (x : ℝ) : 0 < v z x := by
    rw [bvh]
    exact Real.sqrt_pos.mpr (bbN z x)
  let input : Z × ℝ → W × W := fun z => (f z.1 z.2, p z.1 z.2)
  have anc : Continuous input := hzero.prodMk fO
  have hmem (z : Z × ℝ) : input z ∈ O := ⟨heU (mem_range_self _), mem_univ _⟩
  have hvc : Continuous (fun z : Z × ℝ => v z.1 z.2) :=
    (Real.continuous_sqrt.comp (hG.continuousOn.comp_continuous
      (f := input) anc hmem)).congr (fun z => (bvh z.1 z.2).symm)
  have hDG : ContinuousOn (fderiv ℝ G) O :=
    hG.continuousOn_fderiv_of_isOpen hO (by simp)
  let direction : Z × ℝ → W × W := fun z => (p z.1 z.2, r z.1 z.2)
  have hdir : Continuous direction := fO.prodMk kJ
  let v1 : Z → ℝ → ℝ := fun z x =>
    fderiv ℝ G (f z x, p z x) (p z x, r z x) / (2 * v z x)
  have grH : Continuous (fun z : Z × ℝ => v1 z.1 z.2) :=
    ((hDG.comp_continuous (f := input) anc hmem).clm_apply hdir).div
      (continuous_const.mul hvc) (fun z => mul_ne_zero (by norm_num) (alA z.1 z.2).ne')
  have dNx (z : Z) (x : ℝ) : HasDerivAt (v z) (v1 z x) x := by
    have hd := ((hG.contDiffAt (hO.mem_nhds (hmem (z, x)))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x ((hfd z x).prodMk (hpd z x))
    have hs : HasDerivAt (v z)
        (fderiv ℝ G (f z x, p z x) (p z x, r z x) /
          (2 * Real.sqrt (G (f z x, p z x)))) x :=
      (hd.sqrt (bbN z x).ne').congr_of_eventuallyEq
        (Eventually.of_forall (bvh z))
    simpa only [v1, bvh z x] using hs
  have hfper (z : Z) : Function.Periodic (f z) L0 :=
    fun x => congrArg e (p8 z x)
  have d48 (z : Z) : Function.Periodic (p z) L0 :=
    (hfper z).a2J ((hf z).differentiable (by norm_num))
  have cPQ (z : Z) : Function.Periodic (v z) L0 := by
    intro x
    rw [bvh z (x + L0), bvh z x, hfper z x, d48 z x]
  have tHi (z : Z) : Function.Periodic (v1 z) L0 := by
    have hd := (cPQ z).a2J (fun x => (dNx z x).differentiableAt)
    have heq : deriv (v z) = v1 z := funext fun x => (dNx z x).deriv
    rwa [heq] at hd
  have descend (w : Z → ℝ → ℝ) (hw : Continuous (fun z : Z × ℝ => w z.1 z.2))
      (hp : ∀ z, Function.Periodic (w z) L0) :
      ∃ V : Z → C(AddCircle L0, ℝ), Continuous V ∧
        ∀ z (x : ℝ), V z (x : AddCircle L0) = w z x := by
    let V : Z → C(AddCircle L0, ℝ) := fun z => ⟨(hp z).lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L0)).continuous_iff.mpr
        (hw.comp (continuous_const.prodMk continuous_id))⟩
    have hrep (z : Z) (x : ℝ) : V z (x : AddCircle L0) = w z x := by
      change (hp z).lift (x : AddCircle L0) = w z x
      exact Function.Periodic.lift_coe _ x
    refine ⟨V, ?_, hrep⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap (fun z : Z × ℝ => (z.1, (z.2 : AddCircle L0))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    simpa only [Function.comp_def, Function.uncurry, hrep] using hw
  obtain ⟨V, hV, bmp⟩ := descend v hvc cPQ
  obtain ⟨V1, hV1, og6⟩ := descend v1 grH tHi
  have kYP (z : Z) (x : ℝ) : HasDerivAt
      (fun y : ℝ => V z (y : AddCircle L0)) (V1 z (x : AddCircle L0)) x := by
    simpa only [bmp, og6] using dNx z x
  have bB7 (z : Z) (x : ℝ) : 0 < V z (x : AddCircle L0) := by
    rw [bmp]
    exact alA z x
  have kYQ := tHj V V1 hV hV1 kYP bB7
  dsimp only at kYQ
  simp only [bmp, og6] at kYQ
  obtain ⟨a2D, hmc, phi, jw, bKZ, hX6, hX7, cOZ, kYR, og7⟩ := kYQ
  let psi : Z → ℝ → ℝ := fun z => (phi z).symm
  let q : Z → ℝ → W := fun z x => f z (psi z x)
  have aad (z : Z) : ContDiff ℝ 2 (psi z) := (jw z).2.2.1
  have ck6 (z : Z) (x : ℝ) : 0 < deriv (psi z) x := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hp⟩ := jw z
    exact (hp x).2
  have kYS (z : Z) (x : ℝ) : HasDerivAt (psi z) (deriv (psi z) x) x :=
    ((aad z).differentiable (by norm_num) x).hasDerivAt
  have tHk (z : Z) (x : ℝ) :
      HasDerivAt (deriv (psi z)) (deriv (deriv (psi z)) x) x :=
    (((aad z).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt
  have grI (z : Z) (x : ℝ) : deriv (q z) x = deriv (psi z) x • p z (psi z x) := by
    exact ((hfd z (psi z x)).scomp x (kYS z x)).deriv
  have grJ (z : Z) (x : ℝ) : deriv (deriv (q z)) x =
      deriv (psi z) x ^ 2 • r z (psi z x) +
        deriv (deriv (psi z)) x • p z (psi z x) := by
    have heq : deriv (q z) = fun y => deriv (psi z) y • p z (psi z y) :=
      funext (grI z)
    rw [heq]
    have hd := (tHk z x).fun_smul ((hpd z (psi z x)).scomp x (kYS z x))
    simpa only [Function.comp_def, smul_smul, ← pow_two] using hd.deriv
  have hmap : Continuous (fun z : Z × ℝ => (z.1, psi z.1 z.2)) :=
    continuous_fst.prodMk cOZ
  have hq0 : Continuous (fun z : Z × ℝ => q z.1 z.2) := hzero.comp hmap
  have hq1 : Continuous (fun z : Z × ℝ => deriv (q z.1) z.2) :=
    (kYR.smul (fO.comp hmap)).congr (fun z => (grI z.1 z.2).symm)
  have hq2 : Continuous (fun z : Z × ℝ => deriv (deriv (q z.1)) z.2) :=
    (((kYR.pow 2).smul (kJ.comp hmap)).add
      (og7.smul (fO.comp hmap))).congr (fun z => (grJ z.1 z.2).symm)
  refine ⟨a2D, hmc, phi, ?_, bKZ, hX6, hX7, cOZ, kYR, og7,
    ?_, hq0, hq1, hq2⟩
  · intro z
    obtain ⟨zF, hpc, tHl, hpzero, hshift, tHm, _, _, _, _, hpos⟩ := jw z
    exact ⟨zF, hpc, tHl, hpzero, hshift, tHm, hpos⟩
  · intro z
    obtain ⟨_, _, _, _, _, hshift, _, _, kYT, _, _⟩ := jw z
    refine ⟨?_, (hC2 z).comp (aad z).contMDiff, ?_, ?_, ?_⟩
    · intro x
      change gamma z ((phi z).symm (x + L0)) = gamma z ((phi z).symm x)
      rw [hshift, p8 z]
    · intro x
      rw [b47 ((hC2 z).mdifferentiable (by norm_num) (psi z x))
        (kYS z x)]
      exact smul_ne_zero (ck6 z x).ne' (ajq z (psi z x))
    · intro x
      have hd : HasDerivAt (psi z) (m z / v z (psi z x)) x := kYT x
      have hpos : 0 < m z / v z (psi z x) := div_pos (a2D z) (alA z _)
      have hs := cr5 F (fun y _ => gamma z y) (t := tau)
        ((hC2 z).mdifferentiable (by norm_num) (psi z x)) hd hpos.le
      change oc F (fun y _ => gamma z (psi z y)) tau x = _
      rw [hs]
      change m z / v z (psi z x) * v z (psi z x) = m z
      exact div_mul_cancel₀ _ (alA z _).ne'
    · intro x
      rw [(phi z).symm_apply_apply]
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
namespace PoincareMT.u9
open amv cfq
variable {iota : Type*} (lambda : iota → NNReal) {T : ℝ}
theorem jpN [Countable iota] (_hT : 0 ≤ T) :
    ∃ V : State iota →L[ℝ] bLr iota T, ‖V‖ ≤ 1 ∧
      ∀ w (t : Icc (0 : ℝ) T), V w t = aKK lambda (t : ℝ).toNNReal w := by
  let V0 (w : State iota) : bLr iota T :=
    ⟨fun t => aKK lambda (t : ℝ).toNNReal w,
      (grM lambda w).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  let V1 : State iota →ₗ[ℝ] bLr iota T :=
    { toFun := V0
      map_add' := by
        intro u v
        apply ContinuousMap.ext
        intro t
        exact (aKK lambda (t : ℝ).toNNReal).map_add u v
      map_smul' := by
        intro c w
        apply ContinuousMap.ext
        intro t
        exact (aKK lambda (t : ℝ).toNNReal).map_smul c w }
  have hnorm (w : State iota) : ‖V1 w‖ ≤ 1 * ‖w‖ := by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg w)).mpr
      (fun t => jp4 lambda (t : ℝ).toNNReal w)
  let V := V1.mkContinuous 1 hnorm
  exact ⟨V, ContinuousLinearMap.opNorm_le_bound _ zero_le_one hnorm, fun _ _ => rfl⟩
theorem tF3 [Countable iota] (hT : 0 ≤ T) :
    ∃ P : State iota →L[ℝ] aiB iota T, ‖P‖ ≤ Real.sqrt (2 * T + 1) ∧
      ∀ w, ∀ᵐ t ∂aeL T, P w t = aII lambda w t := by
  have hmem (w : State iota) := (czp lambda w hT).1
  let P0 (w : State iota) : aiB iota T := (hmem w).toLp (aII lambda w)
  have hP0 (w : State iota) : ∀ᵐ t ∂aeL T, P0 w t = aII lambda w t :=
    (hmem w).coeFn_toLp
  have hadd (u v : State iota) : P0 (u + v) = P0 u + P0 v := by
    apply Lp.ext
    filter_upwards [hP0 (u + v), hP0 u, hP0 v, Lp.coeFn_add (P0 u) (P0 v),
      ae_restrict_mem measurableSet_Ioc] with t huv hu hv hsum ht
    rw [huv, hsum, Pi.add_apply, hu, hv]
    simp only [aII, hY5 lambda _ ht.1, map_add]
    abel
  have hsmul (c : ℝ) (w : State iota) : P0 (c • w) = c • P0 w := by
    apply Lp.ext
    filter_upwards [hP0 (c • w), hP0 w, Lp.coeFn_smul c (P0 w),
      ae_restrict_mem measurableSet_Ioc] with t hcw hw jg ht
    rw [hcw, jg, Pi.smul_apply, hw]
    simp only [aII, hY5 lambda _ ht.1, map_smul, smul_add]
  let P1 : State iota →ₗ[ℝ] aiB iota T :=
    { toFun := P0
      map_add' := hadd
      map_smul' := hsmul }
  have hnorm (w : State iota) : ‖P1 w‖ ≤ Real.sqrt (2 * T + 1) * ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    calc
      ‖P1 w‖ ^ 2 = ∫ t, ‖aII lambda w t‖ ^ 2 ∂aeL T := eLu (hmem w)
      _ ≤ (2 * T + 1) * ‖w‖ ^ 2 := (czp lambda w hT).2
      _ = (Real.sqrt (2 * T + 1) * ‖w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * T + 1)]
  let P := P1.mkContinuous (Real.sqrt (2 * T + 1)) hnorm
  exact ⟨P, ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hnorm, hP0⟩
end PoincareMT.u9
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.u9
open amv
theorem ogp
    {iota K Y : Type*} [Countable iota] [Qb K] [CompactSpace K]
    [Qb Y] (lambda : iota → NNReal) (w : State iota)
    (D : State iota → C(K, Y)) (hD : Qo D)
    {O : Set (ℝ × Y)} (hO : IsOpen O) (oC : ∀ x, (0, D w x) ∈ O)
    {a5n : ℝ} (bLs : 0 < a5n) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∃ T0 : ℝ, 0 < T0 ∧ T0 ≤ a5n ∧ T0 ≤ 1 ∧
      ∀ T : ℝ, ∀ hT : 0 ≤ T, T ≤ T0 → ∀ F : aiB iota T,
        ‖F‖ < r0 / 2 → ∀ t : Icc (0 : ℝ) T, ∀ x : K,
          ((t : ℝ), D (avR lambda w hT F t) x) ∈ O := by
  let H : ℝ × State iota → C(K, ℝ × Y) := fun z =>
    (ContinuousMap.const K z.1).prodMk (D z.2)
  have hH : Qo H :=
    ContinuousMap.continuous_prodMk_const.comp
      (continuous_fst.prodMk (hD.comp continuous_snd))
  have hN : H ⁻¹' {g : C(K, ℝ × Y) | MapsTo g univ O} ∈ 𝓝 (0, w) :=
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hO).preimage hH).mem_nhds
      (fun x _ => oC x)
  obtain ⟨eps, oQ, iJ⟩ := Metric.mem_nhds_iff.mp hN
  have alz : Qo (fun t : ℝ => aKK lambda t.toNNReal w) :=
    (grM lambda w).comp continuous_real_toNNReal
  obtain ⟨delta, hdelta, tHZ⟩ := Metric.continuousAt_iff.mp
    (alz.continuousAt (x := 0)) (eps / 4) (by positivity)
  let r0 := eps / 4
  let T0 := min a5n (min 1 (min (eps / 2) (delta / 2)))
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  have ohp : T0 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have tH0 : T0 ≤ eps / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have tH1 : T0 ≤ delta / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r0, by dsimp [r0]; positivity, T0, hT0, min_le_left _ _, ohp, ?_⟩
  intro T hT b9P F hF t x
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have epK : (t : ℝ) ≤ T0 := t.property.2.trans b9P
  have tH2 : dist (t : ℝ) 0 < delta := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    linarith only [epK, tH1, hdelta]
  have tH3 : ‖aKK lambda (t : ℝ).toNNReal w - w‖ < eps / 4 := by
    have h := tHZ tH2
    simpa only [Real.toNNReal_zero, hD7, ContinuousLinearMap.id_apply,
      dist_eq_norm] using h
  have yT : Real.sqrt T ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (b9P.trans ohp)
  have htrace : ‖avR lambda w hT F t - aKK lambda (t : ℝ).toNNReal w‖ <
      r0 := by
    apply ((dOA lambda w hT F).2.2.1 t).trans_lt
    have hb : (Real.sqrt T + 1) * ‖F‖ ≤ 2 * ‖F‖ := by
      gcongr
      linarith only [yT]
    exact hb.trans_lt (by linarith only [hF])
  have bB3 : dist (avR lambda w hT F t) w < eps := by
    calc
      _ ≤ dist (avR lambda w hT F t) (aKK lambda (t : ℝ).toNNReal w) +
          dist (aKK lambda (t : ℝ).toNNReal w) w := dist_triangle _ _ _
      _ < r0 + eps / 4 := add_lt_add
        (by simpa only [dist_eq_norm] using htrace)
        (by simpa only [dist_eq_norm] using tH3)
      _ < eps := by dsimp only [r0]; linarith only [oQ]
  have htime : dist (t : ℝ) 0 < eps := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    linarith only [epK, tH0, oQ]
  have hpair : dist ((t : ℝ), avR lambda w hT F t) (0, w) < eps := by
    rw [Prod.dist_eq]
    exact max_lt htime bB3
  have hmaps : MapsTo (H ((t : ℝ), avR lambda w hT F t)) univ O := iJ hpair
  exact hmaps (mem_univ x)
end PoincareMT.u9
end
section
open PoincareMT.amv
namespace PoincareMT.u9
theorem ogG
    {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
    (H V q : State ((ℤ × Fin 2) × ι)) (g : lp (fun _ : ℤ => ℂ) 2)
    (A : AddCircle L → ℝ) (B : AddCircle L → ι → ℝ)
    (M : lp (fun _ : ℤ => ℂ) 2 →L[ℝ]
      State ((ℤ × Fin 2) × ι) →L[ℝ] State ((ℤ × Fin 2) × ι))
    (hV : aea
      (fun p : (ℤ × Fin 2) × ι => aTn L p.1) H = V)
    (hg : ∀ x, aAw (L := L) 0 0 (by omega) g x = ((1 - A x : ℝ) : ℂ))
    (hq : ∀ x i, aAw (L := L) 0 0 (by omega)
      (aDm.symm (aC4 ℝ q i)) x = (B x i : ℂ))
    (hM : ∀ a, (∀ x, (aAw (L := L) 0 0 (by omega) a x).im = 0) → ∀ u x i,
      akB (L := L) 0 0 (by omega) (M a u) x i =
        (aAw (L := L) 0 0 (by omega) a x).re *
          akB (L := L) 0 0 (by omega) u x i) :
    ∀ x i, akB (L := L) 0 0 (by omega)
        (M g (H - aea
          (fun p : (ℤ × Fin 2) × ι => aTn L p.1) V) + q) x i =
      (A x - 1) * akB (L := L) 2 2 (by omega) H x i + B x i := by
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let J := aea lambda
  have hJV : J V = aIe lambda 2 H := by
    rw [← hV]
    apply lp.ext
    funext i
    change (aea lambda (aea lambda H)) i = _
    simp only [aea, eIy, c80, bqk,
      one_div, pow_two, mul_inv]
    ring
  have hreal : ∀ x, (aAw (L := L) 0 0 (by omega) g x).im = 0 := by
    intro x
    rw [hg, Complex.ofReal_im]
  intro x i
  have jG : akB (L := L) 0 0 (by omega) q x i = B x i :=
    congrArg                      Complex.re (hq x i)
  have kJ := congrArg (fun f : C(AddCircle L, ι → ℝ) => f x i)
    (oe9 (L := L) H)
  rw [← hJV] at kJ
  change akB (L := L) 2 2 (by omega) H x i =
    -akB (L := L) 0 0 (by omega) (H - J V) x i at kJ
  simp only [map_add, ContinuousMap.add_apply, Pi.add_apply, hM _ hreal, hg,
    Complex.ofReal_re, jG, kJ]
  ring
end PoincareMT.u9
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {V : Type v} [Qh V] [Qm ℝ V]
theorem jpD {a b : ℝ} (F : bY n M (Icc a b))
    {U : Set V} (hU : IsOpen U) {ρ : V → M}
    (hρ : Qi 𝓘(ℝ, V) (𝓡 n) ∞ ρ U) :
    Qg ℝ ∞
      (fun z : (ℝ × V) × V => (F.connection z.1.1).e4 (ρ z.1.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)) ((Icc a b ×ˢ U) ×ˢ univ) := by
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  have hC : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  let G : ℝ × (V × V) → ℝ := fun z => (F.metric z.1).inner (ρ z.2.1)
    (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.2.1 z.2.2)
    (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.2.1 z.2.2)
  let R : ℝ × (V × V) → ℝ := fun z => (F.connection z.1).e4 (ρ z.2.1)
    (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.2.1 z.2.2)
    (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.2.1 z.2.2)
  have hzero : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) :=
    contMDiff_const
  have d7 := (cG1 F hU hρ hzero).1
  have hpair : Qj ℝ ∞ (fun z : ℝ × (V × V) => ((z.1, z.2.1), z.2.2)) :=
    (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have hG : Qg ℝ ∞ G (Icc a b ×ˢ (U ×ˢ univ)) :=
    d7.comp hpair.contDiffOn (fun z hz => ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  have hD := M08.dOY hC (hU.prod isOpen_univ) G hG
  have hR : Qg ℝ ∞ R (Icc a b ×ˢ (U ×ˢ univ)) := by
    apply ((contDiffOn_const (c := - (1 / 2 : ℝ))).mul hD).congr
    intro z hz
    have hd := (M08.dzp G hG hz.1 hz.2).derivWithin (hC z.1 hz.1)
    have he := (F.equation z.1 hz.1 (ρ z.2.1)
      (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.2.1 z.2.2)
      (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.2.1 z.2.2)).derivWithin (hC z.1 hz.1)
    have hval := hd.symm.trans he
    change M08.aYK (Icc a b) (U ×ˢ univ) G z = -2 * R z at hval
    change R z = (- (1 / 2 : ℝ)) * M08.aYK (Icc a b) (U ×ˢ univ) G z
    linarith only [hval]
  have hinv : Qj ℝ ∞ (fun z : (ℝ × V) × V => (z.1.1, (z.1.2, z.2))) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  exact hR.comp hinv.contDiffOn (fun z hz => ⟨hz.1.1, hz.1.2, mem_univ _⟩)
end PoincareMT.u9
end
section
open AddCircle PoincareMT.amv
open scoped ContDiff
namespace PoincareMT.u9
theorem tFY
    {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
    (f : C(AddCircle L, ι → ℝ))
    (hf : ContDiff ℝ ∞ (fun x : ℝ => f (x : AddCircle L))) :
    let fi : ι → C(AddCircle L, ℝ) := fun i =>
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).compLeftContinuous ℝ (AddCircle L) f
    ∃ w : ℝ → State ((ℤ × Fin 2) × ι), ContDiff ℝ ∞ w ∧ ∀ a : ℝ,
      (∀ i (n : ℤ), aDm.symm (aC4 ℝ (w a) i) n =
        ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
          fourierCoeff (Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle L)
            (aAv a (fi i))) n) ∧
      akB (L := L) 1 0 (by omega) (w a) = aAv a f ∧
      akB (L := L) 0 0 (by omega)
        (aea (fun p : (ℤ × Fin 2) × ι => aTn L p.1) (w a)) =
          aAv a f := by
  classical
  let fi : ι → C(AddCircle L, ℝ) := fun i =>
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).compLeftContinuous ℝ (AddCircle L) f
  have hfi (i : ι) : ContDiff ℝ ∞ (fun x : ℝ => fi i (x : AddCircle L)) :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp hf
  choose w hw hrec using fun i => tF0 (fi i) (hfi i)
  let W : ℝ → State ((ℤ × Fin 2) × ι) := fun a => (aC4 ℝ).symm (fun i => w i a)
  have hW : ContDiff ℝ ∞ W :=
    (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr hw)
  refine ⟨W, hW, ?_⟩
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro i n
    simpa only [W, ContinuousLinearEquiv.apply_symm_apply] using (hrec i a).1 n
  · ext x i
    change b9N (L := L) 1 0 (by omega)
      (aC4 ℝ ((aC4 ℝ).symm (fun i => w i a)) i) x = _
    rw [ContinuousLinearEquiv.apply_symm_apply, (hrec i a).2.1]
    rfl
  · have hsplit (u : State ((ℤ × Fin 2) × ι)) (i : ι) :
        aC4 ℝ
            (aea (fun p : (ℤ × Fin 2) × ι => aTn L p.1) u) i =
          aea (aTn L) (aC4 ℝ u i) := by
      apply lp.ext
      funext p
      rfl
    ext x i
    change b9N (L := L) 0 0 (by omega)
      (aC4 ℝ
        (aea (fun p : (ℤ × Fin 2) × ι => aTn L p.1)
          ((aC4 ℝ).symm (fun i => w i a))) i) x = _
    rw [hsplit, ContinuousLinearEquiv.apply_symm_apply, (hrec i a).2.2]
    rfl
end PoincareMT.u9
end
section
open AddCircle Filter MeasureTheory PoincareMT.amv
open scoped Topology ContDiff
universe u v
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {ι : Type u} [Fintype ι]
  {Z : Type v} [Qb Z] [CompactSpace Z]
local notation "S" => State ((ℤ × Fin 2) × ι)
local notation "W" => EuclideanSpace ℝ ι
theorem oe6
    (Vn : ℕ → C(Z, S)) (V : C(Z, S))
    (hV : Tendsto Vn atTop (𝓝 V))
    (zW : ∀ j z, DifferentiableAt ℝ
      (fun s : ℝ => arK (L := L) s (Vn j z)) 0) :
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
    let D0 := (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 0 (by omega))
    let D1 := (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 1 (by omega))
    let D2 := grl (L := L) (ι := ι)
    (∀ z (x : ℝ), HasDerivAt (fun y : ℝ => D0 (V z) (y : AddCircle L))
      (D1 (V z) (x : AddCircle L)) x) ∧
    ∃ r : ℕ → Z → C(AddCircle L, W),
      (∀ j z,
        ContDiff ℝ 2 (fun x : ℝ => D0 (Vn j z) (x : AddCircle L)) ∧
        (∀ x : ℝ, HasDerivAt (fun y : ℝ => D0 (Vn j z) (y : AddCircle L))
          (D1 (Vn j z) (x : AddCircle L)) x) ∧
        (∀ x : ℝ, HasDerivAt (fun y : ℝ => D1 (Vn j z) (y : AddCircle L))
          (r j z (x : AddCircle L)) x) ∧
        (∀ x : ℝ, iteratedDeriv 2
          (fun y : ℝ => D0 (Vn j z) (y : AddCircle L)) x =
            r j z (x : AddCircle L)) ∧
        D2 (Vn j z) = ContinuousMap.toLp 2 haarAddCircle ℝ (r j z)) ∧
      ∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ z,
        ‖D0 (Vn j z) - D0 (V z)‖ < eps ∧
        ‖D1 (Vn j z) - D1 (V z)‖ < eps ∧
        ‖ContinuousMap.toLp 2 haarAddCircle ℝ (r j z) - D2 (V z)‖ < eps := by
  classical
  dsimp only
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let D0 : S →L[ℝ] C(AddCircle L, W) :=
    (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
    (akB (L := L) 1 0 (by omega))
  let D1 : S →L[ℝ] C(AddCircle L, W) :=
    (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
    (akB (L := L) 1 1 (by omega))
  let D2 := grl (L := L) (ι := ι)
  have fO (u : S) (x : ℝ) :
      HasDerivAt (fun y : ℝ => D0 u (y : AddCircle L)) (D1 u (x : AddCircle L)) x :=
    E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (eLg (L := L) (by omega : 0 < 1) u x)
  choose r hr using fun j z => ofq (Vn j z) (zW j z)
  have hspec (j : ℕ) (z : Z) :
      ContDiff ℝ 2 (fun x : ℝ => D0 (Vn j z) (x : AddCircle L)) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ => D1 (Vn j z) (y : AddCircle L))
        (r j z (x : AddCircle L)) x) ∧
      (∀ x : ℝ, iteratedDeriv 2 (fun y : ℝ => D0 (Vn j z) (y : AddCircle L)) x =
        r j z (x : AddCircle L)) ∧
      D2 (Vn j z) = ContinuousMap.toLp 2 haarAddCircle ℝ (r j z) := hr j z
  refine ⟨fun z => fO (V z), r, ?_, ?_⟩
  · intro j z
    exact ⟨(hspec j z).1, fO (Vn j z), (hspec j z).2⟩
  · have h0 := (D0.compLeftContinuous ℝ Z).continuous.tendsto V |>.comp hV
    have h1 := (D1.compLeftContinuous ℝ Z).continuous.tendsto V |>.comp hV
    have h2 := (D2.compLeftContinuous ℝ Z).continuous.tendsto V |>.comp hV
    intro eps oQ
    obtain ⟨N0, hN0⟩ :=
      (Metric.tendsto_atTop (α := C(Z, C(AddCircle L, W)))).mp h0 eps oQ
    obtain ⟨N1, hN1⟩ :=
      (Metric.tendsto_atTop (α := C(Z, C(AddCircle L, W)))).mp h1 eps oQ
    obtain ⟨N2, hN2⟩ :=
      (Metric.tendsto_atTop (α := C(Z, Lp W 2 (@haarAddCircle L _)))).mp h2 eps oQ
    refine ⟨max N0 (max N1 N2), ?_⟩
    intro j hj z
    have hj0 : N0 ≤ j := (le_max_left _ _).trans hj
    have hj1 : N1 ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
    have hj2 : N2 ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
    have hn0 : ‖D0.compLeftContinuous ℝ Z (Vn j) - D0.compLeftContinuous ℝ Z V‖ < eps := by
      rw [← dist_eq_norm (D0.compLeftContinuous ℝ Z (Vn j)) (D0.compLeftContinuous ℝ Z V)]
      exact hN0 j hj0
    have hn1 : ‖D1.compLeftContinuous ℝ Z (Vn j) - D1.compLeftContinuous ℝ Z V‖ < eps := by
      rw [← dist_eq_norm (D1.compLeftContinuous ℝ Z (Vn j)) (D1.compLeftContinuous ℝ Z V)]
      exact hN1 j hj1
    have h0z := ((D0.compLeftContinuous ℝ Z (Vn j) -
      D0.compLeftContinuous ℝ Z V).norm_coe_le_norm z).trans_lt
        hn0
    have h1z := ((D1.compLeftContinuous ℝ Z (Vn j) -
      D1.compLeftContinuous ℝ Z V).norm_coe_le_norm z).trans_lt
        hn1
    have h2z := ((D2.compLeftContinuous ℝ Z (Vn j) -
      D2.compLeftContinuous ℝ Z V).norm_coe_le_norm z).trans_lt
        (by simpa +instances only [Function.comp_apply, dist_eq_norm] using! hN2 j hj2)
    refine ⟨h0z, h1z, ?_⟩
    change ‖D2 (Vn j z) - D2 (V z)‖ < eps at h2z
    rwa [(hspec j z).2.2.2] at h2z
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped ENNReal
namespace PoincareMT.u9
open amv
variable {iota : Type*} [Countable iota] (lambda : iota → NNReal)
  (w : State iota) {T : ℝ} (hT : 0 ≤ T) (F : aiB iota T)
theorem ofb :
    IntervalIntegrable
      (fun s => -bff lambda w s + a2M lambda F s) volume 0 T ∧
      ∀ t : Icc (0 : ℝ) T,
        aea lambda (avR lambda w hT F t) =
          aea lambda w + ∫ s in (0 : ℝ)..(t : ℝ),
            -bff lambda w s + a2M lambda F s := by
  have hG : IntervalIntegrable (bff lambda w) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((hT9 lambda w hT).1.integrable (by norm_num))
  have hD := hU5 hT (Lp.memLp F) lambda
  refine ⟨hG.neg.add hD, ?_⟩
  intro t
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) T := by
    simpa only [uIcc_of_le t.property.1, uIcc_of_le hT] using
      (Icc_subset_Icc le_rfl t.property.2)
  have hsum : (∫ s in (0 : ℝ)..(t : ℝ),
      -bff lambda w s + a2M lambda F s) =
      -(∫ s in (0 : ℝ)..(t : ℝ), bff lambda w s) +
        ∫ s in (0 : ℝ)..(t : ℝ), a2M lambda F s := by
    simpa only [Pi.neg_apply, intervalIntegral.integral_neg] using
      intervalIntegral.integral_add ((hG.mono_set hsub).neg) (hD.mono_set hsub)
  rw [(dOA lambda w hT F).2.1 t,
    ofc lambda w t.property.1, hsum]
  change aea lambda w -
      (∫ s in (0 : ℝ)..(t : ℝ), bff lambda w s) +
      (∫ s in (0 : ℝ)..(t : ℝ), a2M lambda F s) = _
  abel
theorem tDX :
    ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      aII lambda w t + awD hT lambda F t -
          aea lambda (avR lambda w hT F ⟨t, ht⟩) =
        bff lambda w t + bsP lambda F t ∧
      (-bff lambda w t + a2M lambda F t) +
          (bff lambda w t + bsP lambda F t) = F t := by
  have hG : ck5 hT lambda F =ᵐ[aeL T] bsP lambda F :=
    (jpo hT (Lp.memLp F) lambda).coeFn_toLp
  filter_upwards [Lp.coeFn_add (cPT hT lambda F) (ck5 hT lambda F),
    ofd hT lambda F, hG,
    dOB hT (Lp.memLp F) lambda]
    with t hsum kXL kXM heq
  intro ht
  have tW : awD hT lambda F t =
      aD0 lambda F t + bsP lambda F t := by
    change (cPT hT lambda F + ck5 hT lambda F) t = _
    rw [hsum, Pi.add_apply, kXL, kXM]
  constructor
  · rw [(dOA lambda w hT F).2.1 ⟨t, ht⟩, tW,
      aII]
    abel
  · calc
      _ = a2M lambda F t + bsP lambda F t := by abel
      _ = F t := heq
theorem tDY
    {E : Type*} [Qh E] [Qm ℝ E] [CompleteSpace E]
    (A : State iota →L[ℝ] E) (t : Icc (0 : ℝ) T) :
    A (aea lambda (avR lambda w hT F t)) =
      A (aea lambda w) + ∫ s in (0 : ℝ)..(t : ℝ),
        A (-bff lambda w s + a2M lambda F s) := by
  obtain ⟨hD, anz⟩ := ofb lambda w hT F
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc (0 : ℝ) T := by
    simpa only [uIcc_of_le t.property.1, uIcc_of_le hT] using
      (Icc_subset_Icc le_rfl t.property.2)
  rw [anz t, map_add, A.intervalIntegral_comp_comm (hD.mono_set hsub)]
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.u9.csa
open amv
variable {iota : Type*} [Countable iota]
  [MeasurableSpace (State iota)]
  {lambda : iota → NNReal} {w : State iota} {T0 T : ℝ}
theorem ogr (N : csa lambda w T0)
    (hT0 : 0 < T0) (oQ : (N.bV9 : ℝ) < 1 / 2)
    {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r0 ∧ ∃ T : ℝ, ∃ hT : 0 < T, ∃ b9P : T ≤ T0,
      T ≤ 1 ∧
      let P := (czp lambda w hT.le).1.toLp (aII lambda w)
      2 * N.bV9 + 8 * N.aI9 * r +
        2 * N.aI9 * ‖P‖ + 2 * N.aOp * Real.sqrt T < 1 ∧
      ‖(N.restrict b9P).czq.toLp (fun t => N.toFun t 0)‖ <
        (1 - (2 * N.bV9 + 8 * N.aI9 * r +
          2 * N.aI9 * ‖P‖ + 2 * N.aOp * Real.sqrt T)) * r / 2 := by
  let d : ℝ := 1 - 2 * N.bV9
  have hd : 0 < d := by dsimp [d]; linarith only [oQ]
  let r : ℝ := min r0 (d / (32 * (N.aI9 + 1)))
  have hr : 0 < r := by dsimp [r]; exact lt_min hr0 (by positivity)
  have cPZ : r ≤ r0 := min_le_left _ _
  have aSD : r * (32 * (N.aI9 + 1)) ≤ d :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have aCM : 8 * N.aI9 * r ≤ d / 4 := by
    nlinarith only [aSD, hr.le]
  let q : ℝ := d / (16 * (N.aOp + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  have hX3 : q * (16 * (N.aOp + 1)) = d :=
    div_mul_cancel₀ d (by positivity)
  have jG : 2 * N.aOp * q ≤ d / 8 := by
    nlinarith only [hX3, hq.le]
  let a : ℝ := d / (16 * (N.aI9 + 1))
  let b : ℝ := d * r / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let Q : ℝ → ℝ := fun t => ‖aII lambda w t‖ ^ 2 + ‖N.toFun t 0‖ ^ 2
  have hP0 := (czp lambda w hT0.le).1
  have hQ : IntervalIntegrable Q volume 0 T0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le).mpr
      (((memLp_two_iff_integrable_sq_norm hP0.aestronglyMeasurable).mp hP0).add
        ((memLp_two_iff_integrable_sq_norm N.czq.aestronglyMeasurable).mp N.czq))
  have hcont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, Q s) (Icc 0 T0) := by
    simpa only [uIcc_of_le hT0.le] using
      intervalIntegral.continuousOn_primitive_interval' hQ (left_mem_uIcc : 0 ∈ uIcc 0 T0)
  obtain ⟨eta, jh, iJ⟩ := Metric.continuousWithinAt_iff.mp
    (hcont 0 ⟨le_rfl, hT0.le⟩) (min (a ^ 2) (b ^ 2))
      (lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb))
  let t : ℝ := min T0 (min 1 (min (q ^ 2) (eta / 2)))
  have ht : 0 < t := by
    dsimp [t]
    exact lt_min hT0 (lt_min zero_lt_one (lt_min (sq_pos_of_pos hq) (by positivity)))
  have epK : t ≤ T0 := min_le_left _ _
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htq : t ≤ q ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hX4 : t < eta := by
    have hle : t ≤ eta / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hle, jh]
  have yT : Real.sqrt t ≤ q := by
    nlinarith only [htq, hq.le, Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  have htrace : 2 * N.aOp * Real.sqrt t ≤ d / 8 :=
    (mul_le_mul_of_nonneg_left yT (by positivity)).trans jG
  have bED : (∫ s in (0 : ℝ)..t, Q s) < min (a ^ 2) (b ^ 2) := by
    have hdist := iJ ⟨ht.le, epK⟩
      (by simpa [Real.dist_eq, abs_of_nonneg ht.le] using hX4)
    simp only [intervalIntegral.integral_same, dist_zero_right, Real.norm_eq_abs] at hdist
    exact (le_abs_self (∫ s in (0 : ℝ)..t, Q s)).trans_lt hdist
  let P := (czp lambda w ht.le).1.toLp (aII lambda w)
  let Z := (N.restrict epK).czq.toLp (fun s => N.toFun s 0)
  have tGf : ‖P‖ ^ 2 = ∫ s, ‖aII lambda w s‖ ^ 2 ∂aeL t :=
    eLu (czp lambda w ht.le).1
  have tGg : ‖Z‖ ^ 2 = ∫ s, ‖N.toFun s 0‖ ^ 2 ∂aeL t :=
    eLu (N.restrict epK).czq
  have aqU : (∫ s, ‖aII lambda w s‖ ^ 2 ∂aeL t) +
      (∫ s, ‖N.toFun s 0‖ ^ 2 ∂aeL t) = ∫ s in (0 : ℝ)..t, Q s := by
    have hp := (czp lambda w ht.le).1
    have hz := (N.restrict epK).czq
    rw [intervalIntegral.integral_of_le ht.le]
    exact (integral_add ((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp)
      ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz)).symm
  have ogH : ‖P‖ ^ 2 + ‖Z‖ ^ 2 < min (a ^ 2) (b ^ 2) := by
    rw [tGf, tGg, aqU]
    exact bED
  have hPa : ‖P‖ ≤ a :=
    (sq_le_sq₀ (norm_nonneg P) ha.le).mp
      ((le_add_of_nonneg_right (sq_nonneg ‖Z‖)).trans (lt_min_iff.mp ogH).1.le)
  have hZb : ‖Z‖ < b :=
    (sq_lt_sq₀ (norm_nonneg Z) hb.le).mp
      ((le_add_of_nonneg_left (sq_nonneg ‖P‖)).trans_lt (lt_min_iff.mp ogH).2)
  have ck9 : 2 * N.aI9 * ‖P‖ ≤ d / 8 := by
    have heq : a * (16 * (N.aI9 + 1)) = d := div_mul_cancel₀ d (by positivity)
    have hp := mul_le_mul_of_nonneg_left hPa N.aI9.coe_nonneg
    nlinarith only [heq, hp, hPa, norm_nonneg P]
  have aaS : 2 * N.bV9 + 8 * N.aI9 * r +
      2 * N.aI9 * ‖P‖ + 2 * N.aOp * Real.sqrt t ≤ 1 - d / 2 := by
    have god : d = 1 - 2 * N.bV9 := rfl
    linarith only [god, aCM, ck9, htrace]
  refine ⟨r, hr, cPZ, t, ht, epK, ht1, by linarith only [aaS, hd], ?_⟩
  change ‖Z‖ < _
  dsimp only [b] at hZb
  nlinarith only [hZb, aaS, hr.le]
theorem ogu [BorelSpace (State iota)]
    (N : csa lambda w T) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    {r : ℝ} (hr : 0 < r)
    (aaS : 2 * N.bV9 + 8 * N.aI9 * r +
      2 * N.aI9 *
        ‖(czp lambda w hT).1.toLp (aII lambda w)‖ +
      2 * N.aOp * Real.sqrt T < 1)
    (hzero : ‖N.czq.toLp (fun t => N.toFun t 0)‖ <
      (1 - (2 * N.bV9 + 8 * N.aI9 * r +
        2 * N.aI9 *
          ‖(czp lambda w hT).1.toLp (aII lambda w)‖ +
        2 * N.aOp * Real.sqrt T)) * r / 2)
    (F : aiB iota T) (hF : ‖F‖ ≤ r) (nT : N.a8U hT F = F) :
    ‖F‖ < r / 2 := by
  have hdiff := N.grA hT hT1 hr.le F 0 hF
    (by simpa only [norm_zero] using hr.le)
  dsimp only at hdiff
  rw [nT, N.ogI hT, sub_zero] at hdiff
  have htri := norm_le_norm_sub_add F (N.czq.toLp (fun t => N.toFun t 0))
  nlinarith only [hdiff, htri, hzero, aaS]
end PoincareMT.u9.csa
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem hT6 (F : bY n M (Icc a b))
    (gamma : ℝ → M) (t : ℝ) (p8 : Function.Periodic gamma c9)
    (kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    let v := oc F (fun x _ => gamma x) t
    let ell := ∫ x in (0 : ℝ)..c9, v x
    0 < ell ∧ ∃ sigma : ℝ ≃ₜ ℝ,
      (∀ x, sigma x = ∫ y in (0 : ℝ)..x, v y) ∧
      ContDiff ℝ 2 (sigma : ℝ → ℝ) ∧ ContDiff ℝ 2 (sigma.symm : ℝ → ℝ) ∧
      sigma 0 = 0 ∧ (∀ x, 0 < deriv sigma x) ∧ (∀ y, 0 < deriv sigma.symm y) ∧
      (∀ x, sigma (x + c9) = sigma x + ell) ∧
      (∀ y, sigma.symm (y + ell) = sigma.symm y + c9) ∧
      Function.Periodic (fun y => gamma (sigma.symm y)) ell ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => gamma (sigma.symm y)) ∧
      (∀ y, jV (n := n) (fun z => gamma (sigma.symm z)) y ≠ 0) ∧
      (∀ y, oc F (fun z _ => gamma (sigma.symm z)) t y = 1) ∧
      (∀ y, (oc F (fun z _ => gamma (sigma.symm z)) t y ^ 2)⁻¹ = 1) ∧
      ∀ x, gamma (sigma.symm (sigma x)) = gamma x := by
  let v := oc F (fun x _ => gamma x) t
  let ell := ∫ x in (0 : ℝ)..c9, v x
  have hp : 0 < c9 := Real.two_pi_pos
  obtain ⟨hell, phi, oA, jw, hinv, hzero, akF, eLe, hshift, dy8,
    _, hq, _, oM, _⟩ :=
    grb F gamma t p8 kN ajq
  change 0 < ell at hell
  change ∀ x, phi x = (c9 / ell) * ∫ y in (0 : ℝ)..x, v y at oA
  change ∀ y, oc F (fun z _ => gamma (phi.symm z)) t y =
    ell / c9 at oM
  let c : ℝ := ell / c9
  have hc : 0 < c := div_pos hell hp
  let sigma : ℝ ≃ₜ ℝ := phi.trans (Homeomorph.mulLeft₀ c hc.ne')
  have hsig (x : ℝ) : sigma x = c * phi x := rfl
  have kXA (y : ℝ) : sigma.symm y = phi.symm ((c9 / ell) * y) := by
    change phi.symm (c⁻¹ * y) = _
    dsimp only [c]
    rw [inv_div]
  have oeW : (sigma : ℝ → ℝ) = fun x => c * phi x := funext hsig
  have kXB : (sigma.symm : ℝ → ℝ) =
      fun y => phi.symm ((c9 / ell) * y) := funext kXA
  have jg : 0 < c9 / ell := div_pos hp hell
  have tDH : ContDiff ℝ 2 (sigma : ℝ → ℝ) := by
    rw [oeW]
    exact contDiff_const.mul jw
  have kXC : ContDiff ℝ 2 (sigma.symm : ℝ → ℝ) := by
    rw [kXB]
    exact hinv.comp (contDiff_const.mul contDiff_id)
  have tDI (x : ℝ) : 0 < deriv sigma x := by
    have hd := ((jw.differentiable (by norm_num) x).hasDerivAt.const_mul c)
    rw [oeW, hd.deriv]
    exact mul_pos hc (akF x)
  have oeX (y : ℝ) : 0 < deriv sigma.symm y := by
    have hd := ((hinv.differentiable (by norm_num)
      ((c9 / ell) * y)).hasDerivAt).comp y
        ((hasDerivAt_id y).const_mul (c9 / ell))
    simp only [Function.comp_def, mul_one] at hd
    rw [kXB, hd.deriv]
    exact mul_pos (eLe _) jg
  have tDJ (x : ℝ) : sigma (x + c9) = sigma x + ell := by
    rw [hsig, hshift, hsig]
    dsimp only [c]
    field_simp
  have oeY (y : ℝ) : sigma.symm (y + ell) = sigma.symm y + c9 := by
    rw [kXA, kXA]
    have heq : (c9 / ell) * (y + ell) = (c9 / ell) * y + c9 := by
      field_simp [hell.ne']
    rw [heq, dy8]
  have hP6 (y : ℝ) :
      oc F (fun z _ => gamma (sigma.symm z)) t y = 1 := by
    simp only [kXB]
    calc
      _ = (c9 / ell) *
          oc F (fun z _ => gamma (phi.symm z)) t ((c9 / ell) * y) :=
        cr5 F (fun z _ => gamma (phi.symm z))
          (hq.mdifferentiable (by norm_num) _)
          (by simpa only [id_eq, mul_one] using
            (hasDerivAt_id y).const_mul (c9 / ell)) jg.le
      _ = 1 := by rw [oM]; field_simp [hell.ne']
  refine ⟨hell, sigma, ?_, tDH, kXC, ?_, tDI, oeX,
    tDJ, oeY, ?_, kN.comp kXC.contMDiff, ?_, hP6, ?_, ?_⟩
  · intro x
    change sigma x = ∫ y in (0 : ℝ)..x, v y
    rw [hsig, oA]
    dsimp only [c]
    field_simp
  · rw [hsig, hzero, mul_zero]
  · intro y
    dsimp only
    rw [oeY, p8]
  · intro y
    rw [b47 (kN.mdifferentiable (by norm_num) _)
      ((kXC.differentiable (by norm_num) y).hasDerivAt)]
    exact smul_ne_zero (oeX y).ne' (ajq _)
  · intro y
    rw [hP6]
    norm_num
  · intro x
    rw [sigma.symm_apply_apply]
end PoincareMT.u9
end
section
open MeasureTheory Set Filter AddCircle
open scoped Topology
namespace PoincareMT.u9
open PoincareMT.amv
open PoincareMT.kZg
open PoincareMT.grQ
variable {L : ℝ} {ι : Type*} [Fintype ι]
private noncomputable def aOq (L : ℝ) :
    (ℤ × Fin 2) × ι → NNReal := fun p => aTn L p.1
private theorem tIf {ι : Type*} [Countable ι] (L : ℝ) (k : ℕ)
    (u : State ((ℤ × Fin 2) × ι)) :
    ∀ p, aIe (aOq L) k u p =
      (bqk (aOq L) k ((p.1.1, (0 : Fin 2)), p.2))⁻¹ * u p := by
  intro p
  rfl
theorem kZh (k : ℕ)
    (u : State ((ℤ × Fin 2) × ι)) (a : ℝ) :
    arK (L := L) a
        (aIe (aOq L) k u) =
      aIe (aOq L) k
        (arK (L := L) a u) := by
  have h := kZi (L := L)
    (m := fun q : ℤ × ι =>
      (bqk (aOq L) k ((q.1, (0 : Fin 2)), q.2))⁻¹)
    u (aIe (aOq L) k u)
    (tIf L k u) a
  apply lp.ext
  funext p
  have hp := h p
  have aiL : bqk (aOq L) k p =
      bqk (aOq L) k ((p.1.1, (0 : Fin 2)), p.2) := by
    unfold bqk aOq
    change (Real.sqrt (1 + (aTn L p.1 : ℝ)) ^ k) =
      Real.sqrt (1 + (aTn L (p.1.1, (0 : Fin 2)) : ℝ)) ^ k
    rfl
  rw [c80]
  rw [aiL]
  exact hp
theorem ohs (t : NNReal)
    (u : State ((ℤ × Fin 2) × ι)) (a : ℝ) :
    arK (L := L) a
        (aKK (aOq L) t u) =
      aKK (aOq L) t
        (arK (L := L) a u) := by
  have h := kZi (L := L)
    (m := fun q : ℤ × ι =>
      Real.exp (-(t : ℝ) * aOq L ((q.1, (0 : Fin 2)), q.2)))
    u (aKK (aOq L) t u) (by
      intro p
      rfl) a
  apply lp.ext
  funext p
  have hp := h p
  change _ = Real.exp (-(t : ℝ) * aOq L p) * _
  simpa only [aOq, aTn] using hp
theorem jp0
    (u : State ((ℤ × Fin 2) × ι)) (a : ℝ) :
    arK (L := L) a
        (aea (aOq L) u) =
      aea (aOq L)
        (arK (L := L) a u) := by
  have h := kZi (L := L)
    (m := fun q : ℤ × ι =>
      (Real.sqrt (1 + aOq L ((q.1, (0 : Fin 2)), q.2)))⁻¹)
    u (aea (aOq L) u) (by
      intro p
      simp only [aea, eIy]
      simp [aOq, aTn, one_div]) a
  apply lp.ext
  funext p
  have hp := h p
  calc
    arK (L := L) a
        (aea (aOq L) u) p =
        (Real.sqrt (1 + aOq L
          ((p.1.1, (0 : Fin 2)), p.2)))⁻¹ *
          arK (L := L) a u p := hp
    _ = aea (aOq L)
        (arK (L := L) a u) p := by
      simp [aea, eIy, aOq,
        aTn, one_div]
theorem oht
    {κ : Type*} [Countable κ] (lambda : κ → NNReal) :
    Function.Injective (aea lambda) := by
  intro u v h
  apply lp.ext
  funext i
  have hi := congrArg (fun z : State κ => z i) h
  change (1 / Real.sqrt (1 + (lambda i : ℝ))) * u i =
    (1 / Real.sqrt (1 + (lambda i : ℝ))) * v i at hi
  exact mul_left_cancel₀ (by positivity : (1 / Real.sqrt (1 + (lambda i : ℝ))) ≠ 0) hi
theorem tH8
    (μ : Measure ℝ) :
    Qo (fun z : ℝ × Lp (State ((ℤ × Fin 2) × ι)) 2 μ =>
      (arK (L := L) z.1).compLpL 2 μ z.2) := by
  apply tIg
    (A := arK (L := L)) μ (K := 1) zero_le_one
  · intro a
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [(epJ a u).2,
      one_mul] using (le_refl (‖u‖))
  · exact kZe (L := L)
theorem tH9
    (μ : Measure ℝ) (F : Lp (State ((ℤ × Fin 2) × ι)) 2 μ) :
  (arK (L := L) 0).compLpL 2 μ F = F := by
  rw [jpP (L := L) (ι := ι)]
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.id ℝ
    (State ((ℤ × Fin 2) × ι))).coeFn_compLpL F] with t hact
  simpa using hact
private theorem ohu
    {T : ℝ} (hT : 0 ≤ T)
    (F : aiB ((ℤ × Fin 2) × ι) T) (a : ℝ) :
    dlX (aOq L) hT
        (arK (L := L) a)
        (arK (L := L) a) F =
      (arK (L := L) a).compLpL
        2 (aeL T) F := by
  let D := arK (L := L) (ι := ι) a
  have lV : ∀ z, D (aIe (aOq L) 2 z) =
      aIe (aOq L) 2 (D z) := by
    intro z
    exact kZh (L := L) 2 z a
  have hgen : (bqo (aOq L)).comp D =
      D.comp (bqo (aOq L)) := by
    apply ContinuousLinearMap.ext
    intro z
    change bqo (aOq L) (D z) =
      D (bqo (aOq L) z)
    simp only [bqo, sub_apply, map_sub,
      ContinuousLinearMap.id_apply]
    rw [lV]
  have hcomm : dOU (aOq L) D D = 0 := by
    unfold dOU
    rw [hgen]
    simp
  unfold dlX
  rw [hcomm]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add
      ((arK (L := L) a).compLpL
        2 (aeL T) F)
      ((0 : State ((ℤ × Fin 2) × ι) →L[ℝ]
        State ((ℤ × Fin 2) × ι)).compLpL 2 (aeL T)
        (awD hT (aOq L) F)),
    (0 : State ((ℤ × Fin 2) × ι) →L[ℝ]
      State ((ℤ × Fin 2) × ι)).coeFn_compLpL
      (awD hT (aOq L) F)] with t hadd hzero
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hzero]
  simp
theorem tIh
    {T : ℝ} (hT : 0 ≤ T)
    (F : aiB ((ℤ × Fin 2) × ι) T) (a : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    aD0 (aOq L)
        ((arK (L := L) a).compLpL
          2 (aeL T) F) t =
      arK (L := L) a
        (aD0 (aOq L) F t) := by
  rw [← ohu
    (L := L) hT F a]
  apply kZj
    (aOq L) hT _ _ _ F ht
  intro z
  exact kZh (L := L) 2 z a
theorem tHW
    {T : ℝ} (hT : 0 ≤ T)
    (F : aiB ((ℤ × Fin 2) × ι) T) (a : ℝ) :
    awD hT (aOq L)
        ((arK (L := L) a).compLpL
          2 (aeL T) F) =ᵐ[aeL T]
      fun t => arK (L := L) a
        (awD hT (aOq L) F t) := by
  rw [← ohu
    (L := L) hT F a]
  apply ohv
    (aOq L) hT _ _ _ F
  intro z
  exact kZh (L := L) 2 z a
theorem kXP
    {T : ℝ} (hT : 0 ≤ T)
    (w : State ((ℤ × Fin 2) × ι))
    (F : aiB ((ℤ × Fin 2) × ι) T) (a : ℝ)
    (t : Icc (0 : ℝ) T) :
    avR (aOq L)
        (arK (L := L) a w) hT
        ((arK (L := L) a).compLpL
          2 (aeL T) F) t =
      arK (L := L) a
        (avR (aOq L) w hT F t) := by
  let D := arK (L := L) (ι := ι) a
  let J := aea
    (aOq L : (ℤ × Fin 2) × ι → NNReal)
  have hleft := (dOA (aOq L)
    (D w) hT (D.compLpL 2 (aeL T) F)).2.1 t
  have hright := (dOA (aOq L)
    w hT F).2.1 t
  have hJ : J (avR (aOq L) (D w) hT
      (D.compLpL 2 (aeL T) F) t) =
      J (D (avR (aOq L) w hT F t)) := by
    calc
      J (avR (aOq L) (D w) hT
          (D.compLpL 2 (aeL T) F) t) =
          aKK (aOq L) (t : ℝ).toNNReal (J (D w)) +
            aD0 (aOq L)
              (D.compLpL 2 (aeL T) F) t := hleft
      _ = aKK (aOq L) (t : ℝ).toNNReal
            (D (J w)) +
            D (aD0 (aOq L) F t) := by
          rw [jp0
              (L := L) w a,
            tIh
              (L := L) hT F a t.property]
      _ = D (aKK (aOq L) (t : ℝ).toNNReal (J w) +
            aD0 (aOq L) F t) := by
          rw [map_add, ohs
            (L := L) (t : ℝ).toNNReal (J w) a]
      _ = J (D (avR (aOq L) w hT F t)) := by
          rw [← hright]
          exact jp0
            (L := L) (avR (aOq L) w hT F t) a
  exact oht (aOq L) hJ
theorem tHX
    (w : State ((ℤ × Fin 2) × ι)) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    aII (aOq L)
        (arK (L := L) a w) t =
      arK (L := L) a
        (aII (aOq L) w t) := by
  let D := arK (L := L) (ι := ι) a
  let J := aea
    (aOq L : (ℤ × Fin 2) × ι → NNReal)
  apply oht (aOq L)
  calc
    J (aII (aOq L) (D w) t) =
        aKK (aOq L) t.toNNReal (D w) :=
      (kZc (aOq L) (D w) ht).1
    _ = D (aKK (aOq L) t.toNNReal w) := by
      rw [ohs
        (L := L) t.toNNReal w a]
    _ = D (J (aII (aOq L) w t)) := by
      rw [(kZc (aOq L) w ht).1]
    _ = J (D (aII (aOq L) w t)) := by
      exact jp0
        (L := L) (aII (aOq L) w t) a
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u v w
namespace PoincareMT.M30.j1i
open PoincareMT.nF.iG PoincareMT.Proofs.nF.bvM
open PoincareMT.Proofs.nF.bFS
section Atlas
variable {M : Type v} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {X : ℕ → Type u} [∀ k, Qb (X k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (X k)]
  [∀ k, Qd (𝓡 3) ∞ (X k)] {ι : Type w} [Finite ι]
set_option maxHeartbeats 800000 in
theorem yS7
    (g : RiemannianMetric 3 M) (h : ∀ k, RiemannianMetric 3 (X k))
    (e : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) M (X k) ∞)
    (q : ι → M) (L : ι → Set (Qa ℝ (Fin 3)))
    (hL : ∀ i, Qn (L i))
    (htarget : ∀ i, L i ⊆ (extChartAt (𝓡 3) (q i)).target)
    (m : ℕ)
    (qO : ∀ i r, r ≤ m → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ r
        ((h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm)))
      (iteratedFDeriv ℝ r (g.c7 (extChartAt (𝓡 3) (q i)).symm))
      atTop (L i)) :
    ∃ c B : ℝ, 0 < c ∧ 1 ≤ B ∧ ∀ᶠ k in atTop, ∀ i x, x ∈ L i →
      (∀ v : Qa ℝ (Fin 3), c * ‖v‖ ^ 2 ≤
        (h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm) x v v) ∧
      ∀ r ≤ m, ‖iteratedFDeriv ℝ r
        ((h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm)) x‖ ≤ B := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have af9 (i : ι) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ x ∈ L i, ∀ v : Qa ℝ (Fin 3), c * ‖v‖ ^ 2 ≤
        (h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm) x v v := by
    let B0 := g.c7 (extChartAt (𝓡 3) (q i)).symm
    have afe : ContinuousOn B0 (L i) :=
      (g.apf (q i)).continuousOn.mono (htarget i)
    have hpos : ∀ x ∈ L i, ∀ v : Qa ℝ (Fin 3), v ≠ 0 →
        0 < B0 x v v := by
      intro x hx v hv
      have hAv : mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q i)).symm x v ≠ 0 := by
        intro hzero
        obtain ⟨A, hA⟩ := g.aDh (q i) (htarget i hx)
        apply hv
        apply A.injective
        change (A : EuclideanSpace ℝ (Fin 3) →L[ℝ]
          Qa ℝ (Fin 3) →L[ℝ] ℝ) v = A 0
        rw [map_zero, hA]
        ext z
        change g.inner _
          (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q i)).symm x v)
          (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q i)).symm x z) = 0
        rw [hzero]
        simp +instances only [map_zero, zero_apply]
      exact g.pos _ _ hAv
    obtain ⟨c, hc, nW⟩ := bVW (hL i) afe hpos
    have hzero : TendstoUniformlyOn
        (fun k => (h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm))
        B0 atTop (L i) :=
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → Qa ℝ (Fin 3))).comp_tendstoUniformlyOn
          (qO i 0 (Nat.zero_le m))
    refine ⟨c / 2, half_pos hc, ?_⟩
    filter_upwards [(Metric.tendstoUniformlyOn_iff
      (α := Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)).mp
        hzero (c / 2) (half_pos hc)]
      with k hk
    intro x hx v
    let B := (h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm) x
    have zL : ‖B - B0 x‖ ≤ c / 2 := by
      calc
        ‖B - B0 x‖ = dist (B0 x) B := (dist_eq_norm' (B0 x) B).symm
        _ ≤ c / 2 := (hk x hx).le
    have hval : B0 x v v - B v v ≤ ‖(B - B0 x) v v‖ := by
      calc
        B0 x v v - B v v ≤ |B0 x v v - B v v| := le_abs_self _
        _ = |B v v - B0 x v v| := abs_sub_comm _ _
        _ = ‖(B - B0 x) v v‖ := by rw [Real.norm_eq_abs]; rfl
    have hnorm := (B - B0 x).le_opNorm₂ v v
    have yJ := mul_le_mul_of_nonneg_right zL (sq_nonneg ‖v‖)
    have hdiff : B0 x v v - B v v ≤ c / 2 * ‖v‖ ^ 2 :=
      hval.trans (hnorm.trans (by nlinarith only [yJ]))
    change c / 2 * ‖v‖ ^ 2 ≤ B v v
    linarith only [hdiff, nW x hx v]
  choose c hc afR using af9
  have yTa (i : ι × Fin (m + 1)) : ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ k in atTop, ∀ x ∈ L i.1,
        ‖iteratedFDeriv ℝ i.2
          ((h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i.1)).symm)) x‖ ≤ B := by
    apply (qO i.1 i.2 (by omega)).fNW (hL i.1)
    intro x hx
    have hcont := (g.apf (q i.1)).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) (q i.1)).mem_nhds (htarget i.1 hx))
    exact (hcont.continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  choose B hB nQ using yTa
  let lower : Option ι → ℝ := fun i => i.elim 1 c
  let c0 := Finset.univ.inf' Finset.univ_nonempty lower
  let B0 := 1 + ∑ i, B i
  have hc0 : 0 < c0 := by
    apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    intro i _
    cases i with
    | none => exact zero_lt_one
    | some i => exact hc i
  have hc_le (i : ι) : c0 ≤ c i := Finset.inf'_le lower (Finset.mem_univ (some i))
  have jtX : 0 ≤ ∑ i, B i := Finset.sum_nonneg (fun i _ => (by linarith [hB i]))
  have hB0 : 1 ≤ B0 := by dsimp only [B0]; linarith
  have hB_le (i : ι × Fin (m + 1)) : B i ≤ B0 := by
    have hh : B i ≤ ∑ j, B j := Finset.single_le_sum
      (fun j _ => zero_le_one.trans (hB j)) (Finset.mem_univ i)
    dsimp only [B0]
    linarith
  refine ⟨c0, B0, hc0, hB0, ?_⟩
  filter_upwards [Filter.eventually_all.mpr afR, Filter.eventually_all.mpr nQ]
    with k hk hkj
  intro i x hx
  constructor
  · intro v
    exact (mul_le_mul_of_nonneg_right (hc_le i) (sq_nonneg ‖v‖)).trans (hk i x hx v)
  · intro r hr
    let j : ι × Fin (m + 1) := (i, ⟨r, Nat.lt_succ_of_le hr⟩)
    exact (hkj j x hx).trans (hB_le j)
end Atlas
section Source
variable {ι : Type w} {X : ι → Type u} [∀ i, Qb (X i)]
  [∀ i, Qc (Qa ℝ (Fin 3)) (X i)]
  [∀ i, Qd (𝓡 3) ∞ (X i)] {h : ∀ i, RiemannianMetric 3 (X i)}
theorem yS8
    (N : ∀ i, d9 (h i)) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1)
    (oQ : ∀ i, (N i).epsilon = epsilon) {B : ℝ}
    (jg : ∀ i, (N i).scale ^ 2 ≤ B)
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (m : ℕ) (hm : m ≤ ⌊epsilon⁻¹⌋₊) :
    akd m
      (fun i => (h i).c7 (aqY (N i) (q i) (s i)))
      (fun _ => 0) := by
  have hj := gym
    N hepsilon cQ oQ m hm q s hs
  have hc (i : ι) : Qe ℝ ∞ (bmL (N i) (q i) (s i)) 0 := by
    apply (eti (N i) (q i) (s i)).contDiffAt
    apply (bTf (N i) (q i) (s i)).mem_nhds
    apply cgq
    simpa only [oQ] using hs i
  have hcb (i : ι) : ‖(N i).scale ^ 2‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact jg i
  apply (hj.oRO hc (fun i => (N i).scale ^ 2) hcb).congr_germ
  intro i
  filter_upwards [] with x
  exact (jCB (N i) (q i) (s i) x).symm
end Source
end PoincareMT.M30.j1i
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.nF
theorem u8C
    {n : ℕ} {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qd (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    {δ R ρ : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → bS0 (g k) (p k)
      (δ j) (R j) (ρ j) (N j))
    (Dg : ∀ k, aO (g k))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, 2 * ρ j < R j)
    (hstep : ∀ j, 4 * δ (j + 1) ≤ 2 * δ j)
    (aV7 : ∀ ε : ℝ, 0 < ε → ∃ j, 4 * δ j ≤ ε)
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (kq : ∀ j l, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ x ∈ aYY (g k) (p k) (2 * δ j),
        (Dg k).aah l x ≤ C) :
    Nonempty (asG g p) := by
  classical
  let U : ℕ → Set (Qa ℝ (Fin n)) := fun _ => ball 0 1
  let hU : ∀ i, IsOpen (U i) := fun _ => isOpen_ball
  let : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
  let : ∀ i, Qc (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qd (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let : Qc (Qa ℝ (Fin n))
      (ball (0 : Qa ℝ (Fin n)) 1) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : Qd (𝓡 n) ∞ (ball (0 : Qa ℝ (Fin n)) 1) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isManifold_singleton
  let : LocallyCompactSpace (ball (0 : Qa ℝ (Fin n)) 1) :=
    isOpen_ball.locallyCompactSpace
  let e := bcn cover
  have kF (j : ℕ) : ρ j / 2 ≤ R j := by
    have := hρ j
    have := hρR j
    linarith
  have kL (j : ℕ) : ρ j < R j := by
    have := hρ j
    have := hρR j
    linarith
  choose L c hc he jG using u8D cover hdist hρ
  have hopen := jBh cover hρ kF
  have hsmooth := llI cover hρ kF
  have hconn (k : ℕ) (x : M k) (r : ℝ) : IsPreconnected (ball x r) := by
    rw [jBa (g := fun k _ => g k) hdist]
    exact (g k).isPreconnected_ball x r
  have qO := u8E cover Dg
    hρ kL kq
  have hsource (i k : ℕ) : Qg ℝ ∞
      ((g k).c7
        (adN.aeT U hU (i := i) (e k i)))
      (U i) := by
    intro x hx
    exact ((g k).aii
      ((adN.caY U hU (i := i) (e := e k i)
        (hsmooth k i).contMDiff).contMDiffAt ((hU i).mem_nhds hx))).contDiffWithinAt
  obtain ⟨σ, hσ, B, aHj, bfJ⟩ := llP hU
    (fun i k => (g k).c7
      (adN.aeT U hU (i := i) (e k i)))
    hsource qO
  obtain ⟨τ, hτ, D, hD⟩ := adN.fNU (fun k => e (σ k))
    L (fun k i => he i (σ k)) (fun i j x y => by
      obtain ⟨C, hC⟩ := u8F cover hdist hρ hρR i j
      exact ⟨C, fun k => hC (σ k) x y⟩)
  let φ := σ ∘ τ
  have hφ : StrictMono φ := hσ.comp hτ
  have dnw : ∀ i, ax4 (U i)
      (fun k => (g (φ k)).c7
        (adN.aeT U hU (i := i) (e (φ k) i))) := by
    intro i K hK hKU m
    obtain ⟨C, hC⟩ := qO i K hK hKU m
    exact ⟨C, hφ.tendsto_atTop.eventually hC⟩
  have aBS : ∀ i K, Qn K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ (g (φ k)).c7
          (adN.aeT U hU (i := i) (e (φ k) i)) x v v := by
    intro i K _hK hKU
    obtain ⟨a, ha, htail⟩ :=
      u8G cover hρ kF i
    refine ⟨a, ha, (hφ.tendsto_atTop.eventually htail).mono fun k hk x hx v => ?_⟩
    exact hk x (hKU hx) v
  have hbound := adN.ePb
    U hU (fun i j x y =>
      (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    L (fun k i => he i (φ k)) c hc (fun k i => jG i (φ k))
    (fun k => hopen (φ k)) (fun k => hconn (φ k)) (fun k => hsmooth (φ k))
    (fun k => g (φ k)) dnw aBS
  apply u8A cover hρ kF hstep aV7
    hφ hD L (fun k i => he i (φ k)) c hc (fun k i => jG i (φ k))
    hconn hbound B aHj
  · intro i m K hK hKU V hV
    exact hτ.tendsto_atTop.eventually (bfJ i m K hK hKU V hV)
  · intro i x hx
    obtain ⟨a, ha, hbound⟩ := aBS i {x} isCompact_singleton
      (singleton_subset_iff.mpr hx)
    exact ⟨a, ha, hbound.mono fun _ hk => hk x (mem_singleton x)⟩
theorem u8H
    {n : ℕ} {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qd (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    {δ R ρ : ℕ → ℝ} {N : ℕ → ℕ}
    (Dg : ∀ k, aO (g k))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, 2 * ρ j < R j)
    (hstep : ∀ j, 4 * δ (j + 1) ≤ 2 * δ j)
    (aV7 : ∀ ε : ℝ, 0 < ε → ∃ j, 4 * δ j ≤ ε)
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (kq : ∀ j l, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ x ∈ aYY (g k) (p k) (2 * δ j),
        (Dg k).aah l x ≤ C)
    (hcovers : ∀ j, ∀ᶠ k in atTop,
      Nonempty (bS0 (g k) (p k) (δ j) (R j) (ρ j) (N j))) :
    Nonempty (asG g p) := by
  classical
  obtain ⟨τ, hτ, u8I⟩ := Poincare.dBC hcovers
  let cover := fun k j (hjk : j ≤ k) => Classical.choice (u8I k j hjk)
  have bl8 : ∀ j l, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ x ∈ aYY (g (τ k)) (p (τ k)) (2 * δ j),
        (Dg (τ k)).aah l x ≤ C := by
    intro j l
    obtain ⟨C, hC, htail⟩ := kq j l
    exact ⟨C, hC, hτ.tendsto_atTop.eventually htail⟩
  obtain ⟨G⟩ := u8C cover (fun k => Dg (τ k))
    hρ hρR hstep aV7 (fun k => hdist (τ k)) bl8
  exact ⟨G.reindex hτ⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
variable {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, T2Space (M k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qd (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k}
theorem u9k
    (G : asG g p) :
    letI := G.f9.topologicalSpace
    ∀ (j : ℕ) (delta : ℝ), 0 < delta →
      ∃ ell : ℕ, ∀ᶠ k in atTop, ell ≤ k ∧
        ∀ (gamma : ℝ → M (G.subsequence k)) (a b : ℝ), a ≤ b →
          ContinuousOn gamma (Icc a b) →
          MapsTo gamma (Icc a b) (baB (g (G.subsequence k)) delta) →
          gamma a ∈ G.embedding k '' G.exhaustion j →
          MapsTo gamma (Icc a b) (G.embedding k '' G.exhaustion ell) := by
  let := G.f9.topologicalSpace
  intro j delta hdelta
  obtain ⟨rho, jD, agz⟩ := G.oPF j
  let eta := min delta rho
  have jh : 0 < eta := lt_min hdelta jD
  obtain ⟨ell, aR7⟩ := G.gxK eta jh
  refine ⟨ell, ?_⟩
  filter_upwards [agz, aR7] with k ePd bqR
  refine ⟨bqR.1, ?_⟩
  intro gamma a b hab kN l7 hstart
  obtain ⟨x, hx, u9l⟩ := hstart
  have axB : gamma a ∈ aYY
      (g (G.subsequence k)) (p (G.subsequence k)) eta :=
    gxL _ _ (min_le_right _ _)
      (ePd ⟨x, subset_closure hx, u9l⟩)
  have hreg : gamma '' Icc a b ⊆ baB (g (G.subsequence k)) eta := by
    rintro _ ⟨t, ht, rfl⟩
    exact gxN _ (min_le_left _ _) (l7 ht)
  have hconn := isPreconnected_Icc.image gamma kN
  have hcomp : gamma '' Icc a b ⊆ aYY
      (g (G.subsequence k)) (p (G.subsequence k)) eta := by
    change gamma '' Icc a b ⊆ connectedComponentIn _ _
    rw [connectedComponentIn_eq axB]
    exact hconn.subset_connectedComponentIn
      (mem_image_of_mem gamma (left_mem_Icc.mpr hab)) hreg
  intro t ht
  exact bqR.2 (hcomp (mem_image_of_mem gamma ht))
end PoincareMT.nF.asG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.nF.iG bvM
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vfc
    {X : Type v} [Qb X]
    [Qc (Qa ℝ (Fin 3)) X] [Qd (𝓡 3) ∞ X]
    (gX : RiemannianMetric 3 X)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞) (N : d9 g)
    (w7 : N.carrier ⊆ e.source) (q : aZ) (s : ℝ) (p : M)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ bTg N q s)
    (hp : aqY N q s x ∈ (extChartAt (𝓡 3) p).source) :
    gX.c7 (e ∘ aqY N q s) x =
      (gX.c7 (e ∘ (extChartAt (𝓡 3) p).symm)
        ((extChartAt (𝓡 3) p) (aqY N q s x))).bilinearComp
          (fderiv ℝ ((extChartAt (𝓡 3) p) ∘ aqY N q s) x)
          (fderiv ℝ ((extChartAt (𝓡 3) p) ∘ aqY N q s) x) := by
  let c := extChartAt (𝓡 3) p
  let f := aqY N q s
  let psi := c ∘ f
  let e₀ := (Diffeomorph.refl (𝓡 3) M ∞).toPartialDiffeomorph
  have c7a : N.carrier ⊆ e₀.target := fun _ _ => mem_univ _
  have hx₀ : x ∈ fha e₀ N q s p := ⟨hx, hp⟩
  have hU := fOt e₀ N c7a q s p
  have aad : Qe ℝ ∞ psi x :=
    (ifi e₀ N c7a q s p).contDiffAt (hU.mem_nhds hx₀)
  have a6y : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm (psi x) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (c.map_source hp))
  have he : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e (c.symm (psi x)) := by
    rw [show c.symm (psi x) = f x from c.left_inv hp]
    exact e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds
      (w7 (jCz N q s hx)))
  have heq : (e ∘ c.symm) ∘ psi =ᶠ[𝓝 x] e ∘ f := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    change e (c.symm (c (f y))) = e (f y)
    have hfy : f y ∈ c.source := hy.2
    rw [c.left_inv hfy]
  rw [← gX.esS₉₉ heq]
  exact gX.eO6 ((he.comp (psi x) a6y).mdifferentiableAt (by simp))
    (aad.differentiableAt (by simp))
theorem vfd
    {X : Type v} [Qb X]
    [Qc (Qa ℝ (Fin 3)) X] [Qd (𝓡 3) ∞ X]
    (gX : RiemannianMetric 3 X)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞) (N : d9 g)
    (w7 : N.carrier ⊆ e.source) (q : aZ) {s : ℝ} (p : M)
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hp : N.cO (q, s) ∈ (extChartAt (𝓡 3) p).source) :
    (fun x => gX.c7 (e ∘ aqY N q s) x -
        g.c7 (aqY N q s) x) =ᶠ[𝓝 0]
      (fun x => (gX.c7 (e ∘ (extChartAt (𝓡 3) p).symm)
          ((extChartAt (𝓡 3) p) (aqY N q s x)) -
        g.c7 (extChartAt (𝓡 3) p).symm
          ((extChartAt (𝓡 3) p) (aqY N q s x))).bilinearComp
            (fderiv ℝ ((extChartAt (𝓡 3) p) ∘ aqY N q s) x)
            (fderiv ℝ ((extChartAt (𝓡 3) p) ∘ aqY N q s) x)) := by
  let e₀ := (Diffeomorph.refl (𝓡 3) M ∞).toPartialDiffeomorph
  have c7a : N.carrier ⊆ e₀.target := fun _ _ => mem_univ _
  have hzero := ifh e₀ N q hs p hp
  filter_upwards [(fOt e₀ N c7a q s p).mem_nhds hzero]
    with x hx
  rw [vfc gX e N w7 q s p hx.1 hx.2]
  have abE := oSf g e₀ N c7a q s p hx
  change g.c7 (aqY N q s) x = _ at abE
  rw [abE]
  rfl
theorem vfe
    {ι : Type*} {X : ι → Type v} [∀ i, Qb (X i)]
    [∀ i, Qc (Qa ℝ (Fin 3)) (X i)]
    [∀ i, Qd (𝓡 3) ∞ (X i)]
    (gX : ∀ i, RiemannianMetric 3 (X i))
    (e : ∀ i, PartialDiffeomorph (𝓡 3) (𝓡 3) M (X i) ∞) (N : d9 g)
    (w7 : ∀ i, N.carrier ⊆ (e i).source)
    (q : ι → aZ) (s : ι → ℝ) (p : ι → M)
    (hs : ∀ i, s i ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hp : ∀ i, N.cO (q i, s i) ∈ (extChartAt (𝓡 3) (p i)).source)
    (m : ℕ) (stage : ι → ℕ)
    (hmap : akd m
      (fun i => fderiv ℝ ((extChartAt (𝓡 3) (p i)) ∘ aqY N (q i) (s i)))
      (fun _ => 0))
    (yJ : ∀ delta : ℝ, 0 < delta → ∃ K : ℕ, ∀ i, K ≤ stage i →
      ∀ r ≤ m, ‖iteratedFDeriv ℝ r
          ((gX i).c7 ((e i) ∘ (extChartAt (𝓡 3) (p i)).symm))
          ((extChartAt (𝓡 3) (p i)) (N.cO (q i, s i))) -
        iteratedFDeriv ℝ r (g.c7 (extChartAt (𝓡 3) (p i)).symm)
          ((extChartAt (𝓡 3) (p i)) (N.cO (q i, s i)))‖ ≤ delta) :
    ∀ rho : ℝ, 0 < rho → ∃ K : ℕ, ∀ i, K ≤ stage i → ∀ r ≤ m,
      ‖iteratedFDeriv ℝ r (fun x =>
        (gX i).c7 ((e i) ∘ aqY N (q i) (s i)) x -
        g.c7 (aqY N (q i) (s i)) x) 0‖ ≤ rho := by
  let e₀ := (Diffeomorph.refl (𝓡 3) M ∞).toPartialDiffeomorph
  have c7a : N.carrier ⊆ e₀.target := fun _ _ => mem_univ _
  let psi := fun i => (extChartAt (𝓡 3) (p i)) ∘ aqY N (q i) (s i)
  let B := fun i => (gX i).c7 ((e i) ∘ (extChartAt (𝓡 3) (p i)).symm)
  let L := fun i => g.c7 (extChartAt (𝓡 3) (p i)).symm
  have aad (i : ι) : Qe ℝ ∞ (psi i) 0 :=
    (ifi e₀ N c7a (q i) (s i) (p i)).contDiffAt
      ((fOt e₀ N c7a (q i) (s i) (p i)).mem_nhds
        (ifh e₀ N (q i) (hs i) (p i) (hp i)))
  have hzero (i : ι) : psi i 0 =
      (extChartAt (𝓡 3) (p i)) (N.cO (q i, s i)) := by
    dsimp only [psi, Function.comp_apply]
    rw [dRy]
  have a6y (i : ι) : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (extChartAt (𝓡 3) (p i)).symm (psi i 0) := by
    apply (contMDiffOn_extChartAt_symm (p i)).contMDiffAt
    apply (isOpen_extChartAt_target (p i)).mem_nhds
    rw [hzero]
    exact (extChartAt (𝓡 3) (p i)).map_source (hp i)
  have hB (i : ι) : Qe ℝ ∞ (B i) (psi i 0) := by
    apply (gX i).aii
    apply ContMDiffAt.comp _ _ (a6y i)
    apply (e i).contMDiffOn_toFun.contMDiffAt
    apply (e i).open_source.mem_nhds
    rw [hzero, (extChartAt (𝓡 3) (p i)).left_inv (hp i)]
    exact w7 i (N.btu _ (hs i))
  have hL (i : ι) : Qe ℝ ∞ (L i) (psi i 0) :=
    g.aii (a6y i)
  have hE : ∀ delta : ℝ, 0 < delta → ∃ K : ℕ, ∀ i, K ≤ stage i →
      ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun y => B i y - L i y) (psi i 0)‖ ≤ delta := by
    intro delta hdelta
    obtain ⟨K, hK⟩ := yJ delta hdelta
    refine ⟨K, fun i hi r hr => ?_⟩
    change ‖iteratedFDeriv ℝ r (B i - L i) (psi i 0)‖ ≤ delta
    rw [iteratedFDeriv_sub_apply
      ((hB i).of_le (by exact_mod_cast le_top))
      ((hL i).of_le (by exact_mod_cast le_top)), hzero]
    exact hK i hi r hr
  have htail := oRS m stage hmap aad
    (fun i => (hB i).sub (hL i)) hE
  intro rho jD
  obtain ⟨K, hK⟩ := htail rho jD
  refine ⟨K, fun i hi r hr => ?_⟩
  rw [((vfd (gX i) (e i) N (w7 i)
    (q i) (p i) (hs i) (hp i)).iteratedFDeriv ℝ r).eq_of_nhds]
  exact hK i hi r hr
end PoincareMT.Proofs.nF.bFS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal BigOperators
universe u
namespace PoincareMT.nF
open iG RiemannianMetric
private abbrev E := Qa ℝ (Fin 3)
private abbrev fOJ :=
  (univ ×ˢ Icc (-2 * (1 : ℝ)) (2 * 1) : Set e8)
private theorem vhb (q : aZ) (s a : ℝ) (x : E) :
    c04 q (s + a) x =
      ((c04 q s x).1, (c04 q s x).2 + a) := by
  apply Prod.ext <;>
    simp [loy, bfN,
      awU, add_assoc]
private theorem vhc {A : ℝ} (hA : 2 < A) :
    ((Finset.Icc (-⌈A⌉) ⌈A⌉).card : ℝ) ≤ 4 * A := by
  have hnA : A ≤ (⌈A⌉ : ℝ) := Int.le_ceil A
  have hn0 : (0 : ℤ) ≤ ⌈A⌉ := by
    exact_mod_cast (show (0 : ℝ) ≤ (⌈A⌉ : ℝ) by linarith only [hA, hnA])
  have hcard := Int.card_Icc_of_le (a := -⌈A⌉) (b := ⌈A⌉) (by omega)
  have hreal : ((Finset.Icc (-⌈A⌉) ⌈A⌉).card : ℝ) =
      (⌈A⌉ : ℝ) + 1 - (-(⌈A⌉ : ℝ)) := by exact_mod_cast hcard
  have cOq : (⌈A⌉ : ℝ) < A + 1 := Int.ceil_lt_add_one A
  linarith only [hreal, cOq, hA]
theorem vhd :
    ∃ b55 : ℝ, 0 < b55 ∧
      ∀ (M : Type u) [Qb M] [MeasurableSpace M]
        [BorelSpace M] [T3Space M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) (N : d9 g),
        g.e6 N.carrier ≤
          ENNReal.ofReal (b55 * N.scale ^ 3 * N.epsilon⁻¹) := by
  classical
  obtain ⟨t, hcover⟩ : ∃ t : Finset fOJ,
      fOJ ⊆ ⋃ z ∈ t,
      c04 z.val.1 z.val.2 '' Metric.ball (0 : E) 1 := by
    exact vgB (1 : ℝ)
  let b55 : ℝ := 1536 * ((t.card : ℝ) + 1) * axf 3
  have hunit : 0 < axf 3 := bzK 3
  refine ⟨b55, by dsimp only [b55]; positivity, ?_⟩
  intro M _ _ _ _ _ _ g N
  let A : ℝ := N.epsilon⁻¹
  have hA : 2 < A := by
    have h := one_div_lt_one_div_of_lt N.epsilon_pos N.aiJ
    norm_num at h
    exact h
  let J : Finset ℤ := Finset.Icc (-⌈A⌉) ⌈A⌉
  let F : Finset (fOJ × ℤ) := t ×ˢ J
  let domain (w : fOJ × ℤ) : Set E := Metric.ball 0 1 ∩
    bTg N w.1.val.1 (w.1.val.2 + (w.2 : ℝ))
  let images (w : fOJ × ℤ) : Set M :=
    aqY N w.1.val.1 (w.1.val.2 + (w.2 : ℝ)) '' domain w
  have o7 : N.carrier ⊆ ⋃ w ∈ F, images w := by
    intro x hx
    let a : ℝ := (N.dD x).2
    let j : ℤ := ⌊a⌋
    have ha : a ∈ Ioo (-A) A := (N.aa3 x hx).2
    have hnA : A ≤ (⌈A⌉ : ℝ) := Int.le_ceil A
    have vhe : -⌈A⌉ ≤ j := by
      change -⌈A⌉ ≤ ⌊a⌋
      rw [Int.le_floor]
      push_cast
      linarith only [ha.1, hnA]
    have oTa : (j : ℝ) ≤ a := Int.floor_le a
    have vhf : j ≤ ⌈A⌉ := by
      exact_mod_cast
        (show (j : ℝ) ≤ (⌈A⌉ : ℝ) by linarith only [oTa, ha.2, hnA])
    have hj : j ∈ J := Finset.mem_Icc.mpr ⟨vhe, vhf⟩
    have b53 : a < (j : ℝ) + 1 := Int.lt_floor_add_one a
    have hz : ((N.dD x).1, a - (j : ℝ)) ∈ fOJ :=
      ⟨mem_univ _, by linarith only [oTa], by linarith only [b53]⟩
    obtain ⟨z, hzt, y, hy, heq⟩ := by
      simpa only [mem_iUnion, exists_prop, mem_image] using hcover hz
    have oq : c04 z.val.1 (z.val.2 + (j : ℝ)) y =
        N.dD x := by
      rw [vhb, heq]
      exact Prod.ext rfl (by dsimp only [a]; ring)
    have vhg : y ∈ bTg N z.val.1 (z.val.2 + (j : ℝ)) := by
      rw [← gyq, dnO,
        OpenPartialHomeomorph.trans_source, jCO, univ_inter]
      change c04 z.val.1 (z.val.2 + (j : ℝ)) y ∈
        univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
      rw [oq]
      exact N.aa3 x hx
    apply mem_iUnion.mpr
    refine ⟨(z, j), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hzt, hj⟩, ?_⟩⟩
    refine ⟨y, ⟨hy, vhg⟩, ?_⟩
    change N.cO (c04 z.val.1 (z.val.2 + (j : ℝ)) y) = x
    exact (congrArg N.cO oq).trans (N.aif hx)
  let c : ℝ := (384 * N.scale ^ 3) * axf 3
  have hdensity : 0 ≤ 384 * N.scale ^ 3 :=
    mul_nonneg (by norm_num) (pow_nonneg N.iO.le _)
  have hc : 0 ≤ c := mul_nonneg hdensity hunit.le
  have himage (w : fOJ × ℤ) : g.e6 (images w) ≤ ENNReal.ofReal c := by
    have hmeas : MeasurableSet (domain w) :=
      measurableSet_ball.inter
        (bTf N w.1.val.1 (w.1.val.2 + (w.2 : ℝ))).measurableSet
    have hvol := vhh N w.1.val.1
      (w.1.val.2 + (w.2 : ℝ)) hmeas inter_subset_right
    calc
      g.e6 (images w) ≤ ENNReal.ofReal (384 * N.scale ^ 3) *
          volume (domain w) := hvol
      _ ≤ ENNReal.ofReal (384 * N.scale ^ 3) * volume (Metric.ball (0 : E) 1) :=
        mul_le_mul_right (measure_mono inter_subset_left) _
      _ = ENNReal.ofReal c := by
        rw [gqt 3 zero_lt_one, one_pow, mul_one,
          ← ENNReal.ofReal_mul hdensity]
  have hcount : (F.card : ℝ) ≤ 4 * ((t.card : ℝ) + 1) * A := by
    have hJ : (J.card : ℝ) ≤ 4 * A := vhc hA
    calc
      (F.card : ℝ) = (t.card : ℝ) * (J.card : ℝ) := by
        dsimp only [F]
        have hp := congrArg (fun n : ℕ => (n : ℝ)) (Finset.card_product t J)
        simpa only [Nat.cast_mul] using hp
      _ ≤ (t.card : ℝ) * (4 * A) := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _)
      _ ≤ ((t.card : ℝ) + 1) * (4 * A) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith only [hA])
      _ = 4 * ((t.card : ℝ) + 1) * A := by ring
  calc
    g.e6 N.carrier ≤ g.e6 (⋃ w ∈ F, images w) :=
      measure_mono o7
    _ ≤ ∑ w ∈ F, g.e6 (images w) := measure_biUnion_finset_le F images
    _ ≤ ∑ _w ∈ F, ENNReal.ofReal c := Finset.sum_le_sum (fun w _ => himage w)
    _ = ENNReal.ofReal ((F.card : ℝ) * c) := by
      simp only [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg F.card), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (b55 * N.scale ^ 3 * N.epsilon⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        (F.card : ℝ) * c ≤ (4 * ((t.card : ℝ) + 1) * A) * c :=
          mul_le_mul_of_nonneg_right hcount hc
        _ = b55 * N.scale ^ 3 * N.epsilon⁻¹ := by dsimp only [b55, c, A]; ring
end PoincareMT.nF
end
section
open Set
open scoped Topology
namespace PoincareMT.nF
variable {M : Type*} [Qb M] {U : TopologicalSpace.Opens M}
theorem lsG
    (phi : U ≃ₜ (aZ × Ioo (0 : ℝ) 1)) {S F : Set M}
    (hzero : ∀ x : U, amS phi x = 0 ↔ (x : M) ∈ S)
    (hF : IsConnected F) (hFU : F ⊆ (U : Set M) \ S)
    (xO : ∀ x ∈ F, connectedComponentIn ((U : Set M) \ S) x = F) :
    (∀ x : U, amS phi x < 0 ↔ (x : M) ∈ F) ∨
      (∀ x : U, 0 < amS phi x ↔ (x : M) ∈ F) := by
  obtain ⟨w, hw⟩ := hF.nonempty
  let wU : U := ⟨w, (hFU hw).1⟩
  have dbD : F ⊆ range (Subtype.val : U → M) := by
    intro x hx
    exact ⟨⟨x, (hFU hx).1⟩, rfl⟩
  have hpre : IsPreconnected {x : U | (x : M) ∈ F} :=
    hF.isPreconnected.preimage_of_isOpenMap Subtype.val_injective
      U.isOpen.isOpenMap_subtype_val dbD
  have kO : ∀ x ∈ {x : U | (x : M) ∈ F}, amS phi x ≠ 0 := by
    intro x hx hh
    exact (hFU hx).2 ((hzero x).mp hh)
  have c8v : amS phi wU ≠ 0 := kO wU hw
  rcases lt_or_gt_of_ne c8v with dbE | ar3
  · left
    have kF : IsPreconnected
        ((Subtype.val : U → M) '' {x : U | amS phi x < 0}) :=
      (lpd phi).image _
        continuous_subtype_val.continuousOn
    have gzp : (Subtype.val : U → M) '' {x : U | amS phi x < 0} ⊆
        (U : Set M) \ S := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.property, fun hxS => (ne_of_lt hx) ((hzero x).mpr hxS)⟩
    have lsV : (Subtype.val : U → M) '' {x : U | amS phi x < 0} ⊆
        F := by
      rw [← xO w hw]
      exact kF.subset_connectedComponentIn ⟨wU, dbE, rfl⟩ gzp
    intro x
    exact ⟨fun hx => lsV ⟨x, hx, rfl⟩,
      fun hx => hpre.gt_of_ne (cRG phi).continuousOn
        kO ⟨wU, hw, dbE⟩ hx⟩
  · right
    have kF : IsPreconnected
        ((Subtype.val : U → M) '' {x : U | 0 < amS phi x}) :=
      (lpf phi).image _
        continuous_subtype_val.continuousOn
    have gzp : (Subtype.val : U → M) '' {x : U | 0 < amS phi x} ⊆
        (U : Set M) \ S := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.property, fun hxS => (ne_of_gt hx) ((hzero x).mpr hxS)⟩
    have lsV : (Subtype.val : U → M) '' {x : U | 0 < amS phi x} ⊆
        F := by
      rw [← xO w hw]
      exact kF.subset_connectedComponentIn ⟨wU, ar3, rfl⟩ gzp
    intro x
    exact ⟨fun hx => lsV ⟨x, hx, rfl⟩,
      fun hx => hpre.lt_of_ne (cRG phi).continuousOn
        kO ⟨wU, hw, ar3⟩ hx⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI PoincareMT.Proofs.nF.aUz
private abbrev CE := Qa ℝ (Fin 3)
private abbrev cb := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev cAO := aaT 3
local instance : Qh cAO := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qm ℝ cAO := ContinuousLinearMap.toNormedSpace
private abbrev cAP := CE →L[ℝ] cAO
local instance : Qh cAP := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qm ℝ cAP := ContinuousLinearMap.toNormedSpace
private abbrev dnL := CE →L[ℝ] cAP
local instance : Qh dnL := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qm ℝ dnL := ContinuousLinearMap.toNormedSpace
private theorem vty
    {F : CE → aaT 3} (hF : Qe ℝ ∞ F 0)
    (u v w z : CE) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => F x w z) y v) 0 u =
      fderiv ℝ (fderiv ℝ F) 0 u v w z := by
  have hF1 : ContDiffAt ℝ 1 F 0 := hF.of_le (by simp)
  have heq : (fun y => fderiv ℝ (fun x => F x w z) y v) =ᶠ[𝓝 0]
      (fun y => fderiv ℝ F y v w z) := by
    filter_upwards [hF1.eventually (by norm_num)] with y hy
    exact eto (hy.differentiableAt (by norm_num)) v w z
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) 0 :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [heq.fderiv_eq, eto
    (hDF.clm_apply (differentiableAt_const (c := v)))]
  rw [fderiv_clm_apply hDF (differentiableAt_const (c := v))]
  simp
private theorem oWI
    (s : ℝ) {f : n6 → ℝ}
    (hf : DifferentiableAt ℝ f (0, s)) (i : Fin 3) :
    fderiv ℝ (fun x => f (awU s x)) 0 (cb i) =
      fderiv ℝ f (0, s) (oK i) := by
  have hf' : DifferentiableAt ℝ f (awU s 0) := by
    simpa only [cAM] using hf
  change fderiv ℝ (f ∘ awU s) 0 (cb i) = _
  rw [fderiv_comp 0 hf' (ePI s 0).differentiableAt,
    (ePI s 0).fderiv]
  simp only [ContinuousLinearMap.comp_apply, cAM,
    ContinuousLinearEquiv.coe_coe, c03]
private theorem vtz
    (s : ℝ) {f : n6 → ℝ}
    (hf : Qe ℝ ∞ f (0, s)) (i j : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => f (awU s x)) y
        (cb i)) 0 (cb j) =
      fderiv ℝ (fun p => fderiv ℝ f p (oK i))
        (0, s) (oK j) := by
  have hf1 : ContDiffAt ℝ 1 f (0, s) := hf.of_le (by simp)
  have ht : Tendsto (awU s) (𝓝 (0 : CE)) (𝓝 (0, s)) := by
    have hc : ContinuousAt (awU s) (0 : CE) :=
      (ePJ s).continuous.continuousAt
    simpa only [cAM] using
      hc.tendsto
  have heq : (fun y => fderiv ℝ (fun x => f (awU s x)) y
      (cb i)) =ᶠ[𝓝 (0 : CE)]
      (fun y => fderiv ℝ f (awU s y)
        (oK i)) := by
    filter_upwards [ht.eventually (hf1.eventually (by norm_num))] with y hy
    have h := (hy.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (ePI s y)
    change fderiv ℝ (f ∘ awU s) y (cb i) = _
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      c03]
  rw [heq.fderiv_eq]
  have hdf : Qe ℝ ∞
      (fun p => fderiv ℝ f p (oK i)) (0, s) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact oWI s (hdf.differentiableAt (by simp)) j
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
private def oWJ (N : d9 g) : abl :=
  fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w
def lsL (N : d9 g) (z : e8) :
    CE → aaT 3 :=
  fun x => bmL N z.1 z.2 x - cgs x
theorem vtA (N : d9 g)
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qe ℝ ∞ (lsL N z) 0 :=
  ((eti N z.1 z.2).contDiffAt
    ((bTf N z.1 z.2).mem_nhds
      (cgq N z.1 hz))).sub
    fOA.contDiffAt
private theorem lsM (N : d9 g)
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (a b : Fin 3) :
    (fun x => lsL N z x (cb a) (cb b)) =ᶠ[𝓝 (0 : CE)]
      (fun x => abt 0
        (chartAt (Qa ℝ (Fin 2)) z.1) (oWJ N) 0
        (awU z.2 x) ![a, b]) := by
  filter_upwards [oWK N z.1 hz a b] with x hx
  change bmL N z.1 z.2 x (cb a) (cb b) -
    cgs x (cb a) (cb b) = _
  rw [hx, vtB z.1 z.2 x a b]
  rfl
theorem oWF :
    ∃ L : ℝ, 0 < L ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) (N : d9 g),
        2 ≤ ⌊N.epsilon⁻¹⌋₊ → ∀ z : e8,
        z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        dist (aax (bmL N z.1 z.2) 0)
          cIA ≤ L * N.epsilon := by
  obtain ⟨K, hK, hnorm⟩ := oSK
  obtain ⟨C, hC, kJ⟩ := vtC
  refine ⟨K * (4 + C), mul_pos hK (by positivity), ?_⟩
  intro M _ _ _ g N horder z hz
  let B := oWJ N
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let T := abt 0 c B 0
  let F := lsL N z
  have hB : acF N.epsilon 0 B := N.aj0.close
  have hF : Qe ℝ ∞ F 0 := vtA N hz
  have vtD : DifferentiableAt ℝ F 0 := hF.differentiableAt (by simp)
  have hp : (0, z.2) ∈ c.target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    rw [← aLa z.1]
    exact c.map_source (mem_chart_source _ z.1)
  have hT (a : Fin 2 → Fin 3) : Qe ℝ ∞ (fun p => T p a) (0, z.2) :=
    (fhe (by norm_num) hB.1 z.1 0 a).contDiffAt
      ((c.open_target.prod isOpen_Ioo).mem_nhds hp)
  have aCV : 4 * N.epsilon ≤ (4 + C) * N.epsilon := by
    nlinarith [N.epsilon_pos]
  have bpU : C * N.epsilon ≤ (4 + C) * N.epsilon := by
    nlinarith [N.epsilon_pos]
  have hzero (a b : Fin 3) : |F 0 (cb a) (cb b)| ≤ (4 + C) * N.epsilon := by
    have heq : F 0 (cb a) (cb b) =
        T (awU z.2 0) ![a, b] :=
      (lsM N hz a b).self_of_nhds
    rw [heq, cAM]
    exact (jEm (k := 0) N.epsilon_pos hB hz
      (by omega) (by omega) ![a, b]).trans aCV
  have fO (i a b : Fin 3) :
      |fderiv ℝ F 0 (cb i) (cb a) (cb b)| ≤ (4 + C) * N.epsilon := by
    rw [← eto vtD,
      (lsM N hz a b).fderiv_eq,
      oWI z.2 ((hT ![a, b]).differentiableAt (by simp))]
    exact (vtE N.epsilon_pos hB hz (by omega) ![a, b] i).trans
      aCV
  have bVN (j i a b : Fin 3) :
      |fderiv ℝ (fderiv ℝ F) 0 (cb j) (cb i) (cb a) (cb b)| ≤
        (4 + C) * N.epsilon := by
    have hder : (fun y => fderiv ℝ (fun x => F x (cb a) (cb b)) y (cb i))
        =ᶠ[𝓝 (0 : CE)] (fun y => fderiv ℝ
          (fun x => T (awU z.2 x) ![a, b]) y (cb i)) := by
      filter_upwards [(lsM N hz a b).fderiv (𝕜 := ℝ)] with y hy
      exact congrArg (fun L : CE →L[ℝ] ℝ => L (cb i)) hy
    rw [← vty hF,
      hder.fderiv_eq, vtz z.2 (hT ![a, b]) i j]
    exact (kJ N.epsilon N.epsilon_pos B hB z hz horder ![a, b] i j).trans bpU
  have hn := hnorm (aax F 0) ((4 + C) * N.epsilon)
    (mul_nonneg (by positivity) N.epsilon_pos.le) hzero fO bVN
  have hdiff : aax F 0 =
      aax (bmL N z.1 z.2) 0 - cIA :=
    lou
      ((eti N z.1 z.2).contDiffAt
        ((bTf N z.1 z.2).mem_nhds
          (cgq N z.1 hz)))
      fOA.contDiffAt
  rw [dist_eq_norm, ← hdiff]
  simpa only [mul_assoc] using hn
end PoincareMT.nF.iG
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {X : Type u} [Qb X]
private theorem oWM
    (φ₀ φ₁ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1))
    (hdisj : ∀ x, amS φ₀ x = 0 → amS φ₁ x ≠ 0)
    (nW : ∃ x, amS φ₀ x < 0 ∧ amS φ₁ x < 0)
    (tW : ∃ x, 0 < amS φ₀ x ∧ 0 < amS φ₁ x) :
    ((∀ x, amS φ₁ x = 0 → 0 < amS φ₀ x) ∧
      (∀ x, amS φ₀ x = 0 → amS φ₁ x < 0)) ∨
    ((∀ x, amS φ₁ x = 0 → amS φ₀ x < 0) ∧
      (∀ x, amS φ₀ x = 0 → 0 < amS φ₁ x)) := by
  have hne : ∀ x ∈ {x | amS φ₁ x = 0},
      amS φ₀ x ≠ 0 := by
    intro x hx hh
    exact hdisj x hh hx
  rcases (lsN φ₁).mapsTo_Ioi_or_Iio
      (cRG φ₀).continuousOn hne with hpos | hneg
  · refine Or.inl ⟨fun x hx => hpos hx, ?_⟩
    have kO : ∀ x ∈ {x | amS φ₀ x < 0},
        amS φ₁ x ≠ 0 := by
      intro x hx hh
      change amS φ₀ x < 0 at hx
      have mo : 0 < amS φ₀ x := hpos hh
      exact (not_lt_of_ge mo.le) hx
    have hsubset : {x | amS φ₀ x < 0} ⊆
        {x | amS φ₁ x < 0} :=
      fun _ hx => (lpd φ₀).gt_of_ne
        (cRG φ₁).continuousOn kO nW hx
    have hclosure := closure_mono hsubset
    rw [lpc, lpc] at hclosure
    intro x hx
    exact lt_of_le_of_ne (hclosure (show amS φ₀ x ≤ 0 from hx.le))
      (hdisj x hx)
  · refine Or.inr ⟨fun x hx => hneg hx, ?_⟩
    have kO : ∀ x ∈ {x | 0 < amS φ₀ x},
        amS φ₁ x ≠ 0 := by
      intro x hx hh
      change 0 < amS φ₀ x at hx
      have abH : amS φ₀ x < 0 := hneg hh
      exact (not_lt_of_ge abH.le) hx
    have hsubset : {x | 0 < amS φ₀ x} ⊆
        {x | 0 < amS φ₁ x} :=
      fun _ hx => (lpf φ₀).lt_of_ne
        (cRG φ₁).continuousOn kO tW hx
    have hclosure := closure_mono hsubset
    rw [lpe, lpe] at hclosure
    intro x hx
    exact lt_of_le_of_ne (hclosure (show 0 ≤ amS φ₀ x from hx.ge))
      (Ne.symm (hdisj x hx))
theorem gyA
    (aSF bLI : X ≃ₜ (aZ × Ioo (0 : ℝ) 1))
    (hdisj : ∀ x, amS aSF x = 0 → amS bLI x ≠ 0)
    (nW : ∃ x, amS aSF x < 0 ∧ amS bLI x < 0)
    (tW : ∃ x, 0 < amS aSF x ∧ 0 < amS bLI x) :
    ((∀ x, amS bLI x = 0 → 0 < amS aSF x) ∧
      (∀ x, amS aSF x = 0 → amS bLI x < 0)) ∨
    ((∀ x, amS bLI x = 0 → amS aSF x < 0) ∧
      (∀ x, amS aSF x = 0 → 0 < amS bLI x)) :=
  oWM aSF bLI hdisj nW tW
variable {M : Type u} [Qb M] {U : TopologicalSpace.Opens M}
noncomputable def bkP
    (φ : U ≃ₜ (aZ × Ioo (0 : ℝ) 1)) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ U then amS φ ⟨x, hx⟩ else 0
theorem cgw
    (φ : U ≃ₜ (aZ × Ioo (0 : ℝ) 1)) {x : M} (hx : x ∈ U) :
    bkP φ x = amS φ ⟨x, hx⟩ := by
  simp only [bkP, dif_pos hx]
theorem etx
    (φ : U ≃ₜ (aZ × Ioo (0 : ℝ) 1)) :
    ContinuousOn (bkP φ) (U : Set M) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : U => bkP φ (x : M))
  have heq : (fun x : U => bkP φ (x : M)) =
      amS φ := by
    funext x
    exact cgw φ x.property
  rw [heq]
  exact cRG φ
end PoincareMT.nF
namespace PoincareMT.ae2
open nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] {U : TopologicalSpace.Opens M}
theorem vhR
    (T : ae2 (U : Set M)) {S₀ S₁ : Set M}
    (hS₀ : at2 (U : Set M) S₀ T.asu)
    (hS₁ : at2 (U : Set M) S₁ T.asu)
    (hdisj : Disjoint S₀ S₁) :
    ∃ (h₀ h₁ : M → ℝ) (a b : ℝ),
      0 < a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b < 1 ∧
      ContinuousOn h₀ (U : Set M) ∧ ContinuousOn h₁ (U : Set M) ∧
      (∀ x ∈ U, h₀ x = 0 ↔ x ∈ S₀) ∧
      (∀ x ∈ U, h₁ x = 0 ↔ x ∈ S₁) ∧
      (∀ x ∈ U, (T.inverse x).2 < a → h₀ x < 0 ∧ h₁ x < 0) ∧
      (∀ x ∈ U, b < (T.inverse x).2 → 0 < h₀ x ∧ 0 < h₁ x) ∧
      (((∀ x ∈ U, x ∈ S₁ → 0 < h₀ x) ∧
        (∀ x ∈ U, x ∈ S₀ → h₁ x < 0)) ∨
       ((∀ x ∈ U, x ∈ S₁ → h₀ x < 0) ∧
        (∀ x ∈ U, x ∈ S₀ → 0 < h₁ x))) := by
  obtain ⟨φ₀, a₀, b₀, ha₀, vtF, vtG, hb₀, hs₀, ht₀⟩ :=
    T.etw hS₀
  obtain ⟨φ₁, a₁, b₁, ha₁, ae3G, ae3H, hb₁, hs₁, ht₁⟩ :=
    T.etw hS₁
  let h₀ : M → ℝ := bkP φ₀
  let h₁ : M → ℝ := bkP φ₁
  let a : ℝ := min a₀ a₁
  let b : ℝ := max b₀ b₁
  have ha : 0 < a := lt_min ha₀ ha₁
  have ct3 : a < 1 / 2 := (min_le_left _ _).trans_lt vtF
  have dn7 : 1 / 2 < b := vtG.trans_le (le_max_left _ _)
  have hb : b < 1 := max_lt hb₀ hb₁
  have hz₀ (x : M) (hx : x ∈ U) : h₀ x = 0 ↔ x ∈ S₀ := by
    dsimp only [h₀]
    rw [cgw φ₀ hx]
    exact sub_eq_zero.trans (hs₀ ⟨x, hx⟩)
  have hz₁ (x : M) (hx : x ∈ U) : h₁ x = 0 ↔ x ∈ S₁ := by
    dsimp only [h₁]
    rw [cgw φ₁ hx]
    exact sub_eq_zero.trans (hs₁ ⟨x, hx⟩)
  have nW (x : M) (hx : x ∈ U) (hh : (T.inverse x).2 < a) :
      h₀ x < 0 ∧ h₁ x < 0 := by
    dsimp only [h₀, h₁]
    rw [cgw φ₀ hx, cgw φ₁ hx]
    change ((φ₀ ⟨x, hx⟩).2 : ℝ) - 1 / 2 < 0 ∧
      ((φ₁ ⟨x, hx⟩).2 : ℝ) - 1 / 2 < 0
    rw [ht₀ ⟨x, hx⟩ (Or.inl (hh.trans_le (min_le_left _ _))),
      ht₁ ⟨x, hx⟩ (Or.inl (hh.trans_le (min_le_right _ _)))]
    exact ⟨sub_neg.mpr (hh.trans ct3), sub_neg.mpr (hh.trans ct3)⟩
  have tW (x : M) (hx : x ∈ U) (hh : b < (T.inverse x).2) :
      0 < h₀ x ∧ 0 < h₁ x := by
    dsimp only [h₀, h₁]
    rw [cgw φ₀ hx, cgw φ₁ hx]
    change 0 < ((φ₀ ⟨x, hx⟩).2 : ℝ) - 1 / 2 ∧
      0 < ((φ₁ ⟨x, hx⟩).2 : ℝ) - 1 / 2
    rw [ht₀ ⟨x, hx⟩ (Or.inr ((le_max_left _ _).trans_lt hh)),
      ht₁ ⟨x, hx⟩ (Or.inr ((le_max_right _ _).trans_lt hh))]
    exact ⟨sub_pos.mpr (dn7.trans hh), sub_pos.mpr (dn7.trans hh)⟩
  have hne (x : U) (hx₀ : amS φ₀ x = 0) :
      amS φ₁ x ≠ 0 := by
    intro hx₁
    exact Set.disjoint_left.mp hdisj
      ((hs₀ x).mp (sub_eq_zero.mp hx₀)) ((hs₁ x).mp (sub_eq_zero.mp hx₁))
  have vtH : ∃ x : U,
      amS φ₀ x < 0 ∧ amS φ₁ x < 0 := by
    obtain ⟨x, hx⟩ := T.c07 false ha (ct3.trans (by norm_num))
    have hx' := (T.aIl false ha (ct3.trans (by norm_num))).mp hx
    refine ⟨⟨x, hx'.1⟩, ?_⟩
    simpa only [h₀, h₁, cgw _ hx'.1] using nW x hx'.1 hx'.2
  have vtI : ∃ x : U,
      0 < amS φ₀ x ∧ 0 < amS φ₁ x := by
    have hbpos : 0 < b := (by norm_num : (0 : ℝ) < 1 / 2).trans dn7
    obtain ⟨x, hx⟩ := T.c07 true hbpos hb
    have hx' := (T.aIl true hbpos hb).mp hx
    refine ⟨⟨x, hx'.1⟩, ?_⟩
    simpa only [h₀, h₁, cgw _ hx'.1] using tW x hx'.1 hx'.2
  refine ⟨h₀, h₁, a, b, ha, ct3, dn7, hb,
    etx φ₀,
    etx φ₁, hz₀, hz₁, nW, tW, ?_⟩
  rcases oWM φ₀ φ₁ hne vtH vtI with horder | horder
  · left
    constructor
    · intro x hx hs
      dsimp only [h₀]
      rw [cgw φ₀ hx]
      exact horder.1 ⟨x, hx⟩ (sub_eq_zero.mpr ((hs₁ ⟨x, hx⟩).mpr hs))
    · intro x hx hs
      dsimp only [h₁]
      rw [cgw φ₁ hx]
      exact horder.2 ⟨x, hx⟩ (sub_eq_zero.mpr ((hs₀ ⟨x, hx⟩).mpr hs))
  · right
    constructor
    · intro x hx hs
      dsimp only [h₀]
      rw [cgw φ₀ hx]
      exact horder.1 ⟨x, hx⟩ (sub_eq_zero.mpr ((hs₁ ⟨x, hx⟩).mpr hs))
    · intro x hx hs
      dsimp only [h₁]
      rw [cgw φ₁ hx]
      exact horder.2 ⟨x, hx⟩ (sub_eq_zero.mpr ((hs₀ ⟨x, hx⟩).mpr hs))
end PoincareMT.ae2
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ae2
open nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] {U : TopologicalSpace.Opens M}
theorem vtP
    (T : ae2 (U : Set M)) {S C H : Set M}
    (hS : at2 (U : Set M) S T.asu)
    (hC : at2 (U : Set M) C T.asu)
    (hH : at2 (U : Set M) H T.asu) :
    ∃ bhr a4p bhs : U ≃ₜ (aZ × Ioo (0 : ℝ) 1),
      (∀ x : U, amS bhr x = 0 ↔ (x : M) ∈ S) ∧
      (∀ x : U, amS a4p x = 0 ↔ (x : M) ∈ C) ∧
      (∀ x : U, amS bhs x = 0 ↔ (x : M) ∈ H) ∧
      (∃ x : U, amS bhr x < 0 ∧
        amS a4p x < 0 ∧ amS bhs x < 0) ∧
      (∃ x : U, 0 < amS bhr x ∧
        0 < amS a4p x ∧ 0 < amS bhs x) := by
  obtain ⟨bhr, aS, bS, haS, vt9, vua, hbS, hzS, htS⟩ :=
    T.etw hS
  obtain ⟨a4p, aC, bC, haC, _haChalf, _hbChalf, hbC, hzC, htC⟩ :=
    T.etw hC
  obtain ⟨bhs, aH, bH, haH, _haHhalf, _hbHhalf, hbH, hzH, htH⟩ :=
    T.etw hH
  let a := min aS (min aC aH)
  let b := max bS (max bC bH)
  have ha : 0 < a := lt_min haS (lt_min haC haH)
  have dbb : a < 1 / 2 := (min_le_left _ _).trans_lt vt9
  have gx8 : 1 / 2 < b := vua.trans_le (le_max_left _ _)
  have hb : b < 1 := max_lt hbS (max_lt hbC hbH)
  refine ⟨bhr, a4p, bhs,
    fun x => sub_eq_zero.trans (hzS x),
    fun x => sub_eq_zero.trans (hzC x),
    fun x => sub_eq_zero.trans (hzH x), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := T.c07 false ha (dbb.trans (by norm_num))
    obtain ⟨hxU, hxa⟩ :=
      (T.aIl false ha (dbb.trans (by norm_num))).mp hx
    have hxS := hxa.trans_le (min_le_left aS (min aC aH))
    have hxC := hxa.trans_le ((min_le_right aS (min aC aH)).trans (min_le_left aC aH))
    have hxH := hxa.trans_le ((min_le_right aS (min aC aH)).trans (min_le_right aC aH))
    refine ⟨⟨x, hxU⟩, ?_, ?_, ?_⟩
    · change ((bhr ⟨x, hxU⟩).2 : ℝ) - 1 / 2 < 0
      rw [htS ⟨x, hxU⟩ (Or.inl hxS)]
      exact sub_neg.mpr (hxa.trans dbb)
    · change ((a4p ⟨x, hxU⟩).2 : ℝ) - 1 / 2 < 0
      rw [htC ⟨x, hxU⟩ (Or.inl hxC)]
      exact sub_neg.mpr (hxa.trans dbb)
    · change ((bhs ⟨x, hxU⟩).2 : ℝ) - 1 / 2 < 0
      rw [htH ⟨x, hxU⟩ (Or.inl hxH)]
      exact sub_neg.mpr (hxa.trans dbb)
  · have hbpos : 0 < b := (by norm_num : (0 : ℝ) < 1 / 2).trans gx8
    obtain ⟨x, hx⟩ := T.c07 true hbpos hb
    obtain ⟨hxU, hbx⟩ := (T.aIl true hbpos hb).mp hx
    have hxS := (le_max_left bS (max bC bH)).trans_lt hbx
    have hxC := ((le_max_left bC bH).trans (le_max_right bS (max bC bH))).trans_lt hbx
    have hxH := ((le_max_right bC bH).trans (le_max_right bS (max bC bH))).trans_lt hbx
    refine ⟨⟨x, hxU⟩, ?_, ?_, ?_⟩
    · change 0 < ((bhr ⟨x, hxU⟩).2 : ℝ) - 1 / 2
      rw [htS ⟨x, hxU⟩ (Or.inr hxS)]
      exact sub_pos.mpr (gx8.trans hbx)
    · change 0 < ((a4p ⟨x, hxU⟩).2 : ℝ) - 1 / 2
      rw [htC ⟨x, hxU⟩ (Or.inr hxC)]
      exact sub_pos.mpr (gx8.trans hbx)
    · change 0 < ((bhs ⟨x, hxU⟩).2 : ℝ) - 1 / 2
      rw [htH ⟨x, hxU⟩ (Or.inr hxH)]
      exact sub_pos.mpr (gx8.trans hbx)
end PoincareMT.ae2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Metric
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI
theorem oTB {delta : ℝ} (hdelta : 0 < delta) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (epsilon : ℝ) (N : amn g epsilon),
        epsilon ≤ l8 → ∀ x ∈ N.carrier,
          |D.aF x / N.scale - 6| < delta := by
  obtain ⟨eta, jh, aYI⟩ := viu 0 4 hdelta
  let C : ℝ := 1 + ‖cl9‖ * 2
  have hC : 0 < C := by dsimp [C]; positivity
  let l8 := min (1 / 200 : ℝ) (eta / (2 * C))
  have aIk : 0 < l8 := by
    apply lt_min (by norm_num)
    exact div_pos jh (mul_pos (by norm_num) hC)
  refine ⟨l8, aIk, min_le_left _ _, ?_⟩
  intro M _ _ _ _ g D epsilon N hepsilon x hx
  have cQ : C * epsilon < eta := by
    have h := hepsilon.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hC)).mp h
    nlinarith
  have kF : epsilon ≤ (1 / 2 : ℝ) :=
    (hepsilon.trans (min_le_left _ _)).trans (by norm_num)
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div, le_div_iff₀ N.epsilon_pos]
    norm_num
    linarith
  obtain ⟨R, hR, e, he0, he, hi, hcenter, afr⟩ :=
    vii N.afY (N.inverse x)
  have oq : aax (N.afY.c7 e) 0 ∈
      lpu 0 4 := by
    exact ⟨viv N hR e he hi hcenter afr,
      viw N isOpen_ball he hi (mem_ball_self hR)⟩
  have hdist := (vix N hR e he hi hcenter afr horder).trans_lt
    cQ
  have hscalar := aYI _ oq _ hdist
  rw [viy N D isOpen_ball he hi (mem_ball_self hR),
    he0, N.z7 hx] at hscalar
  exact hscalar
theorem oTC :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (epsilon : ℝ) (N : amn g epsilon),
        epsilon ≤ l8 → ∀ x ∈ N.carrier, ∀ y ∈ N.carrier,
          D.aF x ≤ 2 * D.aF y := by
  obtain ⟨l8, hpos, cQ, lZ⟩ :=
    oTB.{u} (delta := 1 / 2) (by norm_num)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ g D epsilon N hepsilon
  exact vik N D
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (lZ M g D epsilon N hepsilon)
end PoincareMT.nF.iG
end
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {E : Type*} [Qh E] [Qm ℝ E] [FiniteDimensional ℝ E]
theorem lwc {a b : ℝ} (hab : a < b) (t₀ : Icc a b)
    {U : Set E} (hU : IsOpen U) (f : ℝ × E → E)
    (hf : Qg ℝ ∞ f (Icc a b ×ˢ U)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ c d : ℝ, ∃ t₁ : Icc c d,
      c < d ∧ a ≤ c ∧ d ≤ b ∧ t₁.val = t₀.val ∧ Icc c d ∈ 𝓝[Icc a b] t₀.val ∧
      ∃ ρ > (0 : ℝ), ∃ α : E × ℝ → E,
        Qg ℝ ∞ α (ball x₀ ρ ×ˢ Icc c d) ∧ ∀ x ∈ ball x₀ ρ,
          α (x, t₁.val) = x ∧ ∀ s ∈ Icc c d,
            α (x, s) ∈ U ∧ Ql (fun r => α (x, r))
              (f (s, α (x, s))) (Icc c d) s := by
  obtain ⟨R, hR, g, hRU, hg, hgf⟩ := lv9 hU f hf hx₀
  have b5u : ball x₀ R ⊆ U := ball_subset_closedBall.trans hRU
  obtain ⟨c, d, t₁, hcd, hac, hdb, hi, iJ, ρ, hρ, Φ, hΦ, z4⟩ :=
    vEF hab t₀ isOpen_ball f
      (hf.mono (prod_mono Subset.rfl b5u)) (mem_ball_self hR)
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hg' : Qg ℝ ∞ g (Icc c d ×ˢ univ) := hg.mono (prod_mono hsub Subset.rfl)
  let α := dbR hcd.le Φ
  have hsm : Qg ℝ ∞ α (ball x₀ ρ ×ˢ Icc c d) := by
    apply vEG hcd t₁ isOpen_ball g hg' Φ hΦ
    intro x hx s
    rw [hgf ⟨hsub s.property, ball_subset_closedBall ((z4 x hx).2.1 s)⟩]
    exact (z4 x hx).2.2.2 s
  have heval (x : E) (s : Icc c d) : α (x, s.val) = Φ x s := by
    dsimp only [α, dbR]
    rw [projIcc_of_mem hcd.le s.property]
  refine ⟨c, d, t₁, hcd, hac, hdb, hi, iJ, ρ, hρ, α, hsm, ?_⟩
  intro x hx
  refine ⟨(heval x t₁).trans (z4 x hx).1, ?_⟩
  intro s hs
  have hs' := heval x ⟨s, hs⟩
  refine ⟨hs'.symm ▸ b5u ((z4 x hx).2.1 ⟨s, hs⟩), ?_⟩
  rw [hs']
  exact (z4 x hx).2.2.2 ⟨s, hs⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem fP1
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (E : ahK G R.curve (nU a b) R.zP)
    (aCz : ∀ s ∈ nU a b, ∀ W,
      aCy G R E s W = 0)
    (V : aoo G p R) (hzero : axO V (Real.sqrt a) = 0) :
    HasDerivAt (a5G V)
      (G.e9.q8.inner (R.curve (Real.sqrt b))
        (R.zP (Real.sqrt b)) (axO V (Real.sqrt b))) 0 := by
  obtain ⟨D⟩ := cgG V
  have fO := jFC v8 j5 V D
  have hres : fP5 V D = 0 := by
    unfold fP5
    rw [← intervalIntegral.integral_zero (a := Real.sqrt a) (b := Real.sqrt b)]
    apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt p.ad4.le)
    intro s hs
    change -aCy G R D.bXf s (axO V s) = 0
    rw [lu8 D.bXf E
      (Ioo_subset_Icc_self hs), aCz s (Ioo_subset_Icc_self hs), neg_zero]
  simpa only [jE0, hres, add_zero, gzM,
    cAy, hzero, map_zero, sub_zero] using fO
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
  (jo : kD.{0}) (j5 : aaM.{u} n)
  {T τ σ : ℝ} {x y z : G.Point} {Z : G.Horizontal x}
include jo j5
theorem lwL
    (P : aIj G T τ x y Z)
    (Q : aIj G T σ x z Z) :
    EqOn P.adZ.curve Q.adZ.curve (nU 0 (min τ σ)) := by
  obtain ⟨hP, hvP⟩ := P.bSZ
  obtain ⟨hQ, hvQ⟩ := Q.bSZ
  have abx : HEq (P.adZ.zP 0) (Q.adZ.zP 0) := by
    have hp : HEq (hP ▸ P.adZ.zP 0)
        (P.adZ.zP 0) := eqRec_heq _ _
    have hq : HEq (hQ ▸ Q.adZ.zP 0)
        (Q.adZ.zP 0) := eqRec_heq _ _
    exact hp.symm.trans ((heq_of_eq (hvP.trans hvQ.symm)).trans hq)
  have hC : 0 < Real.sqrt (min τ σ) := Real.sqrt_pos.mpr (lt_min P.path.ad4 Q.path.ad4)
  have bPB : Icc 0 (Real.sqrt (min τ σ)) ⊆ nU 0 τ := by
    simpa only [nU, Real.sqrt_zero] using
      Icc_subset_Icc (le_refl (0 : ℝ)) (Real.sqrt_le_sqrt (min_le_left τ σ))
  have gtx : Icc 0 (Real.sqrt (min τ σ)) ⊆ nU 0 σ := by
    simpa only [nU, Real.sqrt_zero] using
      Icc_subset_Icc (le_refl (0 : ℝ)) (Real.sqrt_le_sqrt (min_le_right τ σ))
  have aap := iiK jo j5 P.adZ Q.adZ hC bPB gtx
    P.extension Q.extension (fun s hs => P.euler s (bPB hs)) (fun s hs => Q.euler s (gtx hs))
    ⟨le_rfl, hC.le⟩ (hP.trans hQ.symm) abx
  intro s hs
  exact (aap s (by simpa only [nU, Real.sqrt_zero] using hs)).1
theorem o0z
    (P : aIj G T τ x y Z)
    (Q : aIj G T σ x z Z) :
    EqOn P.path.curve Q.path.curve (Icc 0 (min τ σ)) := by
  intro t ht
  have hs : Real.sqrt t ∈ nU 0 (min τ σ) :=
    ⟨by simpa only [Real.sqrt_zero] using Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2⟩
  have hp := P.adZ.agrees (Real.sqrt t)
    ⟨hs.1, hs.2.trans (Real.sqrt_le_sqrt (min_le_left τ σ))⟩
  have hq := Q.adZ.agrees (Real.sqrt t)
    ⟨hs.1, hs.2.trans (Real.sqrt_le_sqrt (min_le_right τ σ))⟩
  rw [Real.sq_sqrt ht.1] at hp hq
  exact hp.symm.trans ((lwL jo j5 P Q hs).trans hq)
theorem o0y
    (P : aIj G T τ x y Z)
    (Q : aIj G T τ x z Z) : y = z := by
  have hτ : τ ∈ Icc 0 (min τ τ) := by simpa only [min_self] using
    (show                              τ ∈ Icc 0 τ from ⟨P.path.ad4.le, le_rfl⟩)
  exact P.path.aQy.symm.trans
    ((o0z jo j5 P Q hτ).trans Q.path.aQy)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
noncomputable def fQj
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP) :
    ahK G (fun s => p.curve (s ^ 2))
      (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (fun s => (2 * s) • p.zP (s ^ 2)) :=
  jFA E (fun s => s ^ 2) (fun s => 2 * s)
    (contDiff_id.pow 2) (contDiff_const.mul contDiff_id)
    (fun _ hs => ⟨Real.lt_sq_of_sqrt_lt hs.1,
      (Real.lt_sqrt ((Real.sqrt_nonneg τ₁).trans_lt hs.1).le).mp hs.2⟩)
theorem vI6
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    as7 G (fun r => p.curve (r ^ 2))
        (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
        (fun r => (2 * r) • p.zP (r ^ 2)) (fQj p E) s =
      (2 : ℝ) • p.zP (s ^ 2) + (4 * s ^ 2) •
        as7 G p.curve (Ioo τ₁ τ₂) p.zP E
          (s ^ 2) := by
  have hmap : MapsTo (fun r : ℝ => r ^ 2) (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (Ioo τ₁ τ₂) := fun r hr => ⟨Real.lt_sq_of_sqrt_lt hr.1,
        (Real.lt_sqrt ((Real.sqrt_nonneg τ₁).trans_lt hr.1).le).mp hr.2⟩
  have hγ := ((p.a2Y _ (hmap hs)).contMDiffAt
    (isOpen_Ioo.mem_nhds (hmap hs))).mdifferentiableAt (by simp)
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have jg : HasDerivAt (fun r : ℝ => 2 * r) 2 s := by
    simpa using (hasDerivAt_id s).const_mul 2
  have h := oZS E (fun r => r ^ 2) (fun r => 2 * r)
    (contDiff_id.pow 2) (contDiff_const.mul contDiff_id) hmap hs
    (isOpen_Ioo.mem_nhds hs) (isOpen_Ioo.mem_nhds (hmap hs)) hγ
  simpa only [fQj, Function.comp_def, hsq.deriv, jg.deriv,
    show 2 * s * (2 * s) = 4 * s ^ 2 by ring] using h
theorem jEZ (j5 : aaM.{u} n)
    (q : G.Point) (v w : G.Horizontal q) (c : ℝ) :
    arB G.wC q (c • v) w = c * arB G.wC q v w := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  rw [H.ena q (c • v) w, iik j5,
    H.ena q w v]
theorem oY7 (j5 : aaM.{u} n)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (W : G.Horizontal (p.curve (s ^ 2))) :
    G.e9.q8.inner (p.curve (s ^ 2))
        (as7 G (fun r => p.curve (r ^ 2))
          (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
          (fun r => (2 * r) • p.zP (r ^ 2)) (fQj p E) s) W -
      2 * s ^ 2 * aKR G (p.curve (s ^ 2)) W.val +
      4 * s * arB G.wC (p.curve (s ^ 2))
        ((2 * s) • p.zP (s ^ 2)) W =
      (4 * s ^ 2) * cRR G p E (s ^ 2) W := by
  have hs0 : s ≠ 0 := ((Real.sqrt_nonneg τ₁).trans_lt hs.1).ne'
  rw [vI6 p E hs, jEZ j5]
  simp only [cRR, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  field_simp [hs0]
  ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
theorem gz2 (R S : agU G p) :
    Set.EqOn R.curve S.curve (nU τ₁ τ₂) :=
  fun s hs => (R.agrees s hs).trans (S.agrees s hs).symm
private theorem vI8 {q r : G.Point} (h : q = r)
    {v : Qf (gI n) q} {w : Qf (gI n) r}
    (hv : HEq v w) :
    HEq (G.e9.aou q v) (G.e9.aou r w) := by
  cases h
  cases hv
  rfl
theorem lxL (R S : agU G p)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    HEq (R.zP s) (S.zP s) := by
  rw [d80 R hs,
    d80 S hs]
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := gI n)
    (gz2 R S) hs
  exact vI8 (G := G) (gz2 R S hs)
    (heq_of_eq (congrArg (fun A => A (1 : ℝ)) hd))
private theorem vI9 {q r : G.Point} (h : q = r)
    {A V W : G.Horizontal q} {A' V' W' : G.Horizontal r}
    (hA : HEq A A') (hV : HEq V V') (hW : HEq W W') (s : ℝ) :
    G.e9.q8.inner q A W -
        2 * s ^ 2 * aKR G q W.val +
        4 * s * arB G.wC q V W =
      G.e9.q8.inner r A' W' -
        2 * s ^ 2 * aKR G r W'.val +
        4 * s * arB G.wC r V' W' := by
  cases h
  cases hA
  cases hV
  cases hW
  rfl
theorem vBh (R S : agU G p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP)
    (F : ahK G S.curve (nU τ₁ τ₂)
      S.zP) {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    {W : G.Horizontal (R.curve s)} {W' : G.Horizontal (S.curve s)} (hW : HEq W W') :
    aCy G R E s W = aCy G S F s W' := by
  let E' := d89 E (gz2 R S)
    (fun _ ht => lxL R S ht)
  have hd := eQO E (gz2 R S)
    (fun _ ht => lxL R S ht) hs
  have hp := vI9 (G := G) (gz2 R S hs) hd
    (lxL R S hs) hW s
  change aCy G R E s W =
    aCy G S E' s W' at hp
  exact hp.trans (lu8 E' F hs W')
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem vI3
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hmin : ajV p)
    (b : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qi (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qj ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U) (V : aoo G p R)
    (hV : ∀ s v, V.wJ s v = bI1 R b lift η (s, v)) :
    ∀ s ∈ nU τ₁ τ₂, iiJ V s = 0 := by
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hcont := (vBa j5 V).continuousOn
  apply hcont.lvg hab
  intro ψ hψ _ _
  let ξ := fun s => ψ s • η s
  have hξ : Qj ℝ ∞ ξ := hψ.smul hη
  have hξη : tsupport ξ ⊆ tsupport η := tsupport_smul_subset_right ψ η
  obtain ⟨Vξ, lvk, hVξ⟩ := jE5 R b lift ξ j5 hU hlift
    hright hξ (hξη.trans hsupport) (fun s hs => hsrc s (hξη hs))
  obtain ⟨Dξ⟩ := cgG Vξ
  have aaL (s : ℝ) (hs : s ∈ nU τ₁ τ₂) :
      axO Vξ s = ψ s • axO V s := by
    apply Subtype.ext
    have gz6 := fQa R b lift ξ Vξ hVξ
      (fun t ht => hright _ (hsrc t (hξη ht))) hs
    have dCr := fQa R b lift η V hV
      (fun t ht => hright _ (hsrc t ht)) hs
    have aj7 := congrArg Subtype.val (((G.jN.metric b).abS
      (lift (R.curve s)).1 (lift (R.curve s)).2).map_smul (ψ s) (η s))
    exact gz6.trans (aj7.trans
      (congrArg (fun w : ahC n => ψ s • w) dCr.symm))
  have hz := vBG v8 j5 Vξ Dξ hmin lvk
  change (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
    -aCy G R Dξ.bXf s (axO Vξ s)) = 0 at hz
  rw [intervalIntegral.integral_neg, neg_eq_zero] at hz
  rw [← hz]
  apply intervalIntegral.integral_congr_Ioo_of_le hab.le
  intro s hs
  change ψ s • iiJ V s =
    aCy G R Dξ.bXf s (axO Vξ s)
  rw [oY3 v8 j5 V Dξ.bXf hs,
    aaL s (Ioo_subset_Icc_self hs), vA9 j5, smul_eq_mul]
theorem vI2
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hmin : ajV p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (W : G.Horizontal (R.curve s)) :
    aCy G R E s W = 0 := by
  obtain ⟨b, U, lift, hU, hlift, hright, η, hη, hsupport, hsrc, hvalue⟩ :=
    oYA R hs W
  obtain ⟨V, _, hV⟩ := jE5 R b lift η j5 hU hlift hright hη
    hsupport hsrc
  have hz := vI3 v8 j5 hmin b lift η
    hU hlift hright hη hsupport hsrc V hV s (Ioo_subset_Icc_self hs)
  rw [oY3 v8 j5 V E hs] at hz
  have aaL : axO V s = W := Subtype.ext
    ((fQa R b lift η V hV
      (fun t ht => hright _ (hsrc t ht)) (Ioo_subset_Icc_self hs)).trans hvalue)
  rwa [aaL] at hz
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {P : Type} [Qh P] [Qm ℝ P]
noncomputable def doC (G : wN n X time I)
    (γ : ℝ × P → G.Point) (C : Set ℝ) (a b : ℝ) (p : P) : ℝ :=
  ∫ s in a..b, a4q G (fun r => γ (r, p)) C s
set_option maxHeartbeats 800000 in
theorem jF3 [FiniteDimensional ℝ P]
    (j5 : aaM.{u} n) {a b c : ℝ} (hab : a < b)
    {U : Set P} (hU : IsOpen U) {γ : ℝ × P → G.Point}
    (hγ : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) (gI n) ∞ γ (Icc a b ×ˢ U))
    (hc : c ∈ Icc a b) :
    Qg ℝ ∞ (doC G γ (Icc a b) a c) U := by
  let f : ℝ × P → ℝ := fun z => a4q G (fun r => γ (r, z.2)) (Icc a b) z.1
  have hd : Qg ℝ ∞ f (Icc a b ×ˢ U) :=
    ijg j5 (uniqueDiffOn_Icc hab) hU hγ
  have hi : Qg ℝ ∞ (fun z : P × ℝ => ∫ s in a..z.2, f (s, z.1)) (U ×ˢ Icc a b) :=
    jE2 (E := P) (F := ℝ) hab hU f hd
  change ContDiffOn ℝ ∞ (fun p : P => ∫ s in a..c, f (s, p)) U
  exact hi.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hz => ⟨hz, hc⟩)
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
theorem vAM
    (j5 : aaM.{u} n) (W : as6 G.e9)
    (hW : Qk (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) q (W q))) :
    Qk (gI n)
      ((gI n).prod
        𝓘(ℝ, ahC n →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun q => Bundle.TotalSpace.mk'
        (ahC n →L[ℝ] Qa ℝ (Fin n))
        (E := fun q => Qf (gI n) q →L[ℝ] G.Horizontal q)
        q (aYW G.wC W q)) := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  obtain ⟨C⟩ := H.idw
  have hCW := C.smooth.contMDiff.contMDiff (hW.contMDiffOn.of_le (by simp))
  apply (contMDiffOn_univ.mp hCW).congr
  intro q
  rw [C.llb univ isOpen_univ W hW.contMDiffOn q (mem_univ q)]
theorem vAN
    (j5 : aaM.{u} n) (W : as6 G.e9)
    (hW : Qk (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) q (W q))) :
    Qk (gI n) (𝓘(ℝ, ℝ)) ∞
      (fun q => aKR G q (W q).val) := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hI : Qk ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (gI n).tangent ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n)) G.Horizontal =>
        Bundle.TotalSpace.mk' (ahC n)
          (E := (Qf (gI n) : G.Point → Type _)) v.proj v.2.val) :=
    G.e9.dR9
  have hT := (H.bdO.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (hI.comp hW)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ (𝓘(ℝ, ℝ))).comp hT
private theorem oYT {γ : ℝ → G.Point} {J : Set ℝ}
    {Y Z : ∀ s, G.Horizontal (γ s)}
    (hγ : Qi (𝓘(ℝ, ℝ)) (gI n) ∞ γ J)
    (hY : Qi (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s) (Y s)) J)
    (hZ : Qi (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s) (Z s)) J) :
    Qg ℝ ∞ (fun s => G.e9.q8.inner (γ s) (Y s) (Z s)) J := by
  have hpair := (G.e9.q8.contMDiff.comp_contMDiffOn hγ).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial G.Point ℝ) hY hZ
  apply ContMDiffOn.contDiffOn
  intro s hs
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffWithinAt_totalSpace.mp (hpair s hs)).2
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem oYU
    (j5 : aaM.{u} n)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) (W : as6 G.e9)
    (hW : Qk (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) q (W q))) :
    ContinuousOn (fun s => aCy G R E s (W (R.curve s)))
      (nU τ₁ τ₂) := by
  let C := nU τ₁ τ₂
  let B := fun s => G.e9.q8.inner (R.curve s)
    (R.zP s) (W (R.curve s))
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hR := R.smooth.mono R.adn
  have hA := gzV R
  have hB : Qg ℝ ∞ B C := oYT hR hA
    (hW.comp_contMDiffOn hR)
  have aev := hR.gzW hC (1 : ℝ)
    (k := ∞) (by simp)
  have z8 := (vAM j5 W hW).comp_contMDiffOn hR
  have hDW := z8.clm_bundle_apply aev
  have aeS := oYT hR hA hDW
  have hscalar := ((vAN j5 W hW).comp_contMDiffOn
    hR).contDiffOn
  have aiL : Qg ℝ ∞ (fun s : ℝ => 2 * s ^ 2) C :=
    contDiffOn_const.mul (contDiffOn_id.pow 2)
  have hcont := (((hB.derivWithin hC (m := ∞) (by simp)).sub aeS).sub
    (aiL.mul hscalar)).continuousOn
  apply hcont.congr
  intro s hs
  have hd := lu3 E hs (hC s hs)
    ((hR s hs).mdifferentiableWithinAt (by simp)) W (hW (R.curve s))
  rw [jET R hs] at hd
  have hdB : Ql B _ C s := hd.congr_of_mem
    (fun r hr => by simp only [B, E.agrees r hr]) hs
  have hderiv := hdB.derivWithin (hC s hs)
  change aCy G R E s (W (R.curve s)) =
    derivWithin B C s - _ - 2 * s ^ 2 *
      aKR G (R.curve s) (W (R.curve s)).val
  unfold aCy cAy
  linarith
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
private theorem fP9 {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} {w : G.Horizontal r} (hv : HEq v w) : v.val = w.val := by
  cases h
  exact congrArg Subtype.val (eq_of_heq hv)
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (V W : aoo G p R) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n)) (c : ℝ)
theorem vzT
    (hW : ∀ s ∈ nU τ₁ τ₂, ∀ v,
      W.wJ s v = bPy V b lift η c (s, v))
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qi (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qg ℝ ∞ η (nU τ₁ τ₂))
    (hsrc : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, R.curve s ∈ U)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    (axO W s).val = (fun v w : ahC n => v + c • w)
      (axO V s).val ((G.jN.metric b).abS
        (lift (R.curve s)).1 (lift (R.curve s)).2 (η s)).val := by
  dsimp only
  by_cases hsupp : s ∈ tsupport η
  · obtain ⟨r, hr, hrv, hshift⟩ := oYy V b lift η c
      hU hlift hη hsrc
    let K := nU τ₁ τ₂ ∩ tsupport η
    let P := Ioo (-r) r
    have hsK : s ∈ K := ⟨hs, hsupp⟩
    have hP : IsOpen P := isOpen_Ioo
    have hzero : (0 : ℝ) ∈ P := ⟨neg_lt_zero.mpr hr, hr⟩
    have u7 : P ⊆ V.afZ := by
      rw [V.afZ_eq]
      exact Ioo_subset_Ioo (neg_le_neg hrv) hrv
    let β := fun z : ℝ × ℝ => lift (V.wJ z.1 z.2)
    have hβ : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β (K ×ˢ P) :=
      hlift.comp (V.azM.mono (fun z hz =>
        V.aA2 ⟨hz.1.1, u7 hz.2⟩))
        (fun z hz => (hshift z.1 hz.1 z.2 hz.2).1)
    have hrec (t : ℝ) (ht : t ∈ K) (u : ℝ) (hu : u ∈ P) :
        (G.jN.cylinder b).tol9 (β (t, u)) = V.wJ t u :=
      hright _ (hshift t ht u hu).1
    let β' := fun z : ℝ × ℝ => ((β z).1,
      (G.jN.wA b).bCZ (β z).2 ((c * z.2) • η z.1))
    have luB : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
        (fun z => (β z).2) (K ×ˢ P) := fun z hz => (hβ z hz).snd
    have hη' : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
        (𝓘(ℝ, Qa ℝ (Fin n))) ∞ (fun z : ℝ × ℝ => η z.1) (K ×ˢ P) :=
      hη.contMDiffOn.comp contMDiffOn_fst (fun _ hz => hz.1.1)
    have hv : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
        (𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun z : ℝ × ℝ => (c * z.2) • η z.1) (K ×ˢ P) :=
      (contMDiffOn_const.mul contMDiffOn_snd).smul hη'
    have hsp := (G.jN.wA b).dCp.comp
      (luB.prodMk hv) (fun z hz => (hshift z.1 hz.1 z.2 hz.2).2)
    have hβ' : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β'
        (K ×ˢ P) := fun z hz => (hβ z hz).fst.prodMk (hsp z hz)
    have et8 (t : ℝ) (ht : t ∈ K) (u : ℝ) (_hu : u ∈ P) :
        (G.jN.cylinder b).tol9 (β' (t, u)) = W.wJ t u := by
      rw [hW t ht.1]
      simp only [bPy, if_pos ht.2]
      rfl
    have dos : β' (s, 0) = β (s, 0) := by
      simp only [β', mul_zero, zero_smul, TopologicalSpace.Opens.cIL, Prod.mk.eta]
    have sO := hβ.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
      (fun _ hu => ⟨hsK, hu⟩)
    have hq := (dou b sO).contDiffAt (hP.mem_nhds hzero)
    have hlin : HasDerivAt (fun u : ℝ => (c * u) • η s) (c • η s) 0 := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const (η s)
    have hderiv : deriv (fun u => (β' (s, u)).2.val) 0 =
        deriv (fun u => (β (s, u)).2.val) 0 + c • η s := by
      apply HasDerivAt.deriv
      apply ((hq.differentiableAt (by simp)).hasDerivAt.add hlin).congr_of_eventuallyEq
      filter_upwards [hP.mem_nhds hzero] with u hu
      exact (G.jN.wA b).dCm (hshift s hsK u hu).2
    have hY := fP6 V b hP hzero hβ hrec hsK
    have hY' := fP6 W b hP hzero hβ' et8 hsK
    rw [hderiv, dos] at hY'
    have hbase := (hrec s hsK 0 hzero).trans (V.a0M s)
    have luC : β (s, 0) = lift (R.curve s) := congrArg lift (V.a0M s)
    rw [luC] at hbase hY hY'
    have hval := fP9 hbase.symm hY
    have b0b := fP9 hbase.symm hY'
    rw [b0b, hval, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
  · have heq : (fun u => W.wJ s u) = fun u => V.wJ s u :=
      funext (fun u => (hW s hs u).trans
        (dR3 V b lift η c hsupp))
    rw [jE4 W hs, jE4 V hs,
      heq, image_eq_zero_of_notMem_tsupport hsupp, map_zero, Submodule.coe_zero,
      smul_zero, add_zero]
    rfl
omit W in
theorem vzU {s : ℝ}
    (cGc : η s = 0) (hfix : ∀ v, V.wJ s v = R.curve s)
    (hrec : s ∈ tsupport η →
      (G.jN.cylinder b).tol9 (lift (R.curve s)) = R.curve s) (v : ℝ) :
    bPy V b lift η c (s, v) = R.curve s := by
  by_cases ht : s ∈ tsupport η
  · simp only [bPy, if_pos ht, dR5, hfix, cGc,
      smul_zero, TopologicalSpace.Opens.cIL, Prod.mk.eta, hrec ht]
  · rw [dR3 V b lift η c ht, hfix]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem vBm
    (F : ∀ q, G.Horizontal q → G.Horizontal q → G.Horizontal q →
      G.Horizontal q → G.Horizontal q → ℝ)
    {q r : G.Point} (h : q = r)
    {A Y Z DY DZ : G.Horizontal q} {A' Y' Z' DY' DZ' : G.Horizontal r}
    (hA : HEq A A') (hY : HEq Y Y') (hZ : HEq Z Z')
    (hDY : HEq DY DY') (hDZ : HEq DZ DZ') :
    F q A Y Z DY DZ = F r A' Y' Z' DY' DZ' := by
  cases h
  cases hA
  cases hY
  cases hZ
  cases hDY
  cases hDZ
  rfl
private theorem jFz {q r : G.Point} (h : q = r)
    (e : Qa ℝ (Fin n) ≃L[ℝ] G.Horizontal q) (v : G.Horizontal r) :
    HEq v (e ((h ▸ e).symm v)) := by
  cases h
  exact heq_of_eq (e.apply_symm_apply v).symm
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
theorem vBn (b : G.jN.index)
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : Qk (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qi (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
    (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
    {s : ℝ} (hs : s ∈ Icc a c) {Y Z DY DZ : G.Horizontal (R.curve s)}
    (v w d e : Qa ℝ (Fin n))
    (hY : HEq Y ((G.jN.metric b).abS (β s).1 (β s).2 v))
    (hZ : HEq Z ((G.jN.metric b).abS (β s).1 (β s).2 w))
    (hDY : HEq DY ((G.jN.metric b).abS (β s).1 (β s).2 d))
    (hDZ : HEq DZ ((G.jN.metric b).abS (β s).1 (β s).2 e)) :
    cRS R s Y Z DY DZ =
      M08.ac9 W.flow T x₀ (s, (β s).2.val) d e +
        M08.cgI W.flow T x₀ (Icc a c) (s, (β s).2.val)
          (derivWithin (fun r => (β r).2.val) (Icc a c) s) v w := by
  have htime (r : ℝ) (hr : r ∈ Icc a c) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr]
    exact (β r).1.property
  have hA := fii b R hsub hβ hrec hs (uniqueDiffOn_Icc hac s hs)
  let φ := fun (q : G.Point) (A Y Z DY DZ : G.Horizontal q) =>
    G.e9.q8.inner q DY DZ - byg G.wC q Y A Z A +
      2 * s * dRX G q A Y Z + 2 * s ^ 2 * dRY G q Y Z -
      4 * s * cA0 G q Y A Z
  have ad5 := vBm φ (hrec s hs).symm hA hY hZ hDY hDZ
  change φ (R.curve s) (R.zP s) Y Z DY DZ = _
  rw [ad5]
  rw [eua b W T x₀ (β s).2 s (β s).1 (lB s hs).symm,
    oZb b v8 W jo T hac htime x₀ (β s).2 hs (β s).1
      (lB s hs).symm hscalar]
  dsimp only [φ]
  ring
private theorem lvb
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    ∃ j : Qa ℝ (Fin n) ≃L[ℝ] G.Horizontal (R.curve s),
      ∃ B C : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ,
        (∀ v w, B v w = B w v) ∧ (∀ v w, C v w = C w v) ∧
        ∀ Y Z DY DZ : G.Horizontal (R.curve s),
          cRS R s Y Z DY DZ =
            B (j.symm DY) (j.symm DZ) + C (j.symm Y) (j.symm Z) := by
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  obtain ⟨b, N, β, hN, hsN, hβ, hrec, lB⟩ := gz3 R hs
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  obtain ⟨l, r, hal, hlr, hrb, hls, hsr, cZx, iJ⟩ :=
    M08.eue hab hs.1 le_rfl hs.2 hN
      (by simpa only [Icc_self, singleton_subset_iff] using hsN)
  have hsub : Icc l r ⊆ nU τ₁ τ₂ := Icc_subset_Icc hal hrb
  have hsub' : Icc l r ⊆ nU τ₁ τ₂ ∩ N :=
    fun _ hv => ⟨hsub hv, cZx hv⟩
  have hs' : s ∈ Icc l r := ⟨hls, hsr⟩
  obtain ⟨W⟩ := cmy b v8
  let x₀ := (β s).2
  let q := fun v => (β v).2.val
  let A := derivWithin q (Icc l r) s
  let B := M08.ac9 W.flow T x₀ (s, q s)
  let C := M08.cgI W.flow T x₀ (Icc l r) (s, q s) A
  let e := (G.jN.metric b).abS (β s).1 (β s).2
  let j : Qa ℝ (Fin n) ≃L[ℝ] G.Horizontal (R.curve s) :=
    hrec s (hsub' hs') ▸ e
  have htime (v : ℝ) (hv : v ∈ Icc l r) : T - v ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB v (hsub' hv)]
    exact (β v).1.property
  have hx : (β s).2 ∈ (chartAt (Qa ℝ (Fin n)) x₀).source :=
    mem_chart_source _ _
  have he : extChartAt (𝓡 n) x₀ (β s).2 = q s := by
    rw [extChartAt_coe]
    rfl
  have htarget := (extChartAt (𝓡 n) x₀).map_source
    (show (β s).2 ∈ (extChartAt (𝓡 n) x₀).source from by
      simpa only [extChartAt_source] using hx)
  refine ⟨j, B, C, ?_, ?_, ?_⟩
  · intro v w
    simpa only [he] using M08.fQk W.flow T hx s v w
  · intro v w
    simpa only [he] using M08.lvc W.flow jo T
      (uniqueDiffOn_Icc hlr) htime hx hs'
      (M08.fim hlr (isOpen_extChartAt_target (I := 𝓡 n) x₀)
        hs' htarget) A v w
  · intro Y Z DY DZ
    exact vBn R b v8 hscalar W jo x₀ hlr hsub
      (hβ.mono hsub') (fun v hv => hrec v (hsub' hv)) (fun v hv => lB v (hsub' hv))
      hs' (j.symm Y) (j.symm Z) (j.symm DY) (j.symm DZ)
      (jFz (hrec s (hsub' hs')) e Y)
      (jFz (hrec s (hsub' hs')) e Z)
      (jFz (hrec s (hsub' hs')) e DY)
      (jFz (hrec s (hsub' hs')) e DZ)
theorem vBo
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (Y Z DY DZ : G.Horizontal (R.curve s)) :
    cRS R s Y Z DY DZ = cRS R s Z Y DZ DY := by
  obtain ⟨j, B, C, hB, hC, h⟩ := lvb R jo j5 hs
  rw [h, h, hB, hC]
theorem vBp
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (Y Z DY DZ : G.Horizontal (R.curve s)) (c : ℝ) :
    cRS R s Y (c • Z) DY (c • DZ) =
      c * cRS R s Y Z DY DZ := by
  obtain ⟨j, B, C, hB, hC, h⟩ := lvb R jo j5 hs
  simp only [h, map_smul, smul_eq_mul]
  ring
theorem oXM
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (Y Z DY DZ : G.Horizontal (R.curve s)) (c : ℝ) :
    cRS R s (Y + c • Z) (Y + c • Z) (DY + c • DZ) (DY + c • DZ) =
      cRS R s Y Y DY DY +
        2 * c * cRS R s Y Z DY DZ +
        c ^ 2 * cRS R s Z Z DZ DZ := by
  obtain ⟨j, B, C, hB, hC, h⟩ := lvb R jo j5 hs
  have hsym := vBo R jo j5 hs Y Z DY DZ
  simp only [h] at hsym ⊢
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination -c * hsym
theorem oZc
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (Y P DP Z : G.Horizontal (R.curve s)) (c : ℝ) :
    dCq R s Y P DP (c • Z) =
      c * dCq R s Y P DP Z := by
  have h₁ := lvd R s Y (c • Z) P 0 DP
  have h₂ := lvd R s Y Z P 0 DP
  have hI := vBp R jo j5 hs Y Z P 0 c
  simp only [smul_zero] at hI
  rw [hI] at h₁
  simp only [map_smul, smul_eq_mul, iik j5, map_zero] at h₁ h₂
  linear_combination h₁ - c * h₂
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
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (V : aoo G p R)
  (D : a0L V) (b : G.jN.index)
  (v8 : aR5.{u, 0} G.wC G.oZ)
  (hscalar : Qk (gI n) (𝓘(ℝ, ℝ)) ∞
    (afA G.wC))
  (jo : kD.{0})
  (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
  (x₀ : G.jN.wA b) {N P : Set ℝ} (hN : IsOpen N) (hP : IsOpen P)
  (hzero : (0 : ℝ) ∈ P)
  {β : ℝ × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b}
  (hβ : Qi ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
    ((nU τ₁ τ₂ ∩ N) ×ˢ P))
  (hrec : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
    (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u)
  (lB : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
    (β (r, u)).1.val = T - r ^ 2)
private theorem oZJ
    (f : ∀ q : G.Point, G.Horizontal q → G.Horizontal q → G.Horizontal q → ℝ)
    {q r : G.Point} (h : q = r)
    {a v d : G.Horizontal q} {a' v' d' : G.Horizontal r}
    (ha : HEq a a') (hv : HEq v v') (hd : HEq d d') : f q a v d = f r a' v' d' := by
  cases h
  cases ha
  cases hv
  cases hd
  rfl
include v8 hscalar jo hN hP hzero hβ hrec lB
theorem vCH {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (hsN : s ∈ N) :
    let q := fun z : ℝ × ℝ => (β z).2.val
    let m := M08.ac9 W.flow T x₀
    let Γ := M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N)
    let a := M08.aue q (s, 0)
    let v := M08.apJ q (s, 0)
    let d := M08.bcu Γ q (M08.apJ q) (s, 0)
    let P₀ := fun z => M08.ay9 W.flow T x₀ (s, z)
    m (s, q (s, 0)) d d +
        m (s, q (s, 0)) (M08.be2 Γ (s, q (s, 0)) v a v) a -
        m (s, q (s, 0)) (fderiv ℝ Γ (s, q (s, 0)) (1, 0) v v) a +
        (fderiv ℝ (fderiv ℝ P₀) (q (s, 0)) v v -
          fderiv ℝ P₀ (q (s, 0)) (Γ (s, q (s, 0)) v v)) =
      dR2 V D s := by
  let S := nU τ₁ τ₂ ∩ N
  let Ω := (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ∩ N) ×ˢ P
  let q := fun z : ℝ × ℝ => (β z).2.val
  let Γ := M08.aEa W.flow T x₀ S
  let j : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      G.Horizontal ((G.jN.cylinder b).tol9 (β (s, 0))) :=
    (G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2
  have hsS : s ∈ S := ⟨Ioo_subset_Icc_self hs, hsN⟩
  have dSb : S ∈ 𝓝 s := inter_mem (Icc_mem_nhds hs.1 hs.2) (hN.mem_nhds hsN)
  have hS : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)).inter hN
  have htime (r : ℝ) (hr : r ∈ S) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr 0 hzero]
    exact (β (r, 0)).1.property
  have hΩ : IsOpen Ω := (isOpen_Ioo.inter hN).prod hP
  have hq : ContDiffOn ℝ ∞ q Ω := (gzT b hβ).mono
    (fun _ hz => ⟨⟨Ioo_subset_Icc_self hz.1.1, hz.1.2⟩, hz.2⟩)
  have hp : (s, (0 : ℝ)) ∈ Ω := ⟨⟨hs, hsN⟩, hzero⟩
  have hqd := (hq.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hβ₀ : ContMDiffOn (𝓘(ℝ, ℝ)) (gI n) ∞ (fun r => β (r, 0)) S :=
    hβ.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn
      (fun _ hr => ⟨hr, hzero⟩)
  have hbase (r : ℝ) (hr : r ∈ S) :
      (G.jN.cylinder b).tol9 (β (r, 0)) = R.curve r :=
    (hrec r hr 0 hzero).trans (V.a0M r)
  have dSd : derivWithin (fun r => q (r, 0)) S s = M08.aue q (s, 0) := by
    rw [derivWithin_of_mem_nhds dSb]
    exact (M08.bkj q hqd).deriv
  have fHk : deriv (fun v => q (s, v)) 0 = M08.apJ q (s, 0) :=
    (M08.bCn q hqd).deriv
  have vCI := vCJ hΩ q hq hp Γ dSb
  have hA := (lvt R b hN hβ₀ hbase hsS).trans
    (heq_of_eq (congrArg (fun v : EuclideanSpace ℝ (Fin n) => j v) dSd))
  have hY := (fP6 V b hP hzero hβ hrec hsS).trans
    (heq_of_eq (congrArg (fun v : EuclideanSpace ℝ (Fin n) => j v) fHk))
  have hDY := (vCK V D b v8 W x₀
    hN hP hzero hβ hrec lB hsS).trans
      (heq_of_eq (congrArg (fun v : EuclideanSpace ℝ (Fin n) => j v) vCI.symm))
  have aeF := oZJ (G := G)
    (fun q a v d => G.e9.q8.inner q d d +
      byg G.wC q v a a v +
      2 * s ^ 2 * dRY G q v v -
      4 * s * cA0 G q v a v +
      2 * s * cA0 G q a v v)
    (hbase s hsS).symm hA hY hDY
  exact (vCL b W v8 hscalar jo T hS htime x₀
    (β (s, 0)).2 hsS dSb (β (s, 0)).1 (lB s hsS 0 hzero).symm _ _ _).trans
      aeF.symm
theorem vCM (aFO : P ⊆ V.afZ) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (hsN : s ∈ N) :
    let q := fun z : ℝ × ℝ => (β z).2.val
    let m := M08.ac9 W.flow T x₀
    let Γ := M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N)
    let a := M08.aue q (s, 0)
    let z := M08.a71 Γ q (M08.apJ q) (s, 0)
    let d := M08.bcu Γ q (M08.aue q) (s, 0)
    let P₀ := fun z => M08.ay9 W.flow T x₀ (s, z)
    m (s, q (s, 0)) d z - fderiv ℝ P₀ (q (s, 0)) z +
        fderiv ℝ m (s, q (s, 0)) (1, 0) a z =
      aCy G R D.bXf s (b6f V D s) := by
  let S := nU τ₁ τ₂ ∩ N
  let Ω := (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ∩ N) ×ˢ P
  let q := fun z : ℝ × ℝ => (β z).2.val
  let Γ := M08.aEa W.flow T x₀ S
  let j : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      G.Horizontal ((G.jN.cylinder b).tol9 (β (s, 0))) :=
    (G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2
  have hsS : s ∈ S := ⟨Ioo_subset_Icc_self hs, hsN⟩
  have dSb : S ∈ 𝓝 s := inter_mem (Icc_mem_nhds hs.1 hs.2) (hN.mem_nhds hsN)
  have hS : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)).inter hN
  have htime (r : ℝ) (hr : r ∈ S) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr 0 hzero]
    exact (β (r, 0)).1.property
  have hΩ : IsOpen Ω := (isOpen_Ioo.inter hN).prod hP
  have hq : ContDiffOn ℝ ∞ q Ω := (gzT b hβ).mono
    (fun _ hz => ⟨⟨Ioo_subset_Icc_self hz.1.1, hz.1.2⟩, hz.2⟩)
  have hp : (s, (0 : ℝ)) ∈ Ω := ⟨⟨hs, hsN⟩, hzero⟩
  have hqd := (hq.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hβ₀ : ContMDiffOn (𝓘(ℝ, ℝ)) (gI n) ∞ (fun r => β (r, 0)) S :=
    hβ.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn
      (fun _ hr => ⟨hr, hzero⟩)
  have hbase (r : ℝ) (hr : r ∈ S) :
      (G.jN.cylinder b).tol9 (β (r, 0)) = R.curve r :=
    (hrec r hr 0 hzero).trans (V.a0M r)
  have dSd : derivWithin (fun r => q (r, 0)) S s = M08.aue q (s, 0) := by
    rw [derivWithin_of_mem_nhds dSb]
    exact (M08.bkj q hqd).deriv
  have vCN := vCO hΩ q hq hp Γ dSb
  have kV7 := oZG hΩ q hq hp Γ
  have hA := (lvt R b hN hβ₀ hbase hsS).trans
    (heq_of_eq (congrArg (fun v : EuclideanSpace ℝ (Fin n) => j v) dSd))
  have hDA := (vB2 R b v8 W x₀ hN hβ₀ hbase
    (fun r hr => lB r hr 0 hzero) D.bXf hsS).trans
      (heq_of_eq (congrArg (fun v : EuclideanSpace ℝ (Fin n) => j v) vCN.symm))
  have hZ : HEq (b6f V D s)
      (j (M08.a71 Γ q (M08.apJ q) (s, 0))) := by
    rw [c1q V D hsS.1]
    exact (luA V D b v8 W x₀
      inter_subset_left hP hzero aFO hβ hrec lB hsS).trans
        (heq_of_eq (congrArg (fun v : EuclideanSpace ℝ (Fin n) => j v) kV7.symm))
  have aeF := oZJ (G := G)
    (fun q a d z => G.e9.q8.inner q d z -
      2 * s ^ 2 * aKR G q z.val +
      4 * s * arB G.wC q a z)
    (hbase s hsS).symm hA hDA hZ
  exact (vCP b W v8 hscalar jo T hS htime x₀
    (β (s, 0)).2 hsS dSb (β (s, 0)).1 (lB s hsS 0 hzero).symm _ _ _).trans
      aeF.symm
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT Poincare.VectorBundle
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [T2Space M] {J : Set ℝ}
private def dDX (g : RiemannianMetric n M) (V : Set M) :
    Set (bXA n M) :=
  letI : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  {q | q.1.val.1 ∈ V ∧ Orthonormal ℝ (bmX.vector q.1) ∧ ‖q.2‖ = 1 ∧
    ∀ i j, q.2 (Sum.inl (i, j)) = -q.2 (Sum.inl (j, i))}
private lemma wzw (g : RiemannianMetric n M)
    (V : Set M) {K : Set M} (hK : Qn K) (hKV : K ⊆ V) :
    Qn {q : dDX g V | q.val.1.val.1 ∈ K} := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert wni g hK using 1
  ext q
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
    exists_eq_right, dDX]
  constructor
  · tauto
  · intro h
    exact ⟨⟨hKV h.1, h.2⟩, h.1⟩
private def gEa (x : M) (e : Fin n → Qf (𝓡 n) x)
    (z : Qa ℝ ((Fin n × Fin n) ⊕ Fin n)) : bXA n M :=
  (⟨(x, fun i => ⟨x, e i⟩), fun _ => rfl⟩, z)
omit [T2Space M] in
private lemma wzx
    (hC : ai0.{u}) (F : bY n M J)
    (g : RiemannianMetric n M) (V : Set M) (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J)
    (φ : ℝ × M → ℝ) (ψ : ℝ → ℝ)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => φ (t, x)))
    (hpos : ∀ q : dDX g V,
      0 ≤ dDF F T₀ φ ψ t q) (x : M) (hx : x ∈ V) :
    let b := (F.metric t).orthonormalBasis x
    (Matrix.fromBlocks
      (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) ×
          Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) =>
        (F.connection t).jW x (b ac.1) (b ac.2) (b de.1) (b de.2) +
          ψ t * aNX ac.1 ac.2 de.1 de.2)
      (fun ac d => akR (F.connection t) x (b ac.1) (b ac.2) (b d))
      (fun c de => akR (F.connection t) x (b de.1) (b de.2) (b c))
      (fun a c => aLs (F.connection t) (t - T₀) x (b a) (b c) +
        φ (t, x) * (if a = c then 1 else 0))).PosSemidef := by
  apply wzz hC F g ht
    (t - T₀) x (fun x => φ (t, x)) hφ (ψ t)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro e he z hz bgF
  have hn : gEa x e z ∈ dDX g V := ⟨hx, he, hz, bgF⟩
  have h := hpos ⟨gEa x e z, hn⟩
  dsimp only [dDF, fTv,
    gEa, bmX.vector] at h
  simp only [cast_eq] at h
  dsimp only
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h ⊢
  linarith only [h]
omit [T2Space M] in
private lemma pmi
    (hC : ai0.{u}) (F : bY n M J)
    (g : RiemannianMetric n M) (V : Set M) (T₀ t : ℝ) (φ : ℝ × M → ℝ) (ψ : ℝ → ℝ)
    (q : dDX g V) :
    ∃ (U : Fin (Module.finrank ℝ (Qf (𝓡 n) q.val.1.val.1)) →
        Fin (Module.finrank ℝ (Qf (𝓡 n) q.val.1.val.1)) → ℝ)
      (W : Fin (Module.finrank ℝ (Qf (𝓡 n) q.val.1.val.1)) → ℝ),
      (∀ a b, U a b = -U b a) ∧
      (Real.sqrt (∑ a, ∑ b, (U a b) ^ 2) ≠ 0 ∨ Real.sqrt (∑ a, (W a) ^ 2) ≠ 0) ∧
      ∀ s, dDF F T₀ φ ψ s q =
        cSJ F T₀ t q.val.1.val.1
          (fun r y => φ (r, y)) ψ U W s := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let C := cha (F.metric t) q.val.1.val.1 (bmX.vector q.val.1)
  refine ⟨cSK C (fun i j => q.val.2 (Sum.inl (i, j))),
    c2k C (fun i => q.val.2 (Sum.inr i)),
    wzA C _ q.property.2.2.2, ?_, ?_⟩
  · exact wzB (F.metric t) q.val
      q.property.2.1.linearIndependent q.property.2.2.1
  · exact wzC hC F T₀ t φ ψ q.val
private theorem wzD
    (hC : ai0.{u}) (F : bY n M J)
    (g : RiemannianMetric n M) {O : M} (S : bY.bd4 F O)
    (V : Set M) (hV : IsOpen V)
    (kZ : ∀ r : ℝ, Qn {x | S.toFun x ≤ r ∧ x ∈ V})
    {T K ε δ A : ℝ} (hT : 0 < T) (hJ : Ioc 0 T ⊆ interior J) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Ioc 0 T, ∀ x ∈ V, ∀ j ≤ 2,
      (F.connection t).aah j x ≤ K)
    (kq : ∀ t ∈ Ioc 0 T, ∀ x ∈ V, (F.connection t).aaO x)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hA : dTH n K T + (n : ℝ) * S.bound < A)
    (cQ : dTH n K T * δ ≤ ε)
    (bbH : δ * Real.exp (A * T) ≤ 1) :
    ∀ t ∈ Ioc 0 T, ∀ q : dDX g V,
      0 < dDF F 0
        (fun p => ε * Real.exp (A * p.1) * S.toFun p.2 / p.1)
        (fun s => δ * Real.exp (A * s)) t q := by
  let φ := fun p : ℝ × M => ε * Real.exp (A * p.1) * S.toFun p.2 / p.1
  let ψ := fun s => δ * Real.exp (A * s)
  let Q := fun (q : dDX g V) s =>
    dDF F 0 φ ψ s q
  have agt : 0 < A := by
    have hc := pl0 (n := n) hK hT.le
    have hl := mul_nonneg (Nat.cast_nonneg n) S.bound_nonneg
    linarith only [hc, hl, hA]
  let C := 6 * (n : ℝ) ^ 4 * K + 3 * (n : ℝ) ^ 5 * K ^ 2
  have bdI : 0 ≤ C := by dsimp only [C]; positivity
  have mo (t : ℝ) (ht : t ∈ Ioc 0 T) (q : dDX g V)
      (hscalar : ∀ z u w : ℝ, -C * w ^ 2 - C * u * w ≤ z → u ≠ 0 ∨ w ≠ 0 →
        0 < z + φ (t, q.val.1.val.1) * w ^ 2 + ψ t * u ^ 2) : 0 < Q q t := by
    obtain ⟨U, W, hU, hn, heq⟩ := pmi hC F g V 0 t φ ψ q
    have jG := wzE (F.connection t)
      (hC.acO n M (F.metric t) (F.connection t)) ht.1.le q.val.1.val.1
      (kq t ht q.val.1.val.1 q.property.1)
      (hbound t ht q.val.1.val.1 q.property.1) U W hU
    have hp := hscalar _ _ _ jG hn
    change 0 < dDF F 0 φ ψ t q
    rw [heq t, plY F 0 t q.val.1.val.1
      (fun s y => φ (s, y)) ψ U W hU]
    simpa only [sub_zero,
      Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg (W a))),
      Real.sq_sqrt (Finset.sum_nonneg (fun a _ =>
        Finset.sum_nonneg (fun b _ => sq_nonneg (U a b))))] using hp
  obtain ⟨L, hL, hLV, abY⟩ := S.wmC
    V kZ bdI hε hδ agt.le (T := T)
  obtain ⟨t₀, ht₀, z5⟩ := S.lGV
    bdI hε hδ agt.le
  intro t ht q
  let a := min t t₀ / 2
  have ha : 0 < a := half_pos (lt_min ht.1 ht₀)
  have hat : a ≤ t := (half_le_self (le_of_lt (lt_min ht.1 ht₀))).trans (min_le_left _ _)
  have lJs : a ≤ t₀ := (half_le_self (le_of_lt (lt_min ht.1 ht₀))).trans (min_le_right _ _)
  have haT : a ≤ T := hat.trans ht.2
  have htime {s : ℝ} (hs : s ∈ Icc a T) : s ∈ Ioc 0 T := ⟨ha.trans_le hs.1, hs.2⟩
  have wzF (s : ℝ) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => φ (s, x)) := by
    simpa only [φ, mul_div_right_comm, Pi.mul_apply] using!
      (contMDiff_const.mul S.smooth : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => (ε * Real.exp (A * s) / s) * S.toFun y))
  have afe : ContinuousOn (Function.uncurry Q) (univ ×ˢ Icc a T) := by
    rintro ⟨p, s⟩ hs
    have agR := (htime hs.2).1
    have g8u : ContinuousAt φ (s, p.val.1.val.1) := by
      apply ContinuousAt.div _ continuousAt_fst agR.ne'
      exact ((continuousAt_const.mul ((Real.continuous_exp.continuousAt).comp
        (continuousAt_const.mul continuousAt_fst))).mul
          (S.smooth.continuous.continuousAt.comp continuousAt_snd))
    have ipB : ContinuousAt ψ s := by dsimp only [ψ]; fun_prop
    exact ((wm8 hC F 0 (hJ (htime hs.2))
      (by simpa using agR.ne') p.val g8u ipB).comp
        (f := fun z : dDX g V × ℝ => (z.2, z.1.val))
        (continuousAt_snd.prodMk (continuousAt_subtype_val.comp continuousAt_fst))).continuousWithinAt
  have hderiv (p : dDX g V) (s : ℝ) (hs : s ∈ Ioc a T) :
      Ql (Q p) (deriv (Q p) s) (Icc a T) s := by
    have hs' := htime (Ioc_subset_Icc_self hs)
    apply HasDerivAt.hasDerivWithinAt
    apply DifferentiableAt.hasDerivAt
    apply wzp hC F 0
      (hJ hs') (by simpa using hs'.1.ne') p.val
    · exact ((S.fTu ε A s p.val.1.val.1).div
        (hasDerivAt_id s) hs'.1.ne').differentiableAt
    · exact (((hasDerivAt_id s).const_mul A).exp.const_mul δ).differentiableAt
  have kS (p : dDX g V) (s : ℝ) (hs : s ∈ Ioc a T)
      (hzero : Q p s = 0) (hnonneg : ∀ r, 0 ≤ Q r s) : 0 < deriv (Q p) s := by
    have hs' := htime (Ioc_subset_Icc_self hs)
    obtain ⟨U, W, hU, hn, heq⟩ := pmi hC F g V 0 s φ ψ p
    have lwe : Q p = cSJ F 0 s p.val.1.val.1
        (fun r y => φ (r, y)) ψ U W := funext heq
    have aPN := wzx hC F g V 0 (hJ hs')
      φ ψ (wzF s) hnonneg
    have hψ : δ * Real.exp (A * s) ≤ 1 := le_trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hs'.2 agt.le)) hδ.le) bbH
    rw [lwe]
    apply wzo hC S (hJ hs') hs'.1 hs'.2 hK
      p.val.1.val.1 (hbound s hs' p.val.1.val.1 p.property.1) hε hδ hA cQ hψ U W hU hn
    · filter_upwards [hV.mem_nhds p.property.1] with y hy
      simpa only [sub_zero] using aPN y hy
    · exact (heq s).symm.trans hzero
  have hp := Poincare.acI.wzG
    (wzw g V hL hLV) afe hderiv kS
    (fun p => mo a ⟨ha, haT⟩ p (z5 a ⟨ha, lJs⟩ p.val.1.val.1))
    (fun p hp s hs => mo s (htime hs) p
      (abY s (htime hs) p.val.1.val.1 p.property.1 hp))
  exact hp q t ⟨hat, ht.2⟩
theorem wzr
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M]
    [Qd (𝓡 n) ∞ M] [T2Space M]
    (hC : ai0.{u})
    {a b T : ℝ} (F : bY n M (Ioo a b)) (O : M)
    (S : bY.bd4 F O) (V : Set M) (hV : IsOpen V)
    (kZ : ∀ r : ℝ, Qn {x | S.toFun x ≤ r ∧ x ∈ V})
    (hT : 0 < T) (hJ : Ioc 0 T ⊆ Ioo a b)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Ioc 0 T, ∀ x ∈ V, ∀ j ≤ 2,
      (F.connection t).aah j x ≤ K)
    (kq : ∀ t ∈ Ioc 0 T, ∀ x ∈ V,
      (F.connection t).aaO x) :
    ∀ t ∈ Ioc 0 T, ∀ x ∈ V, dpm F t x t := by
  let C := dTH n K T
  let A := C + (n : ℝ) * S.bound + 1
  let η := (C + 1) / Real.exp (A * T)
  have hCpos : 0 < C := pl0 hK hT.le
  have hden : 0 < C + 1 := by linarith
  have hη : 0 < η := div_pos hden (Real.exp_pos _)
  have apU : C + (n : ℝ) * S.bound < A := by dsimp only [A]; linarith
  have hJ' : Ioc 0 T ⊆ interior (Ioo a b) := by simpa only [interior_Ioo] using hJ
  intro t ht x hx
  have hnonneg (g : RiemannianMetric n M) (q : dDX g V) :
      0 ≤ fTv F 0 t q := by
    let Q := fun ε : ℝ => dDF F 0
      (fun p => ε * Real.exp (A * p.1) * S.toFun p.2 / p.1)
      (fun s => (ε / (C + 1)) * Real.exp (A * s)) t q
    have hcont : Qo Q := by
      dsimp only [Q, dDF]
      fun_prop
    have hlim : Filter.Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 (fTv F 0 t q)) := by
      simpa only [Q, dDF, zero_mul, zero_div, add_zero] using!
        (hcont.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    have hδ : 0 < ε / (C + 1) := div_pos hε.1 hden
    have cQ : C * (ε / (C + 1)) ≤ ε := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).2
      nlinarith only [hε.1]
    have hψ : (ε / (C + 1)) * Real.exp (A * T) ≤ 1 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).2
      have hh := (le_div_iff₀ (Real.exp_pos (A * T))).mp hε.2.le
      simpa only [one_mul] using hh
    exact (wzD hC F g S V hV kZ hT hJ' hK hbound kq
      hε.1 hδ apU cQ hψ t ht q).le
  apply wzH hC F (F.metric t) (hJ ht) t x
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  intro e he z hz bgF
  have hn : gEa x e z ∈ dDX (F.metric t) V := ⟨hx, he, hz, bgF⟩
  have h := hnonneg (F.metric t) ⟨gEa x e z, hn⟩
  simpa only [fTv, gEa, bmX.vector,
    cast_eq, sub_zero] using h
end Poincare.bY.ad8
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [ConnectedSpace M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem qff
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qf (𝓡 n) p)
    (c b : ℝ) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b (hc.trans hcb) hmax)) :
    (Z, c) ∈ A.ahS :=
  ⟨y6n jo hL aaJ ko A Z c b hc hcb hmax hmin,
    y6o jo hL aaJ ko
      A Z c b hc hcb hmax hmin⟩
theorem y6j
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qf (𝓡 n) p)
    (b : ℝ) (hb : (Z, b) ∈ A.ahS) (c : ℝ) (hc : 0 < c) (hcb : c ≤ b) :
    (Z, c) ∈ A.ahS := by
  rcases lt_or_eq_of_le hcb with hlt | rfl
  · obtain ⟨_, hmax, hmin, _⟩ := hb.1
    exact qff jo hL aaJ ko A Z c b
      hc hlt hmax hmin
  · exact hb
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M] [ConnectedSpace M]
theorem qfd {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) {p : M} (A : apa F T iE p)
    (G : OpenPartialHomeomorph (TangentSpace (𝓡 n) p × ℝ) (M × ℝ))
    (hsource : G.source = A.ahS)
    (yI : ∀ z, G z = (A.gamma z.1 z.2, z.2))
    (hinv : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
      ContMDiffOn ((𝓡 n).prod (𝓘(ℝ, ℝ)))
        ((𝓘(ℝ, TangentSpace (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) ∞ G.symm G.target)
    (htarget : G.target ⊆ Set.univ ×ˢ Set.Ioo 0 iE)
    (htime : ∀ z ∈ G.target, (G.symm z).2 = z.2) (z : M × ℝ) (hz : z ∈ G.target) :
    ∃ r : aZQ F T iE p z.1 z.2,
      r.path.curve = A.gamma (G.symm z).1 ∧ r.neighborhood = G.target ∧
      r.representative = fun w ↦ A.action (G.symm w).1 w.2 / (2 * Real.sqrt w.2) := by
  have l7 (w : M × ℝ) (hw : w ∈ G.target) :
      A.dCG (G.symm w).1 w.2 := by
    have hmem : G.symm w ∈ A.ahS := hsource ▸ G.map_target hw
    have hu := hmem.1
    rw [htime w hw] at hu
    exact hu
  have j6 (w : M × ℝ) (hw : w ∈ G.target) : A.gamma (G.symm w).1 w.2 = w.1 := by
    have heq := congrArg Prod.fst ((yI (G.symm w)).symm.trans (G.right_inv hw))
    simpa only [htime w hw] using heq
  let f : M × ℝ → ℝ := fun w ↦ A.action (G.symm w).1 w.2 / (2 * Real.sqrt w.2)
  have hf := y6L jo aaJ ko A G htarget hinv
  have gMN (w : M × ℝ) (hw : w ∈ G.target) : f w = aat F T p w.1 w.2 := by
    obtain ⟨ht, hm, hmin, _⟩ := l7 w hw
    have h := (iFq hL A
      (G.symm w).1 w.2 ht hm).mpr hmin
    rw [j6 w hw] at h
    exact h.symm
  obtain ⟨ht, hm, hmin, huniq⟩ := l7 z hz
  let P := A.path (G.symm z).1 z.2 ht hm
  have hP0 : P.curve 0 = p := (congrFun (A.aFA _ _ ht hm) 0).trans (A.bfQ _)
  have gwF : P.curve z.2 = z.1 := (congrFun (A.aFA _ _ ht hm) z.2).trans (j6 z hz)
  have oD : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x ↦ f (x, z.2)) {x | (x, z.2) ∈ G.target} :=
    hf.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun x hx ↦ hx)
  have hcenter := hf.contMDiffAt (G.open_target.mem_nhds hz)
  have y6Q : ∃ d : ℝ, HasDerivAt (fun t ↦ f (z.1, t)) d z.2 := by
    have h := (hcenter.comp z.2 (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt
    exact ⟨_, (h.differentiableAt (by simp)).hasDerivAt⟩
  refine ⟨{
    ai5 := ht
    ad4 := hm
    path := P
    fiH := hP0
    fiI := gwF
    minimizing := hmin
    ijW := mkW hL ht hm.le P hP0 gwF hmin
    ijV := ?_
    neighborhood := G.target
    a5x := G.open_target
    aCc := hz
    representative := f
    cbo := gMN
    eQ7 := hcenter
    eQ8 := oD
    dSj := hcenter.comp z.1 (contMDiffAt_id.prodMk contMDiffAt_const)
    fUl_derivative := y6Q
    bI3 := cvH F T P.curve
    ijX := ?_
    jGx := ?_ }, A.aFA _ _ ht hm, rfl, rfl⟩
  · intro q hq0 eLv aKC
    have y6R : q.curve z.2 = A.gamma (G.symm z).1 z.2 := eLv.trans (j6 z hz).symm
    simpa only [P, A.aFA] using huniq q hq0 y6R aKC
  · intro s hs
    exact mk9 jo ko hm.le
      (Set.Ioo_subset_Icc_self hs) (P.curve s)
  · change IntervalIntegrable (fun s ↦ s * Real.sqrt s * c1z F T P.curve
      (cvH F T P.curve) s) MeasureTheory.volume 0 z.2
    simp only [P, A.aFA]
    exact y6S jo aaJ ko A (G.symm z).1 z.2 ht hm
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [ConnectedSpace M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p q : M} {b : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem y4H
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (r : aZQ F T iE p q b)
    (cAc : cic F T r.representative b q =
      (n : ℝ) / (2 * b) - (F.connection (T - b)).aF q -
        bwq F T r.path.curve r.bI3 b /
          (2 * b * Real.sqrt b)) :
    ∀ v w : Qf (𝓡 n) q,
      (F.connection (T - b)).e4 q v w +
        (F.connection (T - b)).k8 (fun x ↦ r.representative (x, b)) q v w =
          (F.metric (T - b)).inner q v w / (2 * b) := by
  obtain ⟨Z, abf, _⟩ := gMK jo hL aaJ ko
    A b r.ai5 r.ad4 r.path r.fiH r.minimizing
  have j6 : A.gamma Z b = q := (abf ⟨r.ai5.le, le_rfl⟩).symm.trans r.fiI
  have aeG : Set.EqOn r.path.curve (A.path Z b r.ai5 r.ad4).curve (Set.Icc 0 b) := by
    rw [A.aFA]
    exact abf
  have hmin := (j26 r.path
    (A.path Z b r.ai5 r.ad4) aeG).mp r.minimizing
  let O : Set M := {x | (x, b) ∈ r.neighborhood}
  have hO : IsOpen O := r.a5x.preimage (continuous_id.prodMk continuous_const)
  have hqO : A.gamma Z b ∈ O := by rw [j6]; exact r.aCc
  have hvalue : r.representative (A.gamma Z b, b) = A.action Z b / (2 * Real.sqrt b) := by
    rw [j6]
    exact mkZ r A Z abf
  have nW : ∀ᶠ x in 𝓝 (A.gamma Z b), r.representative (x, b) ≤ aat F T p x b := by
    filter_upwards [hO.mem_nhds hqO] with x hx
    exact (r.cbo (x, b) hx).le
  have y6J : (F.connection (T - b)).laplacian (fun x ↦ r.representative (x, b)) (A.gamma Z b) =
      (n : ℝ) / (2 * b) - (F.connection (T - b)).aF (A.gamma Z b) -
        bwq F T (A.gamma Z)
          (cvH F T (A.gamma Z)) b / (2 * b * Real.sqrt b) := by
    rw [j6, ← mk5 jo ko r A Z abf]
    exact cAc
  have h := y6K jo hL aaJ ko
    A Z b r.ai5 r.ad4 hmin (fun x ↦ r.representative (x, b)) O hO hqO
      r.eQ8 hvalue nW y6J
  rwa [j6] at h
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.oz
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem zcP (K : oz 2 M) :
    Nonempty (afq K) := by
  classical
  obtain ⟨reference⟩ := (inferInstance : Nonempty M)
  obtain ⟨scale, hpos, hdiv, gvb⟩ := K.zjT
  choose base hbase hbound using fun k : ℕ =>
    K.y92 reference (hpos k)
  exact ⟨{
    reference := reference
    scale := scale
    iO := hpos
    fkc := hdiv
    rescaling := fun k => Classical.choice (gvb k)
    base := base
    p21 := hbase
    f0y := fun k => by simpa using hbound k }⟩
end PoincareMT.oz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open nD rH
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem xyt {u : ℝ} (hu : u ≤ 0)
    (B : abl) (m : ℕ) (z : e8) :
    ah1 u B m z ≤
      ah1 0 (b2e u B) m z := by
  unfold ah1
  simp only [gE7 (hu.trans_lt zero_lt_one)]
  exact Finset.sum_le_sum fun k _ =>
    lN.lSL hu zero_lt_one z.1 z.2 _
theorem xyu (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : ℝ}, u ≤ 0 →
      ∀ (B : abl) (theta : aZ) (c : ℝ),
      (∀ a b : Fin 3, Qe ℝ ∞ (fun y =>
        vh B (chartAt E₂ theta) y a b) (0, c)) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ m, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        vh B (chartAt E₂ theta) y a b -
          ab6 u (chartAt E₂ theta) y a b) (0, c)‖ ≤ A) →
      ah1 u B m (theta, c) ≤ K * A ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := psB m
  refine ⟨K, hK, ?_⟩
  intro u hu B theta c hB A hA qO
  apply (xyt hu B m (theta, c)).trans
  apply hbound (b2e u B) theta c
  · intro a b
    simp only [gE6]
    exact ((hB a b).add (dT4 0 theta a b).contDiffAt).sub
      (dT4 u theta a b).contDiffAt
  · exact hA
  · intro j hj a b
    have heq : (fun y =>
        vh (b2e u B) (chartAt E₂ theta)
          y a b - ab6 0 (chartAt E₂ theta) y a b) =
        (fun y => vh B (chartAt E₂ theta) y a b -
          ab6 u (chartAt E₂ theta) y a b) := by
      funext y
      rw [gE6]
      ring
    rw [heq]
    exact qO j hj a b
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.M51
open auj
structure bq9 (S : afB.{u})
    (N : aKm S) (C : a0R S N)
    (n : ℕ) (F : kW.{u}) where
  extension : aC8 F
  observation : adG extension.extended
  b15 : apF (aFf S N C n) extension.extended observation
  amQ : ai7 extension.extended
  a6U : aIo extension.extended extension.extended.vO
  evU : dD4 extension.extended
  start_le : wO (aFf S N C n).i ≤ observation.H
  evY : observation.H ≤ wO ((aFf S N C n).i + 1)
  gEu : observation.H < wO ((aFf S N C n).i + 1) →
    extension.extended.vO = Ico 0 observation.H
namespace bq9
variable {S : afB.{u}}
  {N : aKm S} {C : a0R S N}
  {n : ℕ} {F : kW.{u}}
noncomputable def lJ1 (O : adG F)
    (old : apF (aFf S N C n) F O)
    (amQ : ai7 F)
    (policy : aIo F F.vO) (tail : dD4 F)
    (hstart : wO (aFf S N C n).i ≤ O.H)
    (j6 : O.H ≤ wO ((aFf S N C n).i + 1))
    (cW : O.H < wO ((aFf S N C n).i + 1) →
      F.vO = Ico 0 O.H) : bq9 S N C n F where
  extension := aC8.refl F
  observation := O
  b15 := old
  amQ := amQ
  a6U := policy
  evU := tail
  start_le := hstart
  evY := j6
  gEu := cW
variable (X : bq9 S N C n F) {delta : ℝ → ℝ}
noncomputable def bsk : bq9 S N C n X.extension.extended :=
  lJ1 X.observation X.b15 X.amQ X.a6U X.evU
    X.start_le X.evY X.gEu
theorem eTk
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t) :
    ∀ t, 0 ≤ t → X.extension.extended.parameters.delta t = delta t := by
  simpa only [X.extension.a1T] using hdelta
theorem profiles
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (schedule S N C).r j ∧
      F.parameters.kappa t = (schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t)) :
    ∀ j t, t ∈ auk j → 0 ≤ t →
      X.extension.extended.parameters.r t = (schedule S N C).r j ∧
      X.extension.extended.parameters.kappa t = (schedule S N C).kappa j ∧
      X.extension.extended.parameters.h t = S.setup.selector.h
        (delta t * X.extension.extended.parameters.r t) (delta t) := by
  simpa only [X.extension.a1T] using bk3
theorem controls
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (schedule S N C).r j ∧
      F.parameters.kappa t = (schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (schedule S N C).Delta j) :
    dcK (aFf S N C n)
      X.extension.extended X.observation (cnb S N C n) (canonical S N C n) ∧
    cBJ X.extension.extended (abg X.observation)
      (cnb S N C n).bv7 :=
  have a6U : aIo X.extension.extended
      (abg X.observation) :=
    X.a6U.restrict (by
      simpa only [abg] using X.observation.adn)
  pnj S N C n _ _ delta (X.eTk hdelta) (X.profiles bk3)
    j8 X.b15 X.amQ a6U X.start_le X.evY
theorem advance (A : bfZ S) (P : btn.{u})
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (schedule S N C).r j ∧
      F.parameters.kappa t = (schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (schedule S N C).Delta j)
    (hlt : X.observation.H < wO ((aFf S N C n).i + 1)) :
    ∃ Y : bq9 S N C n F,
      X.observation.H < Y.observation.H ∧
      X.observation.H ∈ Y.extension.extended.lG ∧
      X.extension.extended.lG ⊆ Y.extension.extended.lG := by
  obtain ⟨L⟩ := X.evU.lKa X.observation.bMv (X.gEu hlt)
  obtain ⟨guards, _⟩ := X.controls hdelta bk3 j8
  obtain ⟨_geom, _reference, _H, _limit, _horn, _href, _hr, _he, _hC, _hA,
      _htimes, _hlimit, _bridge, branch, O', dcL, hbound, bd8,
      _hfree, afW, _hslab, _hstandard⟩ :=
    A.pnI P (compatible S N C n) X.b15 guards
      X.start_le hlt (X.gEu hlt) L
  have lKo : aIo
      branch.conclusion.extension.extended (abg O') := by
    apply aIo.restrict (F := branch.conclusion.extension.extended)
      (J := abg O')
      (K := branch.conclusion.extension.extended.vO)
    · simpa only [abg] using O'.adn
    · exact branch.conclusion.ipH X.a6U
  obtain ⟨lKp, _hcanonical, _hnoncollapsed⟩ :=
    branch.ipX X.b15 guards O' X.start_le
      ⟨X.start_le.trans_lt dcL, hbound⟩ lKo P.m13
  let Y : bq9 S N C n F := {
    extension := X.extension.trans branch.conclusion.extension
    observation := O'
    b15 := lKp
    amQ := branch.conclusion.amQ
    a6U := branch.conclusion.ipH X.a6U
    evU := wCJ branch.conclusion
    start_le := X.start_le.trans dcL.le
    evY := hbound
    gEu := fun h => (afW h).1 }
  refine ⟨Y, dcL, bd8, ?_⟩
  intro t ht
  exact (branch.conclusion.extension.bXF t
    (X.extension.extended.aiI ht)).2 ht
theorem promote
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (schedule S N C).r j ∧
      F.parameters.kappa t = (schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (schedule S N C).Delta j)
    (fq : X.observation.H = wO ((aFf S N C n).i + 1)) :
    ∃ Y : bq9 S N C (n + 1) F,
      Y.extension = X.extension ∧ X.observation.H ≤ Y.observation.H := by
  obtain ⟨guards, aUG⟩ := X.controls hdelta bk3 j8
  have lKp : apF (aFf S N C (n + 1))
      X.extension.extended X.observation :=
    X.b15.bJk guards.canonical aUG guards.eTs
      guards.gEv guards.fUm guards.gEw
  have hstart : wO (aFf S N C (n + 1)).i = X.observation.H := by
    rw [fq, bv6, bv6]
  have hbound : X.observation.H ≤ wO ((aFf S N C (n + 1)).i + 1) := by
    rw [← hstart]
    exact fk0.monotone (Nat.le_succ _)
  obtain ⟨O', dcL, j6, _hstandard, cW, _hslab⟩ :=
    X.evU.wCK X.observation hbound
  refine ⟨{
    extension := X.extension
    observation := O'
    b15 := lKp.pna O' hstart.le X.amQ
    amQ := X.amQ
    a6U := X.a6U
    evU := X.evU
    start_le := hstart.le.trans dcL
    evY := j6
    gEu := cW }, rfl, dcL⟩
end bq9
end PoincareMT.M51
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem yhR : ff3.{u} := by
  classical
  refine ⟨?_⟩
  intro P S A N C
  refine ⟨⟨?_⟩⟩
  intro p hp F O hstart j6 hdomain L old a6U controls
  let Q := Classical.choice (N.induction p hp)
  let R : bMu p Q := Classical.choice (C.induction p hp)
  change dcK p F O Q R at controls
  obtain ⟨bt1, reference, H, limit, horn, href, hr, he, hC, hA,
      avE, abE, bridge, branch, O', dcL, hbound, bd8,
      hfree, afW, abC, aPF⟩ :=
    A.pnI P hp old controls hstart j6 hdomain L
  have yhS : aIo F F.vO := by
    rw [hdomain]
    simpa only [abg] using a6U
  have yhT := branch.conclusion.ipH yhS
  have lKo : aIo branch.conclusion.extension.extended
      (abg O') :=
    yhT.restrict O'.adn
  obtain ⟨hprefix, ae8, aUG⟩ :=
    branch.ipX old controls O' hstart
      ⟨hstart.trans_lt dcL, hbound⟩ lKo P.m13
  refine ⟨branch.conclusion.extension,
    branch.conclusion.jXf,
    branch.conclusion.gJE.gJF,
    O', dcL, hbound, bd8,
    hfree, afW, O'.adn, hprefix,
    branch.conclusion.admissible, branch.conclusion.amQ,
    aPF, ?_, ae8, aUG, abC⟩
  simpa only [branch.conclusion.extension.a1T] using controls.gEv
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem pMY
    {F : uO.{u}} (G : boH F)
    {T tau a b origin width : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T 0 tau x y)
    (ha : 0 ≤ a) (hab : a < b) (a8a : b ≤ tau) (oT : 0 < width)
    (lB : T - b = origin) {O : Set G.toacL.Point}
    (iJ : O ∈ 𝓝[G.realization.e9.rW ⁻¹'
      Ioc origin (origin + width)] (p.curve b)) :
    ∃ r ∈ Ioo a b, p.curve r ∈ O := by
  have hsub : Ioo a b ⊆ Icc 0 tau := by
    intro r hr
    exact ⟨ha.trans hr.1.le, hr.2.le.trans a8a⟩
  have : NeBot (𝓝[Ioo a b] b) := right_nhdsWithin_Ioo_neBot hab
  have hcont : Tendsto p.curve (𝓝[Ioo a b] b) (𝓝 (p.curve b)) :=
    (p.bqM b ⟨ha.trans hab.le, a8a⟩).mono hsub
  have htend : Tendsto (fun r : ℝ => T - r) (𝓝[Ioo a b] b) (𝓝 origin) := by
    rw [← lB]
    exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have j4 : ∀ᶠ r in 𝓝[Ioo a b] b, T - r < origin + width :=
    htend (Iio_mem_nhds (by linarith : origin < origin + width))
  have avE : ∀ᶠ r in 𝓝[Ioo a b] b,
      p.curve r ∈ G.realization.e9.rW ⁻¹' Ioc origin (origin + width) := by
    filter_upwards [j4, self_mem_nhdsWithin] with r hr ht
    change G.toacL.e9.rW (p.curve r) ∈ Ioc origin (origin + width)
    rw [p.ay6 r (hsub ht)]
    exact ⟨by linarith [ht.2], hr.le⟩
  have w7 := (tendsto_nhdsWithin_iff.mpr ⟨hcont, avE⟩) iJ
  have hmem : ∀ᶠ r in 𝓝[Ioo a b] b, r ∈ Ioo a b := self_mem_nhdsWithin
  obtain ⟨r, hr, a1K⟩ := (hmem.and w7).exists
  exact ⟨r, hr, a1K⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M04
export PoincareMT.aaH (bcl)
end PoincareMT.M04
namespace PoincareMT.Proofs.wI
theorem ylu
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u})
    {F : kW.{u}} {t B r : ℝ} (x : (F.slice t).carrier)
    (ab5 : ai7 F) (hB : 1 ≤ B)
    (baZ : bcJ S ≤ B) (hr : 0 < r) (azm : r ≤ 1 / 200)
    (mo : ¬ auT F t x)
    (hcenter : (F.connection t).aF x ≤ r⁻¹ ^ 2)
    (htime : Icc (t - r ^ 2 / (64 * B)) t ⊆ F.vO)
    (aMu : ∃ top : ℝ, t < top ∧ top ∈ F.vO)
    (ae8 : ∀ s ∈ Icc (t - r ^ 2 / (64 * B)) t,
      ∀ y : (F.slice s).carrier, r⁻¹ ^ 2 ≤ (F.connection s).aF y →
        ajR F s y F.parameters.epsilon S.setup.C)
    (hcap : ∀ s ∈ Ioc (t - r ^ 2 / (64 * B)) t,
      ∀ (hs : s ∈ F.lG) [Nonempty (F.slice s).carrier],
      ∀ i : Fin (F.event s hs).w6,
      ∀ y ∈ ((F.event s hs).caps i).carrier,
        4 * r⁻¹ ^ 2 < (F.connection s).aF y) :
    ∃ e : rJ F (F.slice t) t 1 (Icc (-(r ^ 2 / (64 * B))) 0)
      ((F.metric t).ball x (r / (8 * B))),
      (∀ h y, y ∈ (F.metric t).ball x (r / (8 * B)) → HEq (e.forward 0 h y) y) ∧
      (∀ s hs y, y ∈ (F.metric t).ball x (r / (8 * B)) →
        (F.connection (t + s / 1)).aF (e.forward s hs y) ≤ 4 * r⁻¹ ^ 2) ∧
      (∀ s hs y, y ∈ (F.metric t).ball x (r / (8 * B)) →
        (F.connection (t + s / 1)).iQ (e.forward s hs y) ≤ 52 * r⁻¹ ^ 2) := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  have a1V : 0 < r ^ 2 / (64 * B) := by positivity
  have ht : t ∈ Icc (t - r ^ 2 / (64 * B)) t := ⟨by linarith, le_rfl⟩
  let U := (F.metric t).ball x (r / (8 * B))
  have hU : IsOpen U := M04.bcl _ _ _
  have hxU : x ∈ U := by
    let : Bundle.RiemannianBundle (Qf (𝓡 3) : (F.slice t).carrier → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) x x < ENNReal.ofReal (r / (8 * B))
    simpa only [Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr (by positivity : 0 < r / (8 * B))
  have hscalar : ∀ y ∈ U, (F.connection t).aF y ≤ 2 * r⁻¹ ^ 2 :=
    l1K S F t x baZ hr mo hcenter
      (fun y _ hy => ae8 t ht y hy)
  have cRB : ∀ y ∈ U, ¬ auT F t y := by
    intro y hy hpos
    apply mo
    have l9C := ecu (F.metric t) x (r / (8 * B)) hy
    intro z hz
    exact hpos z (by simpa only [connectedComponent_eq l9C] using hz)
  have tO : 64 * B * r⁻¹ ^ 2 * (r ^ 2 / (64 * B)) ≤ 1 := by
    have heq : 64 * B * r⁻¹ ^ 2 * (r ^ 2 / (64 * B)) = 1 := by
      field_simp [hr.ne', am1.ne']
    exact heq.le
  obtain ⟨e, he, fX5⟩ := pZz P44 S ab5
    a1V.le baZ hr tO htime aMu U hU ⟨x, hxU⟩
    hscalar cRB ae8 hcap
  refine ⟨e, he, fX5, ?_⟩
  intro s hs y hy
  exact ixw P
    (ab5 _ (e.afN (mem_image_of_mem _ hs))) hr azm
    (e.forward s hs y) (fX5 s hs y hy)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M04
export PoincareMT.aaH (bcl)
end PoincareMT.M04
namespace PoincareMT.Proofs.wI
theorem ylw
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u})
    {F : kW.{u}} {O : adG F} (D : bcN F O)
    (ab5 : ai7 F) {B r : ℝ} (hB : 1 ≤ B)
    (baZ : bcJ S ≤ B) (hr : 0 < r) (azm : r ≤ 1 / 200)
    (hcenter : (F.connection D.time).aF D.center ≤ r⁻¹ ^ 2)
    (htime : Icc (D.time - r ^ 2 / (64 * B)) D.time ⊆ F.vO)
    (aMu : ∃ top : ℝ, D.time < top ∧ top ∈ F.vO)
    (ae8 : ∀ t ∈ Icc (D.time - r ^ 2 / (64 * B)) D.time,
      ∀ x : (F.slice t).carrier, r⁻¹ ^ 2 ≤ (F.connection t).aF x →
        ajR F t x F.parameters.epsilon S.setup.C)
    (hcap : ∀ t ∈ Ioc (D.time - r ^ 2 / (64 * B)) D.time,
      ∀ (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
      ∀ i : Fin (F.event t hT).w6,
      ∀ x ∈ ((F.event t hT).caps i).carrier,
        4 * r⁻¹ ^ 2 < (F.connection t).aF x) :
    Nonempty (eWh D (cCw B r)) := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  let duration := r ^ 2 / (64 * B)
  let U := (F.metric D.time).ball D.center (r / (8 * B))
  have a1V : 0 < duration := by dsimp [duration]; positivity
  have bvo : D.time ∈ Icc (D.time - duration) D.time := ⟨by linarith, le_rfl⟩
  have hU : IsOpen U := M04.bcl _ _ _
  have fZc : D.center ∈ U := by
    let : Bundle.RiemannianBundle
        (Qf (𝓡 3) : (F.slice D.time).carrier → Type _) :=
      ⟨(F.metric D.time).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) D.center D.center <
      ENNReal.ofReal (r / (8 * B))
    simpa only [Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr (by positivity : 0 < r / (8 * B))
  have hscalar : ∀ y ∈ U, (F.connection D.time).aF y ≤ 2 * r⁻¹ ^ 2 :=
    l1K S F D.time D.center baZ hr
      D.gKh hcenter (fun y _ hy => ae8 D.time bvo y hy)
  have mo : ∀ y ∈ U, ¬ auT F D.time y := by
    intro y hy hpos
    apply D.gKh
    have l9C := ecu (F.metric D.time)
      D.center (r / (8 * B)) hy
    intro z hz
    exact hpos z (by simpa only [connectedComponent_eq l9C] using hz)
  have tO : 64 * B * r⁻¹ ^ 2 * duration ≤ 1 := by
    dsimp [duration]
    have heq : 64 * B * r⁻¹ ^ 2 * (r ^ 2 / (64 * B)) = 1 := by
      field_simp [hr.ne', am1.ne']
    exact heq.le
  obtain ⟨e, he, fX5⟩ := pZz P44 S ab5
    a1V.le baZ hr tO htime aMu U hU ⟨D.center, fZc⟩
    hscalar mo ae8 hcap
  have hJ : Icc (-(cCw B r) ^ 2) 0 ⊆ Icc (-duration) 0 := by
    apply Icc_subset_Icc_left
    exact neg_le_neg (pNi hB hr)
  have hsource : (F.metric D.time).ball D.center (2 * cCw B r) ⊆ U := by
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (pNj hB hr))
  let restricted := e.restrict hJ ordConnected_Icc hsource
  refine ⟨{
    cylinder := restricted
    based := fun h y hy => he _ y (hsource hy)
    curvature := ?_
  }⟩
  intro s hs y hy
  have aar := e.afN (mem_image_of_mem _ (hJ hs))
  exact (ixw P (ab5 _ aar) hr azm
    (e.forward s (hJ hs) y) (fX5 s (hJ hs) y (hsource hy))).trans
      (pNk hB hr)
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
theorem yna
    (jo : kD.{0})
    (j5 : aaM.{u} n)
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
    (uj : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q : (G.slices (T - tau)).Point => aMx G T 0 tau x q.val)
      (aL4 E tau kB.le q0 Z)) : Z = W := by
  let RZ := E.adZ Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)
  let RW := E.adZ W (Real.sqrt tau) hW (Real.sqrt_pos.mpr kB)
  have g5Z : nU 0 ((Real.sqrt tau) ^ 2) =
      Icc 0 (Real.sqrt tau) := by
    simp only [nU, Real.sqrt_zero,
      Real.sqrt_sq (Real.sqrt_nonneg tau)]
  have hsub : Icc 0 (Real.sqrt tau) ⊆
      nU 0 ((Real.sqrt tau) ^ 2) := by
    rw [g5Z]
  have j6 : RZ.curve (Real.sqrt tau) = RW.curve (Real.sqrt tau) :=
    (iBc E kB q0 hZ).trans
      ((congrArg Subtype.val hpoint).trans (iBc E kB q0 hW).symm)
  have boN := ynb LG E kB q0 hA cek
    hZ hW hcenter hpoint iBb dPQ l9X ijq uj
  have ync : HEq (edw E kB q0 Z hZ)
      (RZ.zP (Real.sqrt tau)) :=
    eqRec_heq (iBc E kB q0 hZ) _
  have ynd : HEq (edw E kB q0 W hW)
      (RW.zP (Real.sqrt tau)) :=
    eqRec_heq (iBc E kB q0 hW) _
  have aev := ync.symm.trans (boN.trans ynd)
  have aap := k6.iiK jo j5 RZ RW
    (Real.sqrt_pos.mpr kB) hsub hsub
    (E.c0O Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB))
    (E.c0O W (Real.sqrt tau) hW (Real.sqrt_pos.mpr kB))
    (fun s hs => E.da5 Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB) s (hsub hs))
    (fun s hs => E.da5 W (Real.sqrt tau) hW (Real.sqrt_pos.mpr kB) s (hsub hs))
    ⟨Real.sqrt_nonneg tau, le_rfl⟩ j6 aev
  apply k6.o0w E hZ hW (Real.sqrt_pos.mpr kB)
  intro s hs
  have hs' : s ∈ Icc 0 (Real.sqrt tau) := g5Z ▸ hs
  exact (k6.cmx E Z hZ (Real.sqrt_pos.mpr kB) hs).symm.trans
    ((aap s hs').1.trans
      (k6.cmx E W hW (Real.sqrt_pos.mpr kB) hs))
end PoincareMT.Proofs.wI
end
section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal intervalIntegral
namespace PoincareMT.nD
theorem w1E {g0 : k5}
    (F : ao0 g0) (P : kD.{0}) :
    ∃ l0 V : ℝ, 0 < l0 ∧ 0 < V ∧ ∀ t ∈ Ico (F.lifetime / 2) F.lifetime,
      ∀ _L : an6 F.flow t t,
      ∀ _D : aKl F.flow t t,
      ∀ _RV : dRc F.flow t t, ∀ p : cZ,
        ∃ Omega : Set cZ, IsOpen Omega ∧
          ENNReal.ofReal V ≤ m7 (F.flow.metric (F.lifetime / 8)) Omega ∧
          ∀ y ∈ Omega, aat F.flow t p y (t - F.lifetime / 8) ≤ l0 := by
  have hL := F.ayl
  have abC : F.lifetime / 2 ∈ Ico 0 F.lifetime := by
    constructor <;> linarith [F.ayl]
  obtain ⟨delta, d, V, hdelta, hd, hV, abp⟩ :=
    w1M F P abC
  obtain ⟨K, hK, kq⟩ := F.bf1 _ abC.1 abC.2
  obtain ⟨C, hC, aNA⟩ := Real.smoothTransition.wYv
  let speed := d * (C / ((F.lifetime / 8) / (2 * Real.sqrt F.lifetime))) * delta
  let A := 2 * F.lifetime * (9 * K) + speed ^ 2 / 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let N := (3 + A) * Real.sqrt F.lifetime
  have hN : 0 ≤ N := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  let l0 := 1 + N / (2 * Real.sqrt (F.lifetime / 8))
  have hl0 : 0 < l0 := by dsimp [l0]; positivity
  refine ⟨l0, V, hl0, hV, ?_⟩
  intro t ht L D RV p
  have h1 : 0 < t - F.lifetime / 4 := by linarith [ht.1, F.ayl]
  have h0 : 0 < t - F.lifetime / 8 := by linarith [ht.1, F.ayl]
  have h10 : t - F.lifetime / 4 < t - F.lifetime / 8 := by linarith [F.ayl]
  have w1N : t - F.lifetime / 4 < t := by linarith [F.ayl]
  have w1O : t - F.lifetime / 8 < t := by linarith [F.ayl]
  obtain ⟨q, _, hq⟩ := RV.idu p _ h1 w1N
  obtain ⟨f, hf0, hsource, eP3⟩ := abp q
  let Omega := f '' Metric.ball 0 delta
  have aoV : IsOpen Omega :=
    f.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball hsource
  have oO : F.lifetime / 8 ∈ Icc 0 (F.lifetime / 2) := by
    constructor <;> linarith [F.ayl]
  refine ⟨Omega, aoV, (eP3 _ oO).2, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 delta) :=
    f.contMDiffOn_toFun.mono hsource
  let beta := ews f (Real.sqrt (t - F.lifetime / 4))
    (Real.sqrt (t - F.lifetime / 8)) z
  have j6 := wUu f (Real.sqrt_lt_sqrt h1.le h10) z
  have hstart : beta (Real.sqrt (t - F.lifetime / 4)) = q := j6.1.trans hf0
  have hact : (∫ s in Real.sqrt (t - F.lifetime / 4)..Real.sqrt (t - F.lifetime / 8),
      Proofs.M09.aM7 F.flow t beta s) ≤ A * Real.sqrt F.lifetime :=
    w1f F P hdelta hd hC hK aNA kq f hf
      (fun u hu => (eP3 u hu).1) ht hz
  obtain ⟨E⟩ := D.euq p
  have ko : Icc (t - t) t ⊆ Ico 0 F.lifetime := by
    intro u hu
    exact ⟨by linarith [hu.1], hu.2.trans_lt ht.2⟩
  have dEF := wSp F.flow P t t
    (by linarith [ht.1, F.ayl]) ko L h1 h10 w1O p q (f z)
    E hq beta (puQ f _ _ hz hf) hstart j6.2 hact
  have afcO : Real.sqrt (t - F.lifetime / 4) ≤ Real.sqrt F.lifetime :=
    Real.sqrt_le_sqrt (by linarith [ht.2, F.ayl])
  have feH : Real.sqrt (F.lifetime / 8) ≤ Real.sqrt (t - F.lifetime / 8) :=
    Real.sqrt_le_sqrt (by linarith [ht.1, F.ayl])
  have hnum : (3 : ℝ) * Real.sqrt (t - F.lifetime / 4) + A * Real.sqrt F.lifetime ≤ N := by
    dsimp [N]
    nlinarith
  calc
    aat F.flow t p (f z) (t - F.lifetime / 8) ≤
        N / (2 * Real.sqrt (t - F.lifetime / 8)) :=
      dEF.trans (div_le_div_of_nonneg_right hnum (by positivity))
    _ ≤ N / (2 * Real.sqrt (F.lifetime / 8)) :=
      div_le_div_of_nonneg_left hN
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith [F.ayl])))
        (mul_le_mul_of_nonneg_left feH (by norm_num))
    _ ≤ l0 := by dsimp [l0]; linarith
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae8C :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae8D :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem wFa
    (P : aqZ.{u})
    {constants : agd} (setup : a76 constants)
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    {nO cbS theta Ki : ℝ} (hr : 0 < nO) (hinner : 0 < cbS)
    (lX : 0 < theta) (a4a : theta < 1) (hKi : 0 < Ki) :
    ∃ R1 increment K : ℝ, cbS < R1 ∧ 2 < R1 ∧ 0 < increment ∧ 0 < K ∧ Ki ≤ K ∧
      ∀ start A eta : ℝ, ∀ {aA4 : ℕ → ℝ},
      ∀ X : ∀ n, dEc.{u}
        setup start nO A eta theta (aA4 n) cbS,
      Tendsto aA4 atTop (𝓝 0) →
      Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0) →
      ∀ c : ℝ, 0 ≤ c → c ≤ theta →
      Tendsto (fun n => (X n).sample.lifetime) atTop (𝓝 c) →
      ∀ R0 T : ℝ, R1 ≤ R0 → 0 < T → T ≤ c →
      cnh X R0 T K → cnh X R0 (T + increment) K := by
  obtain ⟨M0, hM0, oq⟩ :=
    pox standard lX.le a4a
  let M := M0 + 1
  have hM : 0 < M := by dsimp [M]; linarith
  have wFx : 1 ≤ M := by dsimp [M]; linarith
  let K := max Ki (13 * max (2 * M) (Real.exp 4))
  have hK : 0 < K := hKi.trans_le (le_max_left _ _)
  have fgP : 13 * max (2 * M) (Real.exp 4) ≤ K := le_max_right _ _
  obtain ⟨R1, tau, accuracy, compact, poy, hR1, kB, aHs,
    hcompact, lU, bql⟩ :=
    wFy P standard setup.C_pos hinner
      lX a4a hM (r := nO) (cni := K)
  obtain ⟨dh, hdh, ju⟩ := lK5 setup.epsilon_pos hr
  refine ⟨R1, tau / 2, K, poy, hR1, half_pos kB, hK, le_max_left _ _, ?_⟩
  intro start A eta aA4 X cJy jh c hc bBR hlim R0 T lK6 hT hTc agz
  let a := max 0 (T - tau / 2)
  have ha : 0 ≤ a := le_max_left _ _
  have haT : a < T := max_lt hT (sub_lt_self T (half_pos kB))
  have hac : a < c := haT.trans_le hTc
  have flg : a ∈ Icc (0 : ℝ) theta := ⟨ha, hac.le.trans bBR⟩
  have hnext : T + tau / 2 ≤ a + tau := by
    have h := le_max_right (0 : ℝ) (T - tau / 2)
    dsimp only [a]
    linarith
  have iJ := lKX P standard unique agz jh hlim
    hT hK lX a4a hc bBR hcompact aHs
  intro R hR
  have aja : 0 < R := (by linarith : 0 < R1).trans_le (lK6.trans hR)
  obtain ⟨adu, aeY, aqQ, aPB, adh⟩ := bql R (lK6.trans hR)
  let closedBall := {x : E | setup.n5.metric.edist 0 x ≤ ENNReal.ofReal R}
  have hclosed : Qn closedBall :=
    M36.byJ setup.n5 aja.le
  obtain ⟨ae8E, wFz, wFA⟩ :=
    poz standard a4a oq hclosed
  have wFB := lKX P standard unique agz jh hlim
    hT hK lX a4a hc bBR hclosed wFz
  filter_upwards [agz R hR, iJ, wFB,
    cJy.eventually (gt_mem_nhds aPB), cJy.eventually (gt_mem_nhds hdh),
    jh.eventually (gt_mem_nhds aqQ), hlim.eventually (lt_mem_nhds hac)] with
    n hn wFC wFD lKY wFE fUC jNI
  obtain ⟨D⟩ := hn
  have jNM : a ∈ Ico (0 : ℝ) (min (X n).sample.lifetime T) :=
    ⟨ha, lt_min jNI haT⟩
  have haD : a < D.outer.lifetime := jNM.2.trans_le D.iqo
  have hscalar : ∀ y, (D.outer.ordinary.flow.connection a).aF y ≤ M := by
    apply D.outer.toaSi.wFF a
    intro x hx
    have jNJ : x ∈ closedBall := by
      rw [D.outer.toaSi.source_eq, D.chf] at hx
      change setup.n5.metric.edist 0 x < ENNReal.ofReal R at hx
      change setup.n5.metric.edist 0 x ≤ ENNReal.ofReal R
      exact hx.le
    exact (wFA a flg x jNJ _
      (wFD D.outer.toaSi D.ev5
        a jNM haD x jNJ hx)).le
  have aya : ∀ s ∈ Icc (0 : ℝ) a, ∀ y,
      (D.outer.ordinary.flow.connection s).iQ y ≤ K := by
    intro s hs y
    exact D.curvature s ⟨hs.1, hs.2.trans_lt jNM.2⟩ y
  have fI7 : ∀ x ∈ compact,
      ‖aax (fun y => D.outer.toaSi.coefficients (a, y)) x -
        aax (standard.flow.metric a).jd x‖ ≤ accuracy := by
    intro x hx
    apply wFC D.outer.toaSi D.ev5 a jNM haD x hx
    rw [D.outer.toaSi.source_eq, D.chf]
    exact (lU hx).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨cQ, ap3⟩ := ju (X n).data.flow.parameters
    (X n).data.cBO.aaX (X n).data.time (X n).data.gEL.1
    ((X n).data.jNN.trans wFE.le)
  have hq : (X n).data.flow.parameters.h (X n).data.time ^ 2 * (nO⁻¹ ^ 2) ≤ M := by
    apply le_trans _ wFx
    simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow] using ap3
  have iqp : (X n).sample.radius ≤ D.outer.radius := by
    rw [(X n).chf, D.chf]
    exact poy.le.trans (lK6.trans hR)
  have poA := adh (X n).data.flow (X n).data.observation setup
    (X n).data.cBO lKY.le (X n).data.time (X n).data.cuL (X n).data.cap
    (X n).data.iqq (fun _ hs => (X n).data.gEI hs)
    D.outer D.chf (by simpa only [D.fUB] using fUC.le) cQ hq
    (X n).data.cBO.C_eq (X n).data.canonical (X n).data.amQ
    a ha haD hscalar aya fI7
    ((X n).sample.jNO D.outer iqp)
    (X n).sample.pou (X n).sample.cSU
    (X n).sample.cylinder (X n).sample.cSV
  refine ⟨⟨D.outer, D.chf, D.fUB, D.ev5,
    (min_le_min_left _ hnext).trans poA.1, ?_⟩⟩
  intro s hs y
  have hbound := poA.2 s ⟨hs.1, hs.2.trans_le (min_le_min_left _ hnext)⟩ y
  simpa only [max_eq_left fgP] using hbound
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae8L :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae8M :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {constants : agd} {setup : a76 constants}
  {start nO A eta theta cbS : ℝ} {aA4 : ℕ → ℝ}
  {X : ∀ n, dEc.{u} setup start nO A eta theta (aA4 n) cbS}
theorem wFg
    (P : aqZ.{u})
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    {R0 T K c : ℝ} (agz : cnh X R0 T K)
    (jh : Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (X n).sample.lifetime) atTop (𝓝 c))
    (hT : 0 < T) (hK : 0 < K) (lX : 0 < theta) (a4a : theta < 1)
    (hc : 0 ≤ c) (bBR : c ≤ theta) (m : ℕ) {C : Set E} (hC : Qn C)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ n in atTop,
      ∀ D : aSi setup.n5 (X n).data.flow
        (X n).data.time (X n).data.cuL (X n).data.cap,
      D.comparison.map = (X n).sample.comparison.map →
      ∀ t (ht : t ∈ Ico (0 : ℝ) (min (X n).sample.lifetime T)), ∀ htD : t < D.lifetime,
      ∀ x ∈ C, x ∈ D.chart.source →
      ∀ (g : RiemannianMetric 3 E), g = standard.flow.metric t →
      ∀ connection : aO g,
        aYV g connection
          (fun y v => D.cylinder.abL t ⟨ht.1, htD⟩ (D.chart y)
            (mfderiv (𝓡 3) (𝓡 3) D.chart y (v 0))
            (mfderiv (𝓡 3) (𝓡 3) D.chart y (v 1))) m x ≤ epsilon / 2 := by
  obtain ⟨B, hB, hbound⟩ := wFZ standard.flow
    (by simpa only [standard.aNY] using a4a) hC m
  let rho := Real.sqrt (epsilon / (2 * B))
  have jD : 0 < rho := Real.sqrt_pos.mpr (div_pos hepsilon (by positivity))
  have wF0 : B * rho ^ 2 = epsilon / 2 := by
    change B * (Real.sqrt (epsilon / (2 * B))) ^ 2 = epsilon / 2
    rw [Real.sq_sqrt (div_nonneg hepsilon.le (by positivity))]
    field_simp [hB.ne']
  filter_upwards [por P standard unique agz jh hlim
    hT hK lX a4a hc bBR m hC jD] with n hn
  intro D hmap t ht htD x hx hxD g hg connection
  have htime : t ∈ Icc (0 : ℝ) theta :=
    ⟨ht.1, (ht.2.trans_le (min_le_left _ _)).le.trans
      ((X n).sample.cSU.trans (X n).data.iqq)⟩
  have hs : t ∈ Ico (0 : ℝ) D.lifetime := ⟨ht.1, htD⟩
  have hsmooth : Qg ℝ ∞ (fun y => D.coefficients (t, y)) D.chart.source :=
    D.dnu.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨hs, hy⟩)
  have hdiff (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j
        ((fun y => D.coefficients (t, y)) - g.jd) x‖ ≤ rho := by
    rw [hg]
    change ‖iteratedFDeriv ℝ j
      (fun y => D.coefficients (t, y) - (standard.flow.metric t).jd y)
        x‖ ≤ rho
    rw [fun_iteratedFDeriv_sub_apply
      ((hsmooth.contDiffAt (D.chart.open_source.mem_nhds hxD)).of_le
        (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))
      (((standard.flow.metric t).afL x).of_le
        (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))]
    exact (hn D hmap t ht htD x hx hxD j hj).le
  have yJ := (hbound t htime g hg connection D.chart.source D.chart.open_source
    (fun y => D.coefficients (t, y)) hsmooth x hx hxD rho jD.le hdiff).trans_eq wF0
  have yA := D.ordinary.poL D.cC9_subset
    D.bre t hs hxD g connection m
  rw [← yA]
  exact yJ
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem ewI {u : ℝ} (hu : u < 1) (q : aZ)
    (p : n6) (a b d : Fin 3) :
    akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d =
      (-2 / (‖p.1‖ ^ 2 + 4)) *
        (inner ℝ (oK a).1 (oK d).1 *
            inner ℝ p.1 (oK b).1 +
          inner ℝ (oK a).1 (oK b).1 *
            inner ℝ p.1 (oK d).1 -
          inner ℝ (oK b).1 (oK d).1 *
            inner ℝ p.1 (oK a).1) := by
  unfold akc
  rw [pyO hu]
  simp_rw [w5n]
  have ht : 1 - u ≠ 0 := by linarith
  have hp : ‖p.1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [Matrix.diagonal, oK,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] <;>
    field_simp <;> ring
theorem pyM {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) (v : n6) (a b d : Fin 3) :
    fderiv ℝ (fun p : n6 =>
      akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d)
      (0, s) v = (-1 / 2 : ℝ) *
        (inner ℝ (oK a).1 (oK d).1 *
            inner ℝ v.1 (oK b).1 +
          inner ℝ (oK a).1 (oK b).1 *
            inner ℝ v.1 (oK d).1 -
          inner ℝ (oK b).1 (oK d).1 *
            inner ℝ v.1 (oK a).1) := by
  let ev (i : Fin 3) : n6 →L[ℝ] ℝ :=
    (innerSL ℝ (oK i).1).comp
      (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ)
  let L : n6 →L[ℝ] ℝ :=
    (inner ℝ (oK a).1 (oK d).1) • ev b +
    (inner ℝ (oK a).1 (oK b).1) • ev d -
    (inner ℝ (oK b).1 (oK d).1) • ev a
  have hfun : (fun p : n6 =>
      akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d) =
      fun p => (-2 / (‖p.1‖ ^ 2 + 4)) * L p := by
    funext p
    rw [ewI hu]
    simp [L, ev, real_inner_comm]
  have hf : DifferentiableAt ℝ
      (fun p : n6 => -2 / (‖p.1‖ ^ 2 + 4)) (0, s) := by
    have hn : Qj ℝ ∞ (fun p : n6 => ‖p.1‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp contDiff_fst
    have hff : Qj ℝ ∞
        (fun p : n6 => -2 / (‖p.1‖ ^ 2 + 4)) :=
      contDiff_const.div (hn.add contDiff_const) (fun p => ne_of_gt (by positivity))
    exact hff.differentiable (by simp) (0, s)
  have hd := hf.hasFDerivAt.mul L.hasFDerivAt
  rw [hfun]
  convert! congrArg (fun A : n6 →L[ℝ] ℝ => A v) hd.fderiv using 1
  norm_num [L, ev, real_inner_comm]
theorem bqS {u : ℝ} (hu : u < 1)
    (q : aZ) (a b d : Fin 3) :
    Qj ℝ ∞ (fun p : n6 =>
      akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d) := by
  simp_rw [ewI hu]
  have hn : Qj ℝ ∞ (fun p : n6 => ‖p.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  apply ContDiff.mul
  · exact contDiff_const.div (hn.add contDiff_const) (fun p => ne_of_gt (by positivity))
  · have he (i : Fin 3) : Qj ℝ ∞ (fun p : n6 =>
        inner ℝ p.1 (oK i).1) :=
      contDiff_fst.inner ℝ contDiff_const
    exact ((contDiff_const.mul (he b)).add (contDiff_const.mul (he d))).sub
      (contDiff_const.mul (he a))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN
noncomputable def ak1 (q : aZ)
    (p : Qa ℝ (Fin 3)) : e8 :=
  ((chartAt (Qa ℝ (Fin 2)) q).symm (wP p).1,
    (wP p).2)
private theorem pyP (q : aZ)
    (p : Qa ℝ (Fin 2)) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt (Qa ℝ (Fin 2)) q).symm p := by
  have hp : p ∈ (chartAt (Qa ℝ (Fin 2)) q).target := by
    rw [bVK]
    trivial
  exact (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) p hp).contMDiffAt
    ((chartAt (Qa ℝ (Fin 2)) q).open_target.mem_nhds hp)
theorem chE (q : aZ) :
    Qk (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (ak1 q) := by
  intro p
  have hfst : ContMDiffAt (𝓡 3) (𝓡 2) ∞
      (fun p : Qa ℝ (Fin 3) => (wP p).1) p :=
    (contDiff_fst.comp wP.contDiff).contDiffAt.contMDiffAt
  have hsnd : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : Qa ℝ (Fin 3) => (wP p).2) p :=
    (contDiff_snd.comp wP.contDiff).contDiffAt.contMDiffAt
  exact ((pyP q _).comp p hfst).prodMk hsnd
theorem fWf (q : aZ) :
    Qk 𝓘(ℝ, n6) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : n6 =>
        ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)) := by
  have h := (chE q).comp wP.symm.contDiff.contMDiff
  simpa only [ak1, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h
theorem dEI (q : aZ)
    (p v : Qa ℝ (Fin 3)) :
    mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ak1 q) p v =
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm
        (wP p).1 (wP v).1,
        (wP v).2) := by
  let L := (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ).comp
    wP.toContinuousLinearMap
  let A := (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ).comp
    wP.toContinuousLinearMap
  have hL : MDifferentiableAt (𝓡 3) (𝓡 2) L p :=
    (L.contDiff (n := ∞)).contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) A p :=
    (A.contDiff (n := ∞)).contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have hc := (pyP q (L p)).mdifferentiableAt (by simp)
  have hprod := mfderiv_prodMk (hc.comp p hL) hA
  have hcomp := mfderiv_comp p hc hL
  rw [mfderiv_eq_fderiv, L.hasFDerivAt.fderiv] at hcomp
  have heq := congrArg (fun D => D v) hprod
  rw [hcomp, mfderiv_eq_fderiv, A.hasFDerivAt.fderiv] at heq
  exact heq
theorem fWg (q : aZ)
    (p : Qa ℝ (Fin 3)) :
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ak1 q) p).IsInvertible := by
  have hp : (wP p).1 ∈ (extChartAt (𝓡 2) q).target := by
    simp [bVK]
  have hi : (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm
      (wP p).1).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm hp
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  obtain ⟨e, he⟩ := hi
  refine ⟨wP.trans
    (e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)), ?_⟩
  ext v
  change (e (wP v).1, (wP v).2) = _
  refine Eq.trans ?_ (dEI q p v).symm
  exact Prod.ext (congrArg (fun L => L (wP v).1) he) rfl
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w5x {J I : Set ℝ} {a Q : ℝ} (hQ : 0 < Q)
    (htime : ∀ s ∈ I, a + s / Q ∈ J) :
    Topology.IsEmbedding (fun s : I => (⟨a + s.val / Q, htime s.val s.property⟩ : J)) := by
  apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
  exact (bLZ Q hQ a).symm.toHomeomorph.isEmbedding.comp
    Topology.IsEmbedding.subtypeVal
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN
theorem w5X (u : ℝ)
    (p v w : Qa ℝ (Fin 3)) :
    bJw u p v w =
      (1 - u) * bJw 0 p v w +
        u * ((wP v).2 * (wP w).2) := by
  rw [dEJ, dEJ]
  ring
private theorem w5Y (v w : Qa ℝ (Fin 3)) :
    Qj ℝ ∞ (fun p => bJw 0 p v w) := by
  have hn : Qj ℝ ∞ (fun p : Qa ℝ (Fin 3) =>
      ‖(wP p).1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.comp wP.contDiff)
  have hf : Qj ℝ ∞ (fun p : Qa ℝ (Fin 3) =>
      32 * (1 - (0 : ℝ)) / (‖(wP p).1‖ ^ 2 + 4) ^ 2) :=
    contDiff_const.div ((hn.add contDiff_const).pow 2) (fun _ => ne_of_gt (by positivity))
  exact (hf.mul contDiff_const).add contDiff_const
theorem pyW (r : ℕ) (p v w : Qa ℝ (Fin 3)) :
    Qo (fun u : ℝ => iteratedFDeriv ℝ r
      (fun y => bJw u y v w) p) := by
  let f : Qa ℝ (Fin 3) → ℝ := fun y => bJw 0 y v w
  let a : Qa ℝ (Fin 3) → ℝ :=
    fun _ => (wP v).2 * (wP w).2
  have hr : (r : ℕ∞ω) ≤ ∞ := by norm_cast; exact le_top
  have hf : Qe ℝ r f p := (w5Y v w).contDiffAt.of_le hr
  have ha : Qe ℝ r a p := contDiffAt_const
  have hj (u : ℝ) : iteratedFDeriv ℝ r
      (fun y => bJw u y v w) p =
      (1 - u) • iteratedFDeriv ℝ r f p + u • iteratedFDeriv ℝ r a p := by
    have heq : (fun y => bJw u y v w) = (1 - u) • f + u • a :=
      funext (fun y => w5X u y v w)
    rw [heq]
    have hsum := iteratedFDeriv_add_apply (f := (1 - u) • f) (g := u • a)
      (hf.const_smul (1 - u)) (ha.const_smul u)
    exact hsum.trans (congrArg₂ (· + ·) (iteratedFDeriv_const_smul_apply hf)
      (iteratedFDeriv_const_smul_apply ha))
  simp_rw [hj]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation:max "E" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "G" n:max => E n →L[ℝ] E n →L[ℝ] ℝ
private noncomputable def lSh {n : ℕ} (u : E n)
    (z : (G n × (E n →L[ℝ] G n)) × E n) : E n :=
  z.1.1.inverse (asL z.1.2 u z.2)
private theorem pzf {n : ℕ}
    (A : G n) (B : E n →L[ℝ] G n) (u v : E n) (hA : A.IsInvertible) :
    Qe ℝ ∞ (lSh u) ((A, B), v) := by
  have hf : Qj ℝ ∞ (fun C : G n => C.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).contDiff
  have hf' : Qj ℝ ∞ (fun C : E n →L[ℝ] G n => C.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n →L[ℝ] ℝ)).contDiff
  have hK : Qj ℝ ∞ (fun z : (G n × (E n →L[ℝ] G n)) × E n =>
      asL z.1.2 u z.2) := by
    unfold asL
    fun_prop
  have hI := hA.contDiffAt_map_inverse (n := ∞) |>.comp ((A, B), v)
    (show ContDiffAt ℝ ∞ (fun z : (G n × (E n →L[ℝ] G n)) × E n => z.1.1)
      ((A, B), v) by fun_prop)
  exact hI.clm_apply hK.contDiffAt
theorem pzg {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g)
    (x u : E n) {Y : E n → E n} (hY : Qe ℝ ∞ Y x) :
    Qe ℝ ∞ (fun y => D.aeZ u (Y y) y) x := by
  have hA : (g.jd x).IsInvertible := by
    convert! g.akx x
  have h := (pzf _ _ u (Y x) hA).comp x
    (((g.afL x).prodMk
      ((g.afL x).fderiv_right (by simp))).prodMk hY)
  convert h using 1
  funext y
  exact D.bbL y u (Y y)
theorem pzh {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p u : E n) (r : ℕ)
    {gGy : ℕ → E n → E n} {Y : E n → E n}
    (hY : Qe ℝ ∞ Y p) (hYs : ∀ k, Qe ℝ ∞ (gGy k) (adQ k))
    (nQ : ∀ m ≤ r + 1, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p)))
    (w6O : ∀ m ≤ r, Tendsto (fun k => iteratedFDeriv ℝ m (gGy k) (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m Y p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => (aiq k).aeZ u (gGy k y) y) (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun y => D.aeZ u (Y y) y) p)) := by
  let jet (g' : RiemannianMetric n (E n)) (Z : E n → E n) (y : E n) :=
    ((g'.jd y, fderiv ℝ g'.jd y), Z y)
  have hs (g' : RiemannianMetric n (E n)) (Z : E n → E n) (y : E n)
      (hZ : Qe ℝ ∞ Z y) : Qe ℝ ∞ (jet g' Z) y :=
    ((g'.afL y).prodMk
      ((g'.afL y).fderiv_right (by simp))).prodMk hZ
  have aaV (g' : RiemannianMetric n (E n)) (Z : E n → E n) (y : E n) :
      Qe ℝ ∞ (lSh u) (jet g' Z y) := by
    apply pzf
    convert! g'.akx y
  have hderiv (m : ℕ) (hm : m ≤ r) :
      Tendsto (fun k => iteratedFDeriv ℝ m (fderiv ℝ (aa1 k).jd)
        (adQ k)) atTop (𝓝 (iteratedFDeriv ℝ m (fderiv ℝ g.jd) p)) := by
    let C := continuousMultilinearCurryRightEquiv' ℝ m (E n) (G n)
    have heq (f : E n → G n) (y : E n) :
        iteratedFDeriv ℝ m (fderiv ℝ f) y = C (iteratedFDeriv ℝ (m + 1) f y) := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      exact (C.apply_symm_apply _).symm
    simp_rw [heq]
    exact (C.continuous.tendsto _).comp (nQ (m + 1) (by omega))
  have aqI (m : ℕ) (hm : m ≤ r) := itv m
    (g.afL p)
    ((g.afL p).fderiv_right (by simp))
    (Eventually.of_forall fun k => (aa1 k).afL (adQ k))
    (Eventually.of_forall fun k =>
      ((aa1 k).afL (adQ k)).fderiv_right (by simp))
    (nQ m (by omega)) (hderiv m hm)
  have hall (m : ℕ) (hm : m ≤ r) := itv m
    ((g.afL p).prodMk
      ((g.afL p).fderiv_right (by simp))) hY
    (Eventually.of_forall fun k => ((aa1 k).afL (adQ k)).prodMk
      (((aa1 k).afL (adQ k)).fderiv_right (by simp)))
    (Eventually.of_forall hYs) (aqI m hm) (w6O m hm)
  have h := jQQ r (hs g Y p hY)
    (fun k => hs (aa1 k) (gGy k) (adQ k) (hYs k)) (aaV g Y p)
    (fun k => aaV (aa1 k) (gGy k) (adQ k)) hall
  have heq (g' : RiemannianMetric n (E n)) (D' : aO g') (Z : E n → E n) :
      lSh u ∘ jet g' Z = fun y => D'.aeZ u (Z y) y :=
    funext fun y => (D'.bbL y u (Z y)).symm
  rw [heq g D Y] at h
  exact h.congr' (Eventually.of_forall fun k => congrArg
    (fun f => iteratedFDeriv ℝ r f (adQ k)) (heq (aa1 k) (aiq k) (gGy k)))
theorem itX {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x u v w : E n) :
    Qe ℝ ∞ (fun y => D.curvature y u v w) x := by
  simp_rw [D.bZJ]
  have hd (a b c : E n) :=
    ((D.bZO x a b).fderiv_right
      (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).clm_apply
      (contDiffAt_const (c := c))
  have hc (a b c : E n) := pzg D x a
    (D.bZO x b c)
  exact ((hd v w u).add (hc u v w)).sub ((hd u w v).add (hc v u w))
theorem w6P {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p u v w : E n) (r : ℕ)
    (nQ : ∀ m ≤ r + 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (aiq k).curvature y u v w) (adQ k))
      atTop (𝓝 (iteratedFDeriv ℝ r (fun y => D.curvature y u v w) p)) := by
  have hc (a b : E n) (m : ℕ) (hm : m ≤ r + 1) :=
    pzi aiq D adQ p a b m
      (fun l hl => nQ l (by omega))
  have hd (a b c : E n) := lQ8 r c
    (D.bZO p a b)
    (Eventually.of_forall fun k => (aiq k).bZO (adQ k) a b)
    (hc a b (r + 1) le_rfl)
  have hn (a b c : E n) := pzh aiq D adQ p a r
    (D.bZO p b c)
    (fun k => (aiq k).bZO (adQ k) b c)
    (fun m hm => nQ m (by omega)) (fun m hm => hc b c m (by omega))
  have heq (g' : RiemannianMetric n (E n)) (D' : aO g') (y : E n) :
      iteratedFDeriv ℝ r (fun z => D'.curvature z u v w) y =
      (iteratedFDeriv ℝ r (fun z => fderiv ℝ (D'.aeZ v w) z u) y +
        iteratedFDeriv ℝ r (fun z => D'.aeZ u
          (D'.aeZ v w z) z) y) -
      (iteratedFDeriv ℝ r (fun z => fderiv ℝ (D'.aeZ u w) z v) y +
        iteratedFDeriv ℝ r (fun z => D'.aeZ v
          (D'.aeZ u w z) z) y) := by
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    have hds (a b c : E n) :=
      ((D'.bZO y a b).fderiv_right
        (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).clm_apply
        (contDiffAt_const (c := c))
    have hns (a b c : E n) := pzg D' y a
      (D'.bZO y b c)
    simp_rw [D'.bZJ]
    rw [fun_iteratedFDeriv_sub_apply (((hds v w u).add (hns u v w)).of_le hr)
      (((hds u w v).add (hns v u w)).of_le hr),
      fun_iteratedFDeriv_add_apply ((hds v w u).of_le hr) ((hns u v w).of_le hr),
      fun_iteratedFDeriv_add_apply ((hds u w v).of_le hr) ((hns v u w).of_le hr)]
  simp_rw [heq]
  exact ((hd v w u).add (hn u v w)).sub ((hd u w v).add (hn v u w))
theorem itW {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x u v w z : E n) :
    Qe ℝ ∞ (fun y => D.jW y u v w z) x :=
  ((g.afL x).clm_apply
    (itX D x u v z)).clm_apply contDiffAt_const
theorem jRl {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p u v w z : E n) (r : ℕ)
    (nQ : ∀ m ≤ r + 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => (aiq k).jW y u v w z) (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun y => D.jW y u v w z) p)) := by
  let dQ : G n × E n → ℝ := fun a => a.1 a.2 w
  have aaV : ContDiff ℝ ∞ dQ := by fun_prop
  have aqI (m : ℕ) (hm : m ≤ r) := itv m
    (g.afL p) (itX D p u v z)
    (Eventually.of_forall fun k => (aa1 k).afL (adQ k))
    (Eventually.of_forall fun k => itX (aiq k) (adQ k) u v z)
    (nQ m (by omega))
    (w6P aiq D adQ p u v z m
      (fun l hl => nQ l (by omega)))
  exact jQQ r
    ((g.afL p).prodMk (itX D p u v z))
    (fun k => ((aa1 k).afL (adQ k)).prodMk
      (itX (aiq k) (adQ k) u v z))
    aaV.contDiffAt (fun _ => aaV.contDiffAt) aqI
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Filter
open scoped Manifold ContDiff Bundle Topology Matrix.Norms.Elementwise
namespace PoincareMT.lN
local notation:max "E" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "G" n:max => E n →L[ℝ] E n →L[ℝ] ℝ
private theorem w6J {n : ℕ} (g : RiemannianMetric n (E n))
    (x : E n) (b : Module.Basis (Fin n) ℝ (E n)) :
    (Matrix.of (fun i j => g.inner x (b i) (b j))).det ≠ 0 := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : E n → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change (Matrix.gram ℝ (show Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)
    from b)).det ≠ 0
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
private theorem lSe {n : ℕ}
    (g : RiemannianMetric n (E n)) (x : E n)
    (b : Module.Basis (Fin n) ℝ (E n)) (i j : Fin n) :
    Qe ℝ ∞ (fun A : G n => (Matrix.of (fun a c => A (b a) (b c)))⁻¹ i j)
      (g.jd x) := by
  have acN : Qj ℝ ∞ (fun A : G n => fun a c => A (b a) (b c)) := by
    apply contDiff_pi.mpr
    intro a
    apply contDiff_pi.mpr
    intro c
    fun_prop
  have h := (anS.fRs
    (fun a c => g.inner x (b a) (b c)) (w6J g x b)).comp
      (g.jd x) acN.contDiffAt
  exact contDiffAt_pi.mp (contDiffAt_pi.mp h i) j
theorem fmr {n : ℕ} (g : RiemannianMetric n (E n))
    (x : E n) (b : Module.Basis (Fin n) ℝ (E n)) (i j : Fin n) :
    Qe ℝ ∞
      (fun y => (Matrix.of (fun a c => g.inner y (b a) (b c)))⁻¹ i j) x :=
  (lSe g x b i j).comp x (g.afL x)
theorem lR8 {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (adQ : ℕ → E n) (p : E n) (b : Module.Basis (Fin n) ℝ (E n))
    (i j : Fin n) (r : ℕ)
    (nQ : ∀ m ≤ r, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => (Matrix.of (fun a c => (aa1 k).inner y (b a) (b c)))⁻¹ i j) (adQ k))
      atTop (𝓝 (iteratedFDeriv ℝ r
        (fun y => (Matrix.of (fun a c => g.inner y (b a) (b c)))⁻¹ i j) p)) :=
  jQQ r (g.afL p)
    (fun k => (aa1 k).afL (adQ k))
    (lSe g p b i j)
    (fun k => lSe (aa1 k) (adQ k) b i j) nQ
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
theorem lSi {J : Set ℝ} (F : bY 3 cZ J)
    {t : ℝ} (ht : t ∈ J) :
    ame (F.metric t) (metric F t) (ase ht).symm 1 := by
  intro x u v
  simpa only [one_mul] using amg F ht x u v
theorem dde (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J) :
    aI5 (F.metric t) (metric F t) (ase ht).symm 1 :=
  P.bkE cZ (slice J t).carrier _ _ _ 1 zero_lt_one
    (lSi F ht)
theorem scalar_eq (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) :
    (aNe F).scalar ⟨t, (ase ht).symm x⟩ =
      (F.connection t).aF x := by
  exact (dde P F ht).scalar_eq (F.connection t) (connection F t) x |>.trans
    (div_one _)
theorem w5K (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) :
    (aNe F).aPX ⟨t, (ase ht).symm x⟩ =
      (F.connection t).iQ x := by
  exact (dde P F ht).bEU (F.connection t) (connection F t) x |>.trans
    (div_one _)
theorem fbh (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J) :
    mC ((aNe F).metric t) ↔ mC (F.metric t) :=
  (dde P F ht).fbh
theorem edist_eq (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x y : cZ) :
    ((aNe F).metric t).edist
      ((ase ht).symm x) ((ase ht).symm y) =
        (F.metric t).edist x y := by
  change (metric F t).edist ((ase ht).symm x)
    ((ase ht).symm y) = (F.metric t).edist x y
  simpa only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] using
    (dde P F ht).edist_eq x y
theorem b4V (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (U : Set cZ) :
    m7 ((aNe F).metric t) ((ase ht).symm '' U) =
      m7 (F.metric t) U := by
  change m7 (metric F t) ((ase ht).symm '' U) = _
  have h := (dde P F ht).b4V U
  exact h.trans ((congrArg (fun r : ℝ =>
    ENNReal.ofReal r * m7 (F.metric t) U) (Real.one_rpow _)).trans
      (by rw [ENNReal.ofReal_one, one_mul]))
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
noncomputable def lTt (c : ℝ) (hc : 0 < c) :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      amy amy ∞ where
  toFun z := (z.1, c * z.2)
  invFun z := (z.1, z.2 / c)
  left_inv z := by ext <;> simp [hc.ne']
  right_inv z := by
    apply Prod.ext
    · rfl
    · exact mul_div_cancel₀ z.2 hc.ne'
  contMDiff_toFun := contMDiff_fst.prodMk
    (((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk
    (((contDiff_id.div_const c).contMDiff).comp contMDiff_snd)
end PoincareMT.lN
namespace PoincareMT.ah5
noncomputable def dqm {length : ℝ} {x : cZ}
    (N : ah5 length x) (c l : ℝ) (hc : 0 < c) (hl : 0 < l)
    (hcl : c * l ≤ length) : ah5 l x := by
  let M := N.restrict (mul_pos hc hl) hcl
  let e := lN.lTt c hc
  have hmap : MapsTo e (univ ×ˢ Ioo (-l) l) (univ ×ˢ Ioo (-(c * l)) (c * l)) := by
    intro z hz
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -(c * l) < c * z.2
      simpa only [mul_neg] using mul_lt_mul_of_pos_left hz.2.1 hc
    · exact mul_lt_mul_of_pos_left hz.2.2 hc
  have hinv : MapsTo e.symm (univ ×ˢ Ioo (-(c * l)) (c * l))
      (univ ×ˢ Ioo (-l) l) := by
    intro z hz
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -l < z.2 / c
      exact (lt_div_iff₀ hc).mpr (by nlinarith only [hz.2.1])
    · change z.2 / c < l
      exact (div_lt_iff₀ hc).mpr (by nlinarith only [hz.2.2])
  refine {
    length_pos := hl
    carrier := M.carrier
    rO := M.rO
    coordinate := M.coordinate ∘ e
    inverse := e.symm ∘ M.inverse
    baW := ?_
    aZ1 := ?_
    aZ2 := ?_
    inverse_domain := ?_
    av5 := M.av5.comp e.contMDiff.contMDiffOn hmap
    yF := e.symm.contMDiff.comp_contMDiffOn M.yF
    brd := ?_
  }
  · apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact M.baW ▸ mem_image_of_mem M.coordinate (hmap hz)
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := M.baW.symm ▸ hy
      refine ⟨e.symm z, hinv hz, ?_⟩
      simp only [Function.comp_apply, e.apply_symm_apply]
  · intro z hz
    simp only [Function.comp_apply, M.aZ1 (hmap hz), e.symm_apply_apply]
  · intro y hy
    simp only [Function.comp_apply, e.apply_symm_apply, M.aZ2 hy]
  · intro y hy
    exact (hinv ⟨mem_univ _, M.inverse_domain y hy⟩).2
  · obtain ⟨q, hq⟩ := M.brd
    refine ⟨q, ?_⟩
    change M.coordinate (q, c * 0) = x
    simpa only [mul_zero] using hq
theorem xdp {length : ℝ} {x : cZ}
    (N : ah5 length x) (c l : ℝ) (hc : 0 < c) (hl : 0 < l)
    (hcl : c * l ≤ length) :
    (N.dqm c l hc hl hcl).carrier =
      N.carrier ∩ N.inverse ⁻¹' (univ ×ˢ Ioo (-(c * l)) (c * l)) := rfl
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nJ
theorem xaO
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M] [ConnectedSpace M]
    {g : RiemannianMetric 3 M} (N : nJ g) {y : M} (hy : y ∈ N.core) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ ∃ r a b : ℝ,
      0 < r ∧ r < a ∧ a < b ∧ ∃ z ∈ N.carrier,
        1 < a ^ 2 * N.connection.aF z ∧
        ∀ w ∈ V, z ∈ g.ball w r ∧ closure (g.ball w b) ⊆ N.carrier := by
  let : EMetricSpace M := g.toEMetricSpace
  obtain ⟨a, B, hra, haB, adr, z, hz, mD⟩ :=
    N.xbC hy
  have hr0 := N.aOC y hy
  obtain ⟨r, pAK, ium⟩ := exists_between hra
  obtain ⟨b, hab, hbB⟩ := exists_between haB
  have hr : 0 < r := hr0.trans pAK
  have hb : 0 < b := (hr.trans ium).trans hab
  let d := min (r - N.ajj y) (B - b) / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.mpr pAK) (sub_pos.mpr hbB))
  have hdr : d + N.ajj y < r := by
    have h := min_le_left (r - N.ajj y) (B - b)
    dsimp only [d]
    linarith
  have hdb : d + b < B := by
    have h := min_le_right (r - N.ajj y) (B - b)
    dsimp only [d]
    linarith
  let V := g.ball y d
  have hV : IsOpen V := by
    change IsOpen {w : M | edist y w < ENNReal.ofReal d}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hyV : y ∈ V := by
    change edist y y < ENNReal.ofReal d
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr hd
  refine ⟨V, hV, hyV, r, a, b, hr, ium, hab, z,
    N.aZP y hy (subset_closure hz), mD, ?_⟩
  intro w hw
  have hyw : edist y w < ENNReal.ofReal d := hw
  have hyz : edist y z < ENNReal.ofReal (N.ajj y) := hz
  constructor
  · change edist w z < ENNReal.ofReal r
    calc
      edist w z ≤ edist w y + edist y z := edist_triangle w y z
      _ < ENNReal.ofReal d + ENNReal.ofReal (N.ajj y) := by
        exact ENNReal.add_lt_add (by simpa only [edist_comm] using hyw) hyz
      _ = ENNReal.ofReal (d + N.ajj y) :=
        (ENNReal.ofReal_add hd.le hr0.le).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hdr.le
  · have hclosed : closure (g.ball w b) ⊆ {p : M | edist w p ≤ ENNReal.ofReal b} :=
      closure_minimal (fun p hp => (show edist w p < ENNReal.ofReal b from hp).le)
        (isClosed_le (continuous_const.edist continuous_id) continuous_const)
    intro p hp
    apply adr
    apply subset_closure
    change edist y p < ENNReal.ofReal B
    calc
      edist y p ≤ edist y w + edist w p := edist_triangle y w p
      _ ≤ edist y w + ENNReal.ofReal b :=
        add_le_add le_rfl (show edist w p ≤ ENNReal.ofReal b from hclosed hp)
      _ < ENNReal.ofReal d + ENNReal.ofReal b :=
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hyw
      _ = ENNReal.ofReal (d + b) := (ENNReal.ofReal_add hd.le hb.le).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hdb.le
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "E2" => EuclideanSpace ℝ (Fin 2)
private theorem pAz {f : ℝ → ℝ}
    (hf : ∀ t ≤ 0, Ql f 0 (Iic 0) t) {t : ℝ} (ht : t ≤ 0) :
    f t = f 0 := by
  have hd (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) :
      HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) (Iic 0) s :=
    hasFDerivWithinAt_iff_hasDerivWithinAt.mpr (hf s hs)
  have h := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd (fun _ _ => norm_zero.le) (show (0 : ℝ) ∈ Iic 0 by norm_num) ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
theorem xbH
    (g : ℝ → RiemannianMetric 2 E2) (D : ∀ t, aO (g t))
    (aeV : ∀ t ≤ 0, aC7 (g t) (D t))
    (heq : ∀ t ≤ 0, ∀ x u v : E2,
      Ql (fun s => (g s).inner x u v)
        (-2 * (D t).e4 x u v) (Iic 0) t)
    (t : ℝ) (ht : t ≤ 0) (x u v : E2) :
    (g t).inner x u v = (g 0).inner x u v - 2 * t * (D 0).e4 x u v := by
  classical
  let e : E2 := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by simp [e]
  let a (s : ℝ) := (g s).inner 0 e e
  have ha (s : ℝ) : 0 < a s := (g s).pos 0 e he
  have hratio (y p q : E2) (s : ℝ) (hs : s ≤ 0) :
      Ql (fun z => (g z).inner y p q / a z) 0 (Iic 0) s := by
    obtain ⟨c, _hc, hsec⟩ := aeV s hs
    have hf := heq s hs y p q
    have hA := heq s hs 0 e e
    rw [pAA (D s) y c (hsec y)] at hf
    rw [pAA (D s) 0 c (hsec 0)] at hA
    have hquot := hf.div hA (ha s).ne'
    dsimp only [a]
    convert! hquot using 1
    ring
  have jg (s : ℝ) (hs : s ≤ 0) (y p q : E2) :
      (g s).inner y p q = (a s / a 0) * (g 0).inner y p q := by
    have h := pAz (hratio y p q) hs
    have mD := (div_eq_div_iff (ha s).ne' (ha 0).ne').mp h
    rw [div_mul_eq_mul_div, eq_div_iff (ha 0).ne']
    simpa only [mul_comm] using mD
  have asQ (s : ℝ) (hs : s ≤ 0) (y p q : E2) :
      (D s).e4 y p q = (D 0).e4 y p q := by
    have hhom : ame (g 0) (g s) (Diffeomorph.refl (𝓡 2) E2 ∞)
        (a s / a 0) := by
      intro z b c
      rw [Diffeomorph.coe_refl, mfderiv_id]
      exact jg s hs z b c
    have h := M13.cGE (g 0) (g s) (Diffeomorph.refl (𝓡 2) E2 ∞)
      (a s / a 0) (div_pos (ha s) (ha 0)) hhom (D 0) (D s) y p q
    rw [Diffeomorph.coe_refl, mfderiv_id] at h
    exact h
  have hzero (s : ℝ) (hs : s ≤ 0) :
      Ql (fun z => (g z).inner x u v + 2 * z * (D 0).e4 x u v)
        0 (Iic 0) s := by
    have hf := heq s hs x u v
    rw [asQ s hs] at hf
    have hlin := (((hasDerivAt_id s).const_mul 2).mul_const
      ((D 0).e4 x u v)).hasDerivWithinAt (s := Iic 0)
    convert! hf.add hlin using 1
    ring
  have h := pAz hzero ht
  simp only [mul_zero, zero_mul, add_zero] at h
  linarith only [h]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
open M04
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w3y
    {J : Set ℝ} (F : bY 3 V J) {t : ℝ} (ht : t ∈ J) {x : V}
    {p : V × V} (hp : p ∈ a7S 3) {f : V → ℝ}
    (hf : Qe ℝ ∞ f x)
    (hpos : ∀ᶠ y in 𝓝 x, ∀ a b : V,
      0 ≤ (F.connection t).jW y a b a b + f y * aj1 (F.metric t) y a b)
    (aag : (F.connection t).jW x p.1 p.2 p.1 p.2 +
      f x * aj1 (F.metric t) x p.1 p.2 = 0) :
    ∃ v : ℝ, Ql (fun s => (F.connection s).oH x p.1 p.2) v J t ∧
      -(F.connection t).laplacian f x +
        (F.connection t).oH x p.1 p.2 *
          ((F.connection t).aF x -
            2 * (F.connection t).oH x p.1 p.2) ≤ v := by
  let D := F.connection t
  let g := F.metric t
  let R := D.jW x p.1 p.2 p.1 p.2
  let H := aj1 g x p.1 p.2
  let m := D.oH x p.1 p.2
  let L := D.agS D.wX x ![p.1, p.2, p.1, p.2]
  let Q := D.aMV x p.1 p.2 p.1 p.2
  let Vg := -2 * D.e4 x p.1 p.1 * g.inner x p.2 p.2 -
    2 * g.inner x p.1 p.1 * D.e4 x p.2 p.2 +
    4 * D.e4 x p.1 p.2 * g.inner x p.1 p.2
  let v := (L + Q) / H - R * Vg / H ^ 2
  have hH : 0 < H := jQZ g x hp
  have hR : R = m * H := (div_mul_cancel₀ R hH.ne').symm
  have hfm : f x = -m := by
    apply (mul_right_inj' hH.ne').mp
    change R + f x * H = 0 at aag
    rw [hR] at aag
    nlinarith only [aag]
  refine ⟨v, ib9 F t ht x p.1 p.2 hH, ?_⟩
  have ab7 : 0 ≤ L + D.laplacian f x * H :=
    w3O D hf hpos p.1 p.2 aag
  have hshift : ∀ a b : V,
      0 ≤ D.jW x a b a b + (-m) * aj1 g x a b := by
    intro a b
    simpa only [hfm] using hpos.self_of_nhds a b
  have a2z : m * (D.aF x - 2 * m) * H ≤ Q - m * Vg := by
    have h := icc D x (-m) hshift
      p.1 p.2 (by rw [← hfm]; exact aag)
    change -(-m) * (D.aF x + 2 * (-m)) * H ≤ Q + (-m) * Vg at h
    convert! h using 1 <;> ring
  have aev : v * H = L + Q - m * Vg := by
    dsimp only [v]
    rw [hR]
    field_simp [hH.ne']
  apply (mul_le_mul_iff_left₀ hH).mp
  change (-D.laplacian f x + m * (D.aF x - 2 * m)) * H ≤ v * H
  nlinarith only [ab7, a2z, aev]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.agj
theorem w3m
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀)
    (hfloor : ∀ T ∈ Ico 0 E.flow.base.lifetime,
      ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 T, ∀ x : cZ,
        B ≤ (E.flow.connection t).aF x)
    (aBT : ∀ x : cZ,
      Tendsto (fun t => (E.flow.connection t).aF x) (𝓝[<] 1) atTop)
    (hbound : ∃ A H : ℝ, 0 < A ∧ 0 < H ∧
      ∀ t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
        H ≤ (E.flow.connection t).aF x →
        (E.flow.connection t).laplacian (E.flow.connection t).aF x +
          2 * (E.flow.connection t).z6 x ≤
            A * ((E.flow.connection t).aF x) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
      c / (1 - t) ≤ (E.flow.connection t).aF x := by
  obtain ⟨A, H, hA, hH, anG⟩ := hbound
  have htime {t : ℝ} (ht : t ∈ Ico 0 1) : t ∈ Ico 0 E.flow.base.lifetime := by
    simpa only [E.aNY] using ht
  have hpos (x : cZ) (t : ℝ) (ht : t ∈ Ico 0 1) :
      0 < (E.flow.connection t).aF x := by
    obtain ⟨B, hB, hBt⟩ := hfloor t (htime ht)
    exact hB.trans_le (hBt t ⟨ht.1, le_rfl⟩ x)
  obtain ⟨τ, hτ, e8J, hfinal⟩ := w2P hA hH hpos
    (fun x t ht => (P.ay4 3 cZ _ E.flow.base.flow
      t (htime ht) x).mono (fun _ hs => htime hs))
    (fun x t ht => anG t (htime ht) x) aBT
  have w3n : 1 - τ ∈ Ico 0 E.flow.base.lifetime := by
    apply htime
    constructor <;> linarith
  obtain ⟨B, hB, aBW⟩ := hfloor (1 - τ) w3n
  obtain ⟨c, hc, apU⟩ := w2Q hA hB hτ
    (fun x t ht => aBW t ht x) hfinal
  refine ⟨c, hc, ?_⟩
  intro t ht x
  exact apU x t (by simpa only [E.aNY] using ht)
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single 2 1
theorem b2l (g : RiemannianMetric 3 cZ) :
    Qj ℝ ∞ (ai8 g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  exact (((g.afL (r • e2)).comp r
    (contDiffAt_id.smul contDiffAt_const)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
theorem dEG (g : RiemannianMetric 3 cZ) :
    Qj ℝ ∞ (aEZ g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  exact (((g.afL (r • e2)).comp r
    (contDiffAt_id.smul contDiffAt_const)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
noncomputable def acJ
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, Real.sqrt (ai8 g s)
private theorem jRT (g : RiemannianMetric 3 cZ) :
    Qo (fun r => Real.sqrt (ai8 g r)) :=
  (b2l g).continuous.sqrt
theorem bGj (g : RiemannianMetric 3 cZ) (r : ℝ) :
    HasDerivAt (acJ g) (Real.sqrt (ai8 g r)) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((jRT g).intervalIntegrable 0 r)
    (jRT g).aestronglyMeasurable.stronglyMeasurableAtFilter
    (jRT g).continuousAt
theorem aRr (g : RiemannianMetric 3 cZ) :
    StrictMono (acJ g) :=
  strictMono_of_hasDerivAt_pos (bGj g)
    (fun r => Real.sqrt_pos.mpr (az8 g r))
theorem aXq (g : RiemannianMetric 3 cZ) :
    acJ g 0 = 0 := by simp [acJ]
theorem xey
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 ≤ r) :
    g.pathELength (fun s : ℝ => s • e2) 0 r =
      ENNReal.ofReal (acJ g r) := by
  rw [g.aUb]
  have hd (s : ℝ) :
      mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) (fun t : ℝ => t • e2) s 1 = e2 := by
    rw [mfderiv_eq_fderiv]
    have hh : HasDerivAt (fun t : ℝ => t • e2) e2 s := by
      simpa using (hasDerivAt_id s).smul_const e2
    rw [hh.hasFDerivAt.fderiv]
    exact one_smul ℝ e2
  simp_rw [hd]
  change (∫⁻ s in Icc 0 r, ENNReal.ofReal (Real.sqrt (ai8 g s))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((jRT g).continuousOn.integrableOn_Icc)
    (ae_of_all _ (fun s => Real.sqrt_nonneg _))]
  congr 1
  rw [acJ, intervalIntegral.integral_of_le hr,
    integral_Icc_eq_integral_Ioc]
theorem lTd
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 ≤ r) :
    g.edist 0 (r • e2) ≤ ENNReal.ofReal (acJ g r) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [← xey g hr]
  have hsm : Qk (𝓘(ℝ, ℝ)) (𝓡 3) 1 (fun s : ℝ => s • e2) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  exact Manifold.riemannianEDist_le_pathELength hsm.contMDiffOn (by simp) rfl hr
theorem pxO
    (g : RiemannianMetric 3 cZ) (hcomplete : mC g) (R : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ R < acJ g r := by
  by_contra! hbound
  have hR : 0 ≤ R := by simpa only [aXq] using hbound 0 le_rfl
  have hcompact := Proofs.M09.bri g hcomplete 0 (R + 1)
  obtain ⟨B, am1, hB⟩ := hcompact.isBounded.exists_pos_norm_le
  have hmem : (B + 1) • e2 ∈ g.ball 0 (R + 1) := by
    change g.edist 0 ((B + 1) • e2) < ENNReal.ofReal (R + 1)
    apply (lTd g (by linarith : 0 ≤ B + 1)).trans_lt
    apply ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < R + 1) |>.mpr
    linarith [hbound (B + 1) (by linarith : 0 ≤ B + 1)]
  have hh := hB ((B + 1) • e2) (subset_closure hmem)
  have hnorm : ‖(B + 1) • e2‖ = B + 1 := by
    simp [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ B + 1)]
  rw [hnorm] at hh
  linarith
theorem lRI
    (g : RiemannianMetric 3 cZ) (hcomplete : mC g)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ r : ℝ, 0 ≤ r ∧ acJ g r = s := by
  obtain ⟨R, hR, hRs⟩ := pxO g hcomplete s
  have hc : Qo (acJ g) :=
    continuous_iff_continuousAt.mpr (fun r => (bGj g r).continuousAt)
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc hR hc.continuousOn
    (show s ∈ Icc (acJ g 0) (acJ g R) from
      ⟨by simpa only [aXq] using hs, hRs.le⟩)
  exact ⟨r, hr.1, heq⟩
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem sJx {m : ℕ}
    {O K : Set (Qa ℝ (Fin m))} (hO : IsOpen O) (hK : Qn K) (hKO : K ⊆ O)
    {F : Qa ℝ (Fin m) → ℝ} (hF : Qg ℝ 1 F O) :
    ∃ (G : Qa ℝ (Fin m) → ℝ) (C : ℝ), Qj ℝ 1 G ∧ 0 < C ∧
      (∀ y, ‖fderiv ℝ G y‖ ≤ C) ∧ ∀ y ∈ K, G =ᶠ[𝓝 y] F := by
  obtain ⟨δ, χ, hδ, _, hχ, hχc, _, awy, hχO⟩ :=
    Poincare.Analysis.Sobolev.Euclidean.gmA hK hO hKO
  let G : Qa ℝ (Fin m) → ℝ := fun y => χ y * F y
  have hG : Qj ℝ 1 G := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ O
    · exact ((hχ.of_le (by simp)).contDiffAt).mul (hF.contDiffAt (hO.mem_nhds hy))
    · have hyt : y ∉ tsupport χ := fun ht => hy (hχO ht)
      have he : G =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hyt] with z hz
        simp only [G, image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hGc : HasCompactSupport G := hχc.mul_right
  have kK8 : HasCompactSupport (fderiv ℝ G) := hGc.fderiv (𝕜 := ℝ)
  obtain ⟨B, hB⟩ := kK8.isCompact.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨G, max B 0 + 1, hG, by positivity, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport (fderiv ℝ G)
    · exact (hB y hy).trans (by linarith [le_max_left B 0])
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      positivity
  · intro y hy
    filter_upwards [Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ K hy)]
      with z hz
    simp only [G, awy z (Metric.thickening_subset_cthickening δ K hz), one_mul]
theorem kK9 {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {W : Fin 2 → Plane → Qa ℝ (Fin m)} {a : Plane} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hu : MemLp u 4 (volume.restrict (Metric.ball a R)))
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (Metric.ball a R)))
    (hw : ∀ i b, aaK i (fun x => W i x b) (fun x => u x b)
      (Metric.ball a R))
    {O K : Set (Qa ℝ (Fin m))} (hO : IsOpen O) (hK : Qn K) (hKO : K ⊆ O)
    (hmap : MapsTo u (Metric.closedBall a R) K)
    {F : Qa ℝ (Fin m) → ℝ} (hF : Qg ℝ 1 F O) (i : Fin 2) :
    aaK i (fun x => fderiv ℝ F (u x) (W i x))
      (fun x => F (u x)) (Metric.ball a r) := by
  obtain ⟨G, C, hG, hC, hDG, he⟩ := sJx hO hK hKO hF
  have afR (y : Qa ℝ (Fin m)) : ‖fderiv ℝ G y‖ ≤ C * (1 + ‖y‖ ^ 2) :=
    (hDG y).trans (by nlinarith [mul_nonneg hC.le (sq_nonneg ‖y‖)])
  have hcomp := gmB hr hrR hu hW hw hG hC afR i
  have hsub : Metric.ball a r ⊆ Metric.closedBall a R :=
    (Metric.ball_subset_ball hrR.le).trans Metric.ball_subset_closedBall
  apply gmC hcomp
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (he (u x) (hmap (hsub hx))).self_of_nhds.symm
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [(he (u x) (hmap (hsub hx))).fderiv_eq]
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
theorem nUn
    (g : RiemannianMetric n M) {d : ℕ} (e : M → EuclideanSpace ℝ (Fin d))
    (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e) (hei : IsClosedEmbedding e)
    (yA : aKE (n := n) e)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (ha : Tendsto alpha atTop (𝓝 1)) (har : ∀ j, 1 ≤ alpha j ∧ alpha j ≤ 2)
    (heq : ∀ j, dxD g (alpha j) (f j))
    (center : ℕ → aZ) (scale : ℕ → ℝ)
    (hs : ∀ j, 0 < scale j ∧ scale j ≤ 1)
    (zQ : ∀ j z, agl g
      (fun y => f j ((chartAt aW (center j)).symm (scale j • y))) z ≤ 1 / 2) :
    let v := fun j z => f j ((chartAt aW (center j)).symm (scale j • z))
    ∃ (v0 : C(aW, M)) (k : ℕ → ℕ),
      ContMDiff (𝓡 2) (𝓡 n) 1 v0 ∧ StrictMono k ∧
      Tendsto (fun j => (⟨v (k j),
        ((hf (k j)).comp ((aTh (center (k j))).comp
          (contDiff_id.const_smul (scale (k j))).contMDiff)).continuous⟩ : C(aW, M)))
        atTop (𝓝 v0) ∧
      TendstoLocallyUniformly (fun j => e ∘ v (k j)) (e ∘ v0) atTop ∧
      TendstoLocallyUniformly (fun j => fderiv ℝ (e ∘ v (k j)))
        (fderiv ℝ (e ∘ v0)) atTop := by
  let v := fun j z => f j ((chartAt aW (center j)).symm (scale j • z))
  have hv (j : ℕ) : ContMDiff (𝓡 2) (𝓡 n) ∞ (v j) :=
    (hf j).comp ((aTh (center j)).comp
      (contDiff_id.const_smul (scale j)).contMDiff)
  obtain ⟨w, k0, C, hk0, -, oR, hlim, -⟩ :=
    sNt g e he hei v hv zQ
  have bVS : Equicontinuous (fun j z =>
      (e (v (k0 j) z), fderiv ℝ (e ∘ v (k0 j)) z)) :=
    sNv g e he yA (alpha ∘ k0) (f ∘ k0)
      (fun j => hf (k0 j)) (ha.comp hk0.tendsto_atTop) (fun j => har (k0 j))
      (fun j => heq (k0 j)) (center ∘ k0) (scale ∘ k0) (fun j => hs (k0 j))
      w C.coe_nonneg hlim (fun j z => oR (k0 j) z)
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuous.continuousOn
  have hbound (z : aW) : ∃ B : ℝ, ∀ j,
      ‖((e ∘ v (k0 j)) z, fderiv ℝ (e ∘ v (k0 j)) z)‖ ≤ B := by
    refine ⟨max A C, ?_⟩
    intro j
    exact max_le_max (hA (v (k0 j) z) (mem_univ _)) (oR (k0 j) z)
  obtain ⟨v0, k1, hv0, hk1, bOj, ae5, hderiv⟩ := sM2 e he hei yA
    (fun j => v (k0 j)) (fun j => hv (k0 j)) bVS hbound
  exact ⟨v0, k0 ∘ k1, hv0, hk0.comp hk1, bOj, ae5, hderiv⟩
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qc Plane S] [Qd (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem s96
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices)
    (R : T.decomposition.regions) (i : Bool)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {z : Plane} (hzq : (chartAt Plane (T.chart R : S)).symm z = q.1)
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (htip : q.1 = (T.caps p).akN i)
    (wD : ∀ s, (T.caps p).akN i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akN i ∉ (T.bands a.1 a.2).faces.carrier)
    (hind : ¬ LinearIndependent ℝ
      (![chartAt Plane (T.chart R : S) ((T.caps p).akO false) - z,
        chartAt Plane (T.chart R : S) ((T.caps p).akO true) - z] : Fin 2 → Plane)) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  have lC (j : Bool) : (T.chart (T.region p (i, j)) : S) = (T.chart R : S) := by
    rw [wD (i, j) (((T.caps p).cPc i (i, j)).mpr rfl)]
  have hp : chartAt Plane (T.chart R : S) ((T.caps p).akN i) = z := by
    rw [← htip, ← hzq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  have hcap := (T.caps p).s8h g i
    (T.chart R : S) lC (by simpa only [hp] using hind)
    (fun s => (T.refinement.subdivision (.inl (p, s))).a9W)
  have heq (s : Bool × Bool) : T.refinement.mesh (.inl (p, s)) =
      (vE.single (afS (T.caps p).iO)
        (afS (T.caps p).iO).ind).ac7
          (T.refinement.subdivision (.inl (p, s))).a9W :=
    (T.refinement.subdivision (.inl (p, s))).bxF
  have hc : (∑ s : Bool × Bool, afF g ((T.caps p).coordinates s)
      (T.refinement.mesh (.inl (p, s))) q.1) = Real.pi := by
    rw [htip]
    simp_rw [heq]
    rw [Fintype.sum_prod_type]
    exact hcap
  have hnh := T.jln p R
    ⟨(i, true), ((T.caps p).cPc i (i, true)).mpr rfl⟩
    wD sW (T.refined.cYP R ⟨z, hz, hzq.trans htip⟩)
  have hint : q.1 ∈ interior ((⋃ s, ((T.caps p).face s).carrier) ∪
      (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support) := by
    rw [htip]
    exact mem_interior_iff_mem_nhds.mpr hnh
  rw [T.jlo g p R hint, hc,
    T.s7g g p R i q hzq hz htip wD sW hind]
  ring
theorem s97
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices)
    (R : T.decomposition.regions) (i : Bool)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {z : Plane} (hzq : (chartAt Plane (T.chart R : S)).symm z = q.1)
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (htip : q.1 = (T.caps p).akO i)
    (wD : ∀ s, (T.caps p).akO i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akO i ∉ (T.bands a.1 a.2).faces.carrier)
    (hind : ¬ LinearIndependent ℝ
      (![chartAt Plane (T.chart R : S) ((T.caps p).akN false) - z,
        chartAt Plane (T.chart R : S) ((T.caps p).akN true) - z] : Fin 2 → Plane)) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  have lC (j : Bool) : (T.chart (T.region p (j, i)) : S) = (T.chart R : S) := by
    rw [wD (j, i) (((T.caps p).cPd i (j, i)).mpr rfl)]
  have hp : chartAt Plane (T.chart R : S) ((T.caps p).akO i) = z := by
    rw [← htip, ← hzq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  have hcap := (T.caps p).s8i g i
    (T.chart R : S) lC (by simpa only [hp] using hind)
    (fun s => (T.refinement.subdivision (.inl (p, s))).a9W)
  have heq (s : Bool × Bool) : T.refinement.mesh (.inl (p, s)) =
      (vE.single (afS (T.caps p).iO)
        (afS (T.caps p).iO).ind).ac7
          (T.refinement.subdivision (.inl (p, s))).a9W :=
    (T.refinement.subdivision (.inl (p, s))).bxF
  have hc : (∑ s : Bool × Bool, afF g ((T.caps p).coordinates s)
      (T.refinement.mesh (.inl (p, s))) q.1) = Real.pi := by
    rw [htip]
    simp_rw [heq]
    rw [Fintype.sum_prod_type]
    exact hcap
  have hnh := T.jln p R
    ⟨(true, i), ((T.caps p).cPd i (true, i)).mpr rfl⟩
    wD sW (T.refined.cYP R ⟨z, hz, hzq.trans htip⟩)
  have hint : q.1 ∈ interior ((⋃ s, ((T.caps p).face s).carrier) ∪
      (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support) := by
    rw [htip]
    exact mem_interior_iff_mem_nhds.mpr hnh
  rw [T.jlo g p R hint, hc,
    T.s7h g p R i q hzq hz htip wD sW hind]
  ring
end PoincareMT.Topology.Surface.awe
end
end
