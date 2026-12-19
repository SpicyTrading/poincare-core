/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Algebra
import PoincareCore.Part385
import PoincareCore.Part386
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => TendstoUniformlyOn
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => ContDiff
local notation:max "Qn" => BorelSpace
local notation:max "Qo" => Continuous
local notation:max "Qp" => ContDiffAt
local notation:max "Qq" => ContinuousOn
local notation:max "Qr" => NormedSpace
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => ContinuousAt
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => MeasurableSet
local notation:max "Qw" => HasFDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
open amO atB ak2
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {E : Type*} [Qj E] [Qr ℝ E]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1200000 in
theorem uv5 (D : aO g)
    {f : E → M} {S : Set E} (hf : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) 1 f S)
    (p : M) (e : ℂ ≃L[ℝ] E) (a : E)
    (gE : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (DE : aO gE)
    {R : ℝ} (hR : 0 < R) (Q : ℂ → Fin n → ℂ)
    {c : ℝ → M} {label : ℝ → ℝ} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c)
    (hcv : ∀ s, jV (n := n) c s ≠ 0) (agN : ContDiff ℝ 1 label)
    (hmono : Monotone label ∨ Antitone label)
    (htrace : ∀ t : ℝ, f (a + e (t : ℂ)) = c (label t)) :
    let q := chartAt (EuclideanSpace ℝ (Fin n)) p
    let P := fun z => a + e z
    let H := q ∘ f ∘ P
    let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
    let V := fun z => bdK (gE.jd (H z)) (Q z)
    let kappa := fun s => (g.cV (c s) (jV (n := n) c s))⁻¹ •
      adf D c
        (fun y => (g.cV (c y) (jV (n := n) c y))⁻¹ •
          jV (n := n) c y) s
    MapsTo P K S → MapsTo (f ∘ P) K q.source → ContDiffOn ℝ 1 H K →
      (∀ z ∈ K, gE.jd =ᶠ[𝓝 (H z)] g.c7 q.symm) →
      (∀ z ∈ K, aEQ H R z = Q z) → ContinuousOn V K →
      (∀ z ∈ K, gE.inner (H z) (V z).1 (V z).1 = 1) →
      ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 1 (fun s : ℝ => (V (s : ℂ)).1) t ∧
        gE.inner (H (t : ℂ))
          (deriv (fun s : ℝ => (V (s : ℂ)).1) t +
            ajw DE (H (t : ℂ))
              (fderivWithin ℝ H K (t : ℂ) 1) (V (t : ℂ)).1) (V (t : ℂ)).2 =
          g.inner (f (P (t : ℂ))) (kappa (label t))
            (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f S (P (t : ℂ)) (e I)) := by
  let q := chartAt (EuclideanSpace ℝ (Fin n)) p
  let P := fun z => a + e z
  let H := q ∘ f ∘ P
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  let V := fun z => bdK (gE.jd (H z)) (Q z)
  let cc := q ∘ c
  let T := fun s => (Real.sqrt (gE.inner (cc s) (deriv cc s) (deriv cc s)))⁻¹ • deriv cc s
  let kc := fun s => (Real.sqrt (gE.inner (cc s) (deriv cc s) (deriv cc s)))⁻¹ •
    (deriv T s + ajw DE (cc s) (deriv cc s) (T s))
  let kappa := fun s => (g.cV (c s) (jV (n := n) c s))⁻¹ •
    adf D c
      (fun y => (g.cV (c y) (jV (n := n) c y))⁻¹ •
        jV (n := n) c y) s
  change MapsTo P K S → MapsTo (f ∘ P) K q.source → ContDiffOn ℝ 1 H K → _
  intro hP hsource hH d7 awQ hV hunit
  have hK0 : (0 : ℂ) ∈ K := ⟨mem_closedBall_self hR.le, by simp⟩
  have eMk : c (label 0) ∈ q.source := by
    rw [← htrace 0]
    exact hsource hK0
  obtain ⟨hJ, hJ0, hcc, uv6⟩ := jv6 hc p eMk (hcv (label 0))
  have xg (z : ℂ) (hz : z ∈ K) : aEQ H R z = z ^ (0 : ℕ) • Q z := by
    simpa only [pow_zero, one_smul] using awQ z hz
  have aak : ∀ᶠ t : ℝ in 𝓝 0, H (t : ℂ) = cc (label t) :=
    Filter.Eventually.of_forall (fun t => congrArg q (htrace t))
  have hlocal := omi DE hR (show Even 0 from ⟨0, rfl⟩)
    hH xg hV hunit ((hcc.contDiffAt (hJ.mem_nhds hJ0)).of_le
      (WithTop.coe_le_coe.mpr le_top)) uv6 agN hmono aak
  have iJ : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ < R :=
    continuous_ofReal.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hR))
  filter_upwards [hlocal, iJ] with t ht bxE
  have hKt : (t : ℂ) ∈ K := ⟨mem_closedBall_zero_iff.mpr bxE.le, by simp⟩
  have hsrc : f (P (t : ℂ)) ∈ q.source := hsource hKt
  have hvalue : H (t : ℂ) = cc (label t) := congrArg q (htrace t)
  have uv7 : c (label t) ∈ q.source := by rw [← htrace t]; exact hsrc
  have cr9 : ∀ᶠ y in 𝓝 (H (t : ℂ)), ∀ u v : EuclideanSpace ℝ (Fin n),
      gE.inner y u v = g.inner (q.symm y)
        (mfderiv (𝓡 n) (𝓡 n) q.symm y u) (mfderiv (𝓡 n) (𝓡 n) q.symm y v) := by
    filter_upwards [d7 (t : ℂ) hKt] with y hy u v
    change gE.jd y u v = _
    rw [hy]
    rfl
  have uv8 : ∀ᶠ y in 𝓝 (cc (label t)), ∀ u v : EuclideanSpace ℝ (Fin n),
      gE.inner y u v = g.inner (q.symm y)
        (mfderiv (𝓡 n) (𝓡 n) q.symm y u) (mfderiv (𝓡 n) (𝓡 n) q.symm y v) := by
    rw [← hvalue]
    exact cr9
  have aeF := omm D DE p hc hcv uv7 uv8
  have k2V : (mfderiv (𝓡 n) (𝓡 n) q.symm (H (t : ℂ)) (kc (label t)) :
      EuclideanSpace ℝ (Fin n)) = kappa (label t) := by
    change (kappa (label t) : EuclideanSpace ℝ (Fin n)) =
      mfderiv (𝓡 n) (𝓡 n) q.symm (cc (label t)) (kc (label t)) at aeF
    exact (congrArg (fun y => (mfderiv (𝓡 n) (𝓡 n) q.symm y (kc (label t)) :
      EuclideanSpace ℝ (Fin n))) hvalue).trans aeF.symm
  let L := fderivWithin ℝ H K (t : ℂ)
  let N := mfderivWithin 𝓘(ℝ, E) (𝓡 n) f S (P (t : ℂ)) (e I)
  have hchain : L I = mfderiv (𝓡 n) (𝓡 n) q (f (P (t : ℂ))) N := by
    exact congrArg (fun A => A I) (oBg p e a
      ((hf _ (hP hKt)).mdifferentiableWithinAt one_ne_zero)
      ((bsY hR).2.2.1 _ hKt) hP hsrc)
  have k2W : (mfderiv (𝓡 n) (𝓡 n) q.symm (H (t : ℂ)) (L I) :
      EuclideanSpace ℝ (Fin n)) = N := by
    rw [hchain]
    exact congrArg (fun A : TangentSpace (𝓡 n) (f (P (t : ℂ))) →L[ℝ]
      TangentSpace (𝓡 n) (f (P (t : ℂ))) => A N)
      ((mdifferentiable_chart (I := 𝓡 n) p).symm_comp_deriv hsrc)
  have hpair := cr9.self_of_nhds (kc (label t)) (L I)
  have hinv : q.symm (H (t : ℂ)) = f (P (t : ℂ)) := q.left_inv hsrc
  rw [hinv] at hpair
  have aT8 : gE.inner (H (t : ℂ)) (kc (label t)) (L I) =
      g.inner (f (P (t : ℂ))) (kappa (label t)) N := by
    exact hpair.trans (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin n) =>
      g.inner (f (P (t : ℂ))) u v) k2V k2W)
  exact ⟨ht.1, ht.2.trans aT8⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem uvp : UniqueDiffOn ℝ S := by
  have hc : Convex ℝ S := (convex_Icc (0 : ℝ) 1).linear_preimage
    (EuclideanSpace.projₗ (1 : Fin 2))
  have hWS : aHP ⊆ S := fun _ hp => ⟨hp.1.le, hp.2.le⟩
  apply uniqueDiffOn_convex hc
  refine ⟨g8 0 (1 / 2), ?_⟩
  apply (interior_maximal hWS bWt)
  constructor <;> norm_num [g8]
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
omit [Qg (𝓡 n) ∞ M] in
theorem oAM {f : aW → M}
    (hf : Qh (𝓡 2) (𝓡 n) 1 f S) {p : aW} (hp : p ∈ pJ) :
    mfderivWithin (𝓡 2) (𝓡 n) f pJ p =
      mfderivWithin (𝓡 2) (𝓡 n) f S p :=
  mfderivWithin_subset (fun _ h => h.2.2)
    (k6P p hp).uniqueMDiffWithinAt
    ((hf p hp.2.2).mdifferentiableWithinAt one_ne_zero)
omit [Qg (𝓡 n) ∞ M] in
theorem uvq {f : aW → M}
    (hf : Qh (𝓡 2) (𝓡 n) 1 f S) (T : aW) (hT : T 1 = 0)
    (p8 : ∀ p, f (T + p) = f p) {p : aW} (hp : p ∈ S) :
    mfderivWithin (𝓡 2) (𝓡 n) f S (T + p) = mfderivWithin (𝓡 2) (𝓡 n) f S p := by
  have hmap : MapsTo (fun p : aW => T + p) S S := by
    intro q hq
    change (T + q) 1 ∈ Icc (0 : ℝ) 1
    simpa only [PiLp.add_apply, hT, zero_add] using (show q 1 ∈ Icc (0 : ℝ) 1 from hq)
  have hP : Qw (fun q : aW => T + q) (ContinuousLinearMap.id ℝ aW) p :=
    (hasFDerivAt_id p).const_add T
  have hPd : MDifferentiableWithinAt (𝓡 2) (𝓡 2) (fun q : aW => T + q) S p :=
    hP.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hUD := uvp p hp
  have hder := mfderivWithin_comp p ((hf _ (hmap hp)).mdifferentiableWithinAt one_ne_zero)
    hPd hmap hUD.uniqueMDiffWithinAt
  have h8o : mfderivWithin (𝓡 2) (𝓡 2) (fun q : aW => T + q) S p =
      ContinuousLinearMap.id ℝ aW := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hP.hasFDerivWithinAt.fderivWithin hUD
  have uvr : mfderivWithin (𝓡 2) (𝓡 n) (f ∘ fun q : aW => T + q) S p =
      mfderivWithin (𝓡 2) (𝓡 n) f S p :=
    mfderivWithin_congr_of_mem (fun q _ => p8 q) hp
  have hall := hder.symm.trans uvr
  erw [h8o] at hall
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L => L v) hall
theorem oA8 (A : agw g c0 c1)
    (hA : Qh (𝓡 2) (𝓡 n) 1 A.map S) {p : aW} (hp : p ∈ S) :
    ∃ q ∈ pJ, A.map q = A.map p ∧
      mfderivWithin (𝓡 2) (𝓡 n) A.map pJ q =
        mfderivWithin (𝓡 2) (𝓡 n) A.map S p := by
  obtain ⟨k, q, hq, -, -, hpoint⟩ := oA9 p hp
  have hfun := jv5 A.periodic k
  have hder := uvq hA (g8 (k • c9) 0)
    rfl hfun hp
  have hvalue := hfun p
  rw [hpoint] at hder hvalue
  exact ⟨q, hq, hvalue, (oAM hA hq).trans hder⟩
theorem h8p (A : agw g c0 c1)
    (hA : Qh (𝓡 2) (𝓡 n) 1 A.map S)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p)) :
    ∀ p ∈ S, Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map S p) := by
  intro p hp
  obtain ⟨q, hq, -, hd⟩ := oA8 A hA hp
  simpa +instances only [hd] using! hinj q hq
theorem laC (A : agw g c0 c1) (r : ℝ)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map ay3)
    (abP : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0) :
    ∀ p ∈ S, let d := mfderivWithin (𝓡 2) (𝓡 n) A.map S p
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      r * g.inner (A.map p) (d (b 0)) (d (b 0)) =
          r⁻¹ * g.inner (A.map p) (d (b 1)) (d (b 1)) ∧
        g.inner (A.map p) (d (b 0)) (d (b 1)) = 0 := by
  have hclosed := oAL A r
    (hA.mono (fun _ hp => hp.2.2)) hAi abP
  intro p hp
  obtain ⟨q, hq, hvalue, hd⟩ := oA8 A hA hp
  have d7 (v w : aW) :
      g.inner (A.map q) (mfderivWithin (𝓡 2) (𝓡 n) A.map S p v)
        (mfderivWithin (𝓡 2) (𝓡 n) A.map S p w) =
      g.inner (A.map p) (mfderivWithin (𝓡 2) (𝓡 n) A.map S p v)
        (mfderivWithin (𝓡 2) (𝓡 n) A.map S p w) :=
    congrArg (fun y : M => g.inner y (mfderivWithin (𝓡 2) (𝓡 n) A.map S p v)
      (mfderivWithin (𝓡 2) (𝓡 n) A.map S p w)) hvalue
  have acN (i j : Fin 2) : cHF g A.map q i j =
      g.inner (A.map p)
        (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
    simpa +instances only [cHF, hd] using!
      d7 (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)
  simpa only [acN] using hclosed q hq
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
theorem laG {e R t h : ℝ} (heR : 2 * e < R)
    (ht : t ∈ Icc (-e) e) (hh : h ∈ Icc (0 : ℝ) e) :
    ‖(t : ℂ) + (h : ℂ) * I‖ < R := by
  have ht' : |t| ≤ e := abs_le.mpr ht
  have hn := norm_add_le (t : ℂ) ((h : ℂ) * I)
  simp only [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one, abs_of_nonneg hh.1] at hn
  linarith [hh.2]
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
namespace PoincareMT.M64
open Proofs.lT
def cZ3 (lo hi : ℝ) : Set aW :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ c9 ∧ lo ≤ p 1 ∧ p 1 ≤ hi}
theorem uvW (lo hi : ℝ) :
    bl5.symm ⁻¹' cZ3 lo hi =
      Icc ((0 : ℝ), lo) (c9, hi) := by
  ext q
  change (0 ≤ q.1 ∧ q.1 ≤ c9 ∧ lo ≤ q.2 ∧ q.2 ≤ hi) ↔
    (0 ≤ q.1 ∧ lo ≤ q.2) ∧ q.1 ≤ c9 ∧ q.2 ≤ hi
  tauto
theorem laJ (lo hi : ℝ) :
    Qc (cZ3 lo hi) := by
  have hmap : Qo (fun p : ℝ × ℝ => g8 p.1 p.2) := by
    unfold g8
    fun_prop
  have heq : cZ3 lo hi =
      (fun p : ℝ × ℝ => g8 p.1 p.2) '' (Icc 0 c9 ×ˢ Icc lo hi) := by
    ext z
    constructor
    · intro hz
      refine ⟨(z 0, z 1), ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image hmap
theorem uvX {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 1) :
    cZ3 lo hi ⊆ pJ :=
  fun _ hp => ⟨hp.1, hp.2.1, hlo.trans hp.2.2.1, hp.2.2.2.trans hhi⟩
theorem uvY {lo hi : ℝ} (hlo : 0 < lo) (hhi : hi < 1) :
    cZ3 lo hi ⊆ aHP :=
  fun _ hp => ⟨hlo.trans_le hp.2.2.1, hp.2.2.2.trans_lt hhi⟩
theorem oBe (lo hi : ℝ) :
    MeasurePreserving (fun q : ℝ × ℝ => g8 q.1 q.2)
      (volume.restrict (Icc ((0 : ℝ), lo) (c9, hi)))
      (volume.restrict (cZ3 lo hi)) := by
  have heq : (fun q : ℝ × ℝ => g8 q.1 q.2) = bl5.symm := by
    funext q
    ext i
    fin_cases i <;> rfl
  rw [heq]
  simpa only [uvW] using
    d3n.symm.restrict_preimage_emb
      bl5.symm.measurableEmbedding (cZ3 lo hi)
theorem uvU {E : Type*} [Qj E] [Qr ℝ E]
    (lo hi : ℝ) (f : aW → E) :
    (∫ p in cZ3 lo hi, f p) =
      ∫ q in Icc ((0 : ℝ), lo) (c9, hi), f (g8 q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ => g8 q.1 q.2) = bl5.symm := by
    funext q
    ext i
    fin_cases i <;> rfl
  exact ((oBe lo hi).integral_comp
    (heq.symm ▸ bl5.symm.measurableEmbedding) f).symm
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set MeasureTheory
open scoped BigOperators
namespace PoincareMT.M64
theorem uvI {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (e : ℝ → ℝ) (he : ∀ x, 0 < e x) :
    ∃ N : ℕ, 0 < N ∧ ∃ tag : Fin N → ℝ, ∀ i : Fin N,
      Icc ((a + (b - a) * (i : ℝ) / N - tag i) / r)
        ((a + (b - a) * ((i : ℝ) + 1) / N - tag i) / r) ⊆
          Icc (-(e (tag i))) (e (tag i)) := by
  let U := fun x => Ioo (x - r * e x) (x + r * e x)
  have hcover : Icc a b ⊆ ⋃ x, U x := by
    intro x _hx
    exact mem_iUnion.mpr ⟨x, sub_lt_self _ (mul_pos hr (he x)),
      lt_add_of_pos_right _ (mul_pos hr (he x))⟩
  obtain ⟨N, hN, tag, cx6⟩ := ak2.olK
    hab U (fun _ => isOpen_Ioo) hcover
  refine ⟨N, hN, tag, ?_⟩
  intro i t ht
  have nW := (div_le_iff₀ hr).mp ht.1
  have apz := (le_div_iff₀ hr).mp ht.2
  have hh := cx6 i (show tag i + r * t ∈
      Icc (a + (b - a) * (i : ℝ) / N)
        (a + (b - a) * ((i : ℝ) + 1) / N) by
    constructor <;> nlinarith only [nW, apz])
  change tag i - r * e (tag i) < tag i + r * t ∧
    tag i + r * t < tag i + r * e (tag i) at hh
  constructor <;> nlinarith only [hh.1, hh.2, hr]
theorem oBb {N : ℕ} (v : ℕ → ℝ) (tag : Fin N → ℝ)
    {r : ℝ} (hr : r ≠ 0) (f : ℝ → ℝ)
    (hf : ∀ k < N, IntervalIntegrable f volume (v k) (v (k + 1))) :
    (∑ i : Fin N, ∫ t in ((v i - tag i) / r)..((v (i.val + 1) - tag i) / r),
      r * f (tag i + r * t)) = ∫ t in v 0..v N, f t := by
  have hcell (i : Fin N) :
      (∫ t in ((v i - tag i) / r)..((v (i.val + 1) - tag i) / r),
        r * f (tag i + r * t)) = ∫ t in v i..v (i.val + 1), f t := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul f hr]
    simp only [smul_eq_mul, mul_div_cancel₀ _ hr, add_sub_cancel,
      ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  simp_rw [hcell]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in v k..v (k + 1), f t) N]
  exact intervalIntegral.sum_integral_adjacent_intervals hf
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric
open scoped Topology
namespace PoincareMT.M64
theorem oBv (r x : ℝ) (hr : r ≠ 0)
    {R : ℝ} (hR : R < 1) (upper : Bool) :
    MapsTo (bSH r hr upper x)
      (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im})
      {p : aW | p 1 ∈ Icc (0 : ℝ) 1} := by
  intro z hz
  have hn : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.1
  have him := (le_abs_self z.im).trans (z.abs_im_le_norm.trans hn)
  have hy : 0 ≤ z.im := hz.2
  rw [h8t]
  change (if upper then 1 - z.im else z.im) ∈ Icc (0 : ℝ) 1
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true, mem_Icc]
  · exact ⟨hy, him.trans hR.le⟩
  · exact ⟨by linarith, by linarith⟩
theorem oBw (r x : ℝ) (hr : r ≠ 0)
    {R : ℝ} (hR : R < 1) (upper : Bool) :
    MapsTo (bSH r hr upper x)
      (ball (0 : ℂ) R ∩ {z | 0 < z.im}) aHP := by
  intro z hz
  have hn : ‖z‖ < R := mem_ball_zero_iff.mp hz.1
  have him := (le_abs_self z.im).trans (z.abs_im_le_norm.trans hn.le)
  have hy : 0 < z.im := hz.2
  rw [h8t]
  change 0 < (if upper then 1 - z.im else z.im) ∧
    (if upper then 1 - z.im else z.im) < 1
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact ⟨hy, him.trans_lt hR⟩
  · exact ⟨by linarith, by linarith⟩
theorem uwI (r x : ℝ) (hr : r ≠ 0) (upper : Bool)
    {O : Set aW} (hO : IsOpen O)
    (ha : g8 x (if upper then 1 else 0) ∈ O) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ MapsTo (bSH r hr upper x)
      (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) O := by
  have hc : Qo (bSH r hr upper x) :=
    continuous_const.add (dP8 r hr upper).continuous
  have hcenter : bSH r hr upper x 0 ∈ O := by
    simpa only [bSH, map_zero, add_zero] using ha
  obtain ⟨e, he, b9E⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt.eventually (hO.mem_nhds hcenter))
  let R := min e 1 / 2
  have hR : 0 < R := half_pos (lt_min he zero_lt_one)
  have cQ : R < min e 1 := half_lt_self (lt_min he zero_lt_one)
  exact ⟨R, hR, cQ.trans_le (min_le_right _ _), fun z hz =>
    b9E (closedBall_subset_closedBall (cQ.trans_le (min_le_left _ _)).le hz.1)⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT
private theorem uep {f : aW → ℝ} {p : aW}
    (hf : Qp ℝ ∞ f p) (B : aW →L[ℝ] ℝ) (v w : aW) :
    fderiv ℝ (fderiv ℝ (fun q => f q - B q)) p v w =
      fderiv ℝ (fderiv ℝ f) p v w := by
  have h := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => aW) ℝ =>
      T ![v, w]) (iteratedFDeriv_sub_apply (hf.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
        (B.contDiff.contDiffAt : Qp ℝ 2 B p))
  simp only [sub_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have hB : fderiv ℝ B = fun _ : aW => B := funext fun _ => B.fderiv
  rw [hB] at h
  simpa only [Pi.sub_def, fderiv_const_apply, zero_apply, sub_zero] using h
theorem uer
    {r : ℝ} (hr : 0 < r) {f : aW → ℝ} {c : ℝ}
    (hc : Qq f pJ)
    (hf : Ql ℝ ∞ f aHP)
    (heq : ∀ p ∈ aHP,
      r * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1) = 0)
    (p8 : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (jG : ∀ x, f (g8 x 0) = 0)
    (j4 : ∀ x, f (g8 x 1) = c) :
    ∀ p, p 1 ∈ Icc (0 : ℝ) 1 → f p = c * p 1 := by
  let B : aW →L[ℝ] ℝ := c • EuclideanSpace.proj (1 : Fin 2)
  let u : aW → ℝ := fun p => f p - B p
  have huc : Qq u pJ := hc.sub B.continuous.continuousOn
  have hu : Ql ℝ 2 u aHP :=
    (hf.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞)).sub B.contDiff.contDiffOn
  have hueq (p : aW) (hp : p ∈ aHP) :
      r * fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
    have h := uep
      (hf.contDiffAt (bWt.mem_nhds hp)) B
    change r * fderiv ℝ (fderiv ℝ (fun q => f q - B q)) p _ _ +
      r⁻¹ * fderiv ℝ (fderiv ℝ (fun q => f q - B q)) p _ _ = 0
    rw [h, h]
    exact heq p hp
  have hup (x s : ℝ) : u (g8 (x + c9) s) = u (g8 x s) := by
    change f (g8 (x + c9) s) - c * s = f (g8 x s) - c * s
    rw [p8]
  have hu0 (x : ℝ) : u (g8 x 0) = 0 := by
    change f (g8 x 0) - c * 0 = 0
    rw [jG]
    ring
  have hu1 (x : ℝ) : u (g8 x 1) = 0 := by
    change f (g8 x 1) - c * 1 = 0
    rw [j4]
    ring
  have hn := ouk hr huc hu hueq hup
    (fun x _ => (hu0 x).symm ▸ le_rfl) (fun x _ => (hu1 x).symm ▸ le_rfl)
  have hneg := ouk hr huc.neg hu.neg
    (by
      intro p hp
      have hd : fderiv ℝ (-u) = -fderiv ℝ u := funext fun _ => fderiv_neg
      rw [hd]
      simp only [fderiv_neg, neg_apply]
      linarith [hueq p hp])
    (fun x s => congrArg Neg.neg (hup x s))
    (fun x _ => by simp only [Pi.neg_apply, hu0, neg_zero]; exact le_rfl)
    (fun x _ => by simp only [Pi.neg_apply, hu1, neg_zero]; exact le_rfl)
  intro p hp
  by_cases h0 : p 1 = 0
  · have hp0 : p = g8 (p 0) 0 := by ext i; fin_cases i <;> simp [g8, h0]
    rw [hp0, jG]
    simp [g8]
  by_cases h1 : p 1 = 1
  · have hp1 : p = g8 (p 0) 1 := by ext i; fin_cases i <;> simp [g8, h1]
    rw [hp1, j4]
    simp [g8]
  have hpi : p ∈ aHP :=
    ⟨lt_of_le_of_ne hp.1 (Ne.symm h0), lt_of_le_of_ne hp.2 h1⟩
  have hzero : u p = 0 := le_antisymm (neg_nonneg.mp (hneg p hpi)) (hn p hpi)
  exact sub_eq_zero.mp hzero
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace PoincareMT
private theorem udU {f : aW → ℝ}
    (p8 : ∀ x s, f (g8 (x + c9) s) =
      f (g8 x s))
    (z : ℤ) (p : aW) :
    f (g8 (z • c9) 0 + p) = f p := by
  have hp : g8 (p 0) (p 1) = p := by
    ext i
    fin_cases i <;> rfl
  have hshift : g8 (z • c9) 0 + p =
      g8 (p 0 + z • c9) (p 1) := by
    ext i
    fin_cases i <;> simp [g8, add_comm]
  have hper : Function.Periodic (fun x => f (g8 x (p 1))) c9 :=
    fun x => p8 x (p 1)
  rw [hshift]
  exact (hper.zsmul z (p 0)).trans (congrArg f hp)
private theorem udV {f : aW → ℝ}
    (p8 : ∀ x s, f (g8 (x + c9) s) =
      f (g8 x s))
    (p : aW) (hs : p 1 ∈ Icc (0 : ℝ) 1) :
    ∃ T q : aW, q ∈ pJ ∧ q 0 < c9 ∧
      q 1 = p 1 ∧ T + p = q ∧ ∀ r : aW, f (T + r) = f r := by
  have hP : 0 < c9 := by unfold c9; positivity
  let z := -toIcoDiv hP 0 (p 0)
  let T := g8 (z • c9) 0
  let q := g8 (toIcoMod hP 0 (p 0)) (p 1)
  have hx := toIcoMod_mem_Ico' hP (p 0)
  refine ⟨T, q, ⟨hx.1, hx.2.le, hs.1, hs.2⟩, hx.2, rfl, ?_,
    udU p8 z⟩
  ext i
  fin_cases i <;>
    simp [T, q, z, g8, toIcoMod, neg_smul, sub_eq_add_neg, add_comm]
private theorem udW (r : ℝ) (f : aW → ℝ)
    (T p : aW) :
    (r * fderiv ℝ (fderiv ℝ (fun q => f (T + q))) p
        (EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (fderiv ℝ (fun q => f (T + q))) p
        (EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1)) =
      (r * fderiv ℝ (fderiv ℝ f) (T + p)
        (EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) +
      r⁻¹ * fderiv ℝ (fderiv ℝ f) (T + p)
        (EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1)) := by
  have h00 : fderiv ℝ (fderiv ℝ (fun q => f (T + q))) p
      (EuclideanSpace.single (0 : Fin 2) 1)
      (EuclideanSpace.single (0 : Fin 2) 1) =
      fderiv ℝ (fderiv ℝ f) (T + p)
        (EuclideanSpace.single (0 : Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) 1) := by
    have hcomp := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) 2 T p
    have hcomp' := congrArg
      (fun H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => aW) ℝ =>
        H ![EuclideanSpace.single (0 : Fin 2) 1,
          EuclideanSpace.single (0 : Fin 2) 1]) hcomp
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hcomp'
  have h11 : fderiv ℝ (fderiv ℝ (fun q => f (T + q))) p
      (EuclideanSpace.single (1 : Fin 2) 1)
      (EuclideanSpace.single (1 : Fin 2) 1) =
      fderiv ℝ (fderiv ℝ f) (T + p)
        (EuclideanSpace.single (1 : Fin 2) 1)
        (EuclideanSpace.single (1 : Fin 2) 1) := by
    have hcomp := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) 2 T p
    have hcomp' := congrArg
      (fun H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => aW) ℝ =>
        H ![EuclideanSpace.single (1 : Fin 2) 1,
          EuclideanSpace.single (1 : Fin 2) 1]) hcomp
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hcomp'
  rw [h00, h11]
theorem udX
    {r : ℝ} {f : aW → ℝ}
    (hreg : Ql ℝ ∞ f aHP)
    (p8 : ∀ x s, f (g8 (x + c9) s) =
      f (g8 x s))
    (heq : ∀ p ∈ ay3,
      r * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1) = 0) :
    ∀ p ∈ aHP,
      r * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
  intro p hp
  obtain ⟨T, q, hq, udY, hq1, hpoint, hfun⟩ := udV p8 p
    ⟨hp.1.le, hp.2.le⟩
  have aXZ := udW r f T p
  have udZ : (fun z => f (T + z)) = f := funext hfun
  have k69 := congrArg (fun g : aW → ℝ =>
      r * fderiv ℝ (fderiv ℝ g) p (EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fderiv ℝ g) p (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1)) udZ
  have hp_eq := k69.symm.trans aXZ
  rw [hpoint] at hp_eq
  by_cases hq0 : q 0 = 0
  · let e0 : aW := EuclideanSpace.single (0 : Fin 2) 1
    let s : ℝ := q 1
    have hs0 : 0 < s := by simpa [s, hq1] using hp.1
    have hs1 : s < 1 := by simpa [s, hq1] using hp.2
    have abf : Qs (fun t : ℝ => q + t • e0) e0 0 := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add q
    have hqs : q ∈ aHP := by
      change 0 < q 1 ∧ q 1 < 1
      rw [hq1]
      exact hp
    have h3 : Qp ℝ 3 f q :=
      (hreg.contDiffAt (bWt.mem_nhds hqs)).of_le (by norm_cast)
    have hd := h3.differentiableAt_iteratedFDeriv (m := 2) (by norm_num)
    have h00 := (hd.continuousMultilinear_apply_const
      ![EuclideanSpace.single (0 : Fin 2) 1,
        EuclideanSpace.single (0 : Fin 2) 1]).continuousAt
    have h11 := (hd.continuousMultilinear_apply_const
      ![EuclideanSpace.single (1 : Fin 2) 1,
        EuclideanSpace.single (1 : Fin 2) 1]).continuousAt
    have hOp := (h00.const_mul r).add (h11.const_mul r⁻¹)
    have ud0 : Tendsto (fun t : ℝ => q + t • e0) (𝓝 (0 : ℝ)) (𝓝 q) := by
      simpa only [zero_smul, add_zero] using abf.continuousAt.tendsto
    have hlim := hOp.tendsto.comp ud0
    have hlim' : Tendsto (fun t : ℝ =>
        r * fderiv ℝ (fderiv ℝ f) (q + t • e0)
            (EuclideanSpace.single (0 : Fin 2) 1)
            (EuclideanSpace.single (0 : Fin 2) 1) +
          r⁻¹ * fderiv ℝ (fderiv ℝ f) (q + t • e0)
            (EuclideanSpace.single (1 : Fin 2) 1)
            (EuclideanSpace.single (1 : Fin 2) 1)) (𝓝 (0 : ℝ))
        (𝓝 (r * fderiv ℝ (fderiv ℝ f) q
            (EuclideanSpace.single (0 : Fin 2) 1)
            (EuclideanSpace.single (0 : Fin 2) 1) +
          r⁻¹ * fderiv ℝ (fderiv ℝ f) q
            (EuclideanSpace.single (1 : Fin 2) 1)
            (EuclideanSpace.single (1 : Fin 2) 1))) := by
      simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.comp_def,
        Pi.add_apply] using hlim
    have ud1 (t : ℝ) : q + t • e0 = g8 t s := by
      ext i
      fin_cases i <;> simp [e0, s, hq0, g8]
    have hP : 0 < c9 := by unfold c9; positivity
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        r * fderiv ℝ (fderiv ℝ f) (q + t • e0)
            (EuclideanSpace.single (0 : Fin 2) 1)
            (EuclideanSpace.single (0 : Fin 2) 1) +
          r⁻¹ * fderiv ℝ (fderiv ℝ f) (q + t • e0)
            (EuclideanSpace.single (1 : Fin 2) 1)
            (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hP)] with t ht0 htP
      rw [ud1 t]
      apply heq
      simpa [ay3, Set.mem_pi, Fin.forall_fin_two, and_assoc,
        g8] using (show 0 < t ∧ t < c9 ∧ 0 < s ∧ s < 1 from
          ⟨ht0, htP, hs0, hs1⟩)
    have ud2 := hlim'.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))
    have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds
    have d3q : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[>] (0 : ℝ)] (fun t =>
        r * fderiv ℝ (fderiv ℝ f) (q + t • e0)
            (EuclideanSpace.single (0 : Fin 2) 1)
            (EuclideanSpace.single (0 : Fin 2) 1) +
          r⁻¹ * fderiv ℝ (fderiv ℝ f) (q + t • e0)
            (EuclideanSpace.single (1 : Fin 2) 1)
            (EuclideanSpace.single (1 : Fin 2) 1)) :=
      hev.mono fun t ht => ht.symm
    have hzero' := Filter.Tendsto.congr' d3q hzero
    have hvalue := tendsto_nhds_unique hzero' ud2
    exact hp_eq.trans hvalue.symm
  · have aEo : q ∈ ay3 := by
      simp only [ay3, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        Set.mem_Ioo]
      intro i hi
      fin_cases i
      · exact ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), udY⟩
      · exact ⟨by simpa [hq1] using hp.1, by simpa [hq1] using hp.2⟩
    exact hp_eq.trans (heq q aEo)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
theorem ovv
    (f : aW → M) (c0 c1 : ℝ → M) (x : ℝ) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (U : aW → M)
    (hU : Qh (𝓡 2) (𝓡 n) 1 U
      (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}))
    (heq : EqOn U (f ∘ aOu (g8 x 0) s hs.ne')
      (ball (0 : aW) r ∩ {z | 0 < z 1}))
    (htrace : ∀ z ∈ closedBall (0 : aW) r, z 1 = 0 → U z = c0 (x + s * z 0)) :
    ContMDiffWithinAt (𝓡 2) (𝓡 n) 1 (csJ f c0 c1)
      {p : aW | 0 ≤ p 1} (g8 x 0) := by
  let dQ := aOu (g8 x 0) s hs.ne'
  let F := csJ f c0 c1
  let H : Set aW := {p | 0 ≤ p 1}
  have hzero : (0 : aW) ∈ H := by simp [H]
  have hU0 : ContMDiffWithinAt (𝓡 2) (𝓡 n) 1 U H 0 :=
    (hU 0 ⟨mem_closedBall_self hr.le, hzero⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 hr)) self_mem_nhdsWithin)
  have hlt : {z : aW | (dQ z) 1 < 1} ∈ 𝓝 0 := by
    apply (isOpen_lt (by fun_prop) continuous_const).mem_nhds
    change (aOu (g8 x 0) s hs.ne' 0) 1 < 1
    rw [oyc]
    norm_num [g8]
  have hagree : F ∘ dQ =ᶠ[𝓝[H] 0] U := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : aW) hr),
      mem_nhdsWithin_of_mem_nhds hlt, self_mem_nhdsWithin] with z hz b93 hzH
    change F (dQ z) = U z
    by_cases hz0 : z 1 = 0
    · change csJ f c0 c1 (dQ z) = U z
      rw [show dQ z = g8 (x + s * z 0) 0 from
        oyy x s hs.ne' hz0, k7O]
      exact (htrace z (ball_subset_closedBall hz) hz0).symm
    · have hzpos : 0 < z 1 := lt_of_le_of_ne hzH (Ne.symm hz0)
      have hp : (dQ z) 1 ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨?_, b93⟩
        rw [(k8Z x s hs.ne' z).2]
        exact mul_pos (inv_pos.mpr hs) hzpos
      exact (h6X f c0 c1 hp).trans (heq ⟨hz, hzpos⟩).symm
  have hF : ContMDiffWithinAt (𝓡 2) (𝓡 n) 1 (F ∘ dQ) H 0 :=
    hU0.congr_of_eventuallyEq_of_mem hagree hzero
  have hInv : ContMDiff (𝓡 2) (𝓡 2) 1 dQ.symm :=
    (unT (g8 x 0) s hs.ne').contMDiff
  have hh := hF.comp_of_eq (hInv (g8 x 0)).contMDiffWithinAt
    (unW x hs)
    (unS (g8 x 0) s hs.ne')
  simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using hh
theorem ugQ
    (f : aW → M) (c0 c1 : ℝ → M) (x : ℝ) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (U : aW → M)
    (hU : Qh (𝓡 2) (𝓡 n) 1 U
      (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}))
    (heq : EqOn U (f ∘ (a4b ∘
      aOu (g8 x 0) s hs.ne'))
      (ball (0 : aW) r ∩ {z | 0 < z 1}))
    (htrace : ∀ z ∈ closedBall (0 : aW) r, z 1 = 0 → U z = c1 (x + s * z 0)) :
    ContMDiffWithinAt (𝓡 2) (𝓡 n) 1 (csJ f c0 c1)
      {p : aW | p 1 ≤ 1} (g8 x 1) := by
  have nW := ovv
    (f ∘ a4b) c1 c0 x hs hr U hU heq htrace
  rw [upf] at nW
  have hT : ContMDiff (𝓡 2) (𝓡 2) 1 a4b :=
    (eM1.of_le (by simp)).contMDiff
  have hmap : MapsTo a4b {p : aW | p 1 ≤ 1}
      {p : aW | 0 ≤ p 1} := by
    intro p hp
    change 0 ≤ a4b p 1
    have hc : a4b p 1 = 1 - p 1 := by
      simp [fKh, cOz, g8, sub_eq_add_neg]
    rw [hc]
    exact sub_nonneg.mpr hp
  have hcenter : a4b (g8 x 1) = g8 x 0 := by
    rw [cZX, sub_self]
  have hh := nW.comp_of_eq (hT (g8 x 1)).contMDiffWithinAt hmap hcenter
  have hTT (p : aW) : a4b (a4b p) = p :=
    k8F p
  simpa only [Function.comp_def, hTT] using hh
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private theorem oAh
    (u v : ℕ → aW → ℝ) (hu : ∀ j, MemLp (u j) 2 mu)
    (hv : ∀ j, MemLp (v j) 2 mu) {U V : Lp ℝ 2 mu}
    (hU : aLL (fun j => (hu j).toLp (u j)) U)
    (hV : aLL (fun j => (hv j).toLp (v j)) V)
    (i : Fin 2) (phi : aW → ℝ) (jw : Qm ℝ 1 phi)
    {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0))
    (hseq : ∀ j, (∫ p in S, phi p * v j p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * u j p) = c j) :
    (∫ p in S, phi p * V p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * U p) = c0 := by
  let azE := fun p : aW => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hp : MemLp phi 2 mu := by
    apply (memLp_two_iff_integrable_sq jw.continuous.aestronglyMeasurable).mpr
    exact (jw.continuous.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  have hdc : Continuous azE := (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdp : MemLp azE 2 mu := by
    apply (memLp_two_iff_integrable_sq hdc.aestronglyMeasurable).mpr
    exact (hdc.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  simpa only [dmu, smul_eq_mul, azE] using
    M64.k9F hU hV (bqv (F := ℝ) phi hp)
      (bqv azE hdp) hc (fun j => by
        simpa only [dPN, smul_eq_mul, azE] using hseq j)
theorem us6
    (u : ℕ → aW → ℝ) (V : ℕ → Fin 2 → aW → ℝ) (b : ℕ → ℝ → ℝ)
    (hu : ∀ j, MemLp (u j) 2 mu) (hV : ∀ j i, MemLp (V j i) 2 mu)
    (hw : ∀ j i, aaK i (V j i) (u j) S)
    (hb : ∀ j, Monotone (b j)) {D B C : ℝ}
    (hp : ∀ j x, b j (x + c9) = b j x + D) (hB : ∀ j, |b j 0| ≤ B)
    (hC : ∀ j i, (∫ p in S, (V j i p) ^ 2) ≤ C)
    (ajN : ∀ j, ∀ phi : aW → ℝ, Qm ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V j 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u j p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (alh : ∀ j, ∀ phi : aW → ℝ, Qm ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V j 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u j p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b j x)) :
    ∃ (k : ℕ → ℕ) (U : Lp ℝ 2 mu) (W : Fin 2 → Lp ℝ 2 mu) (L : ℝ → ℝ),
      StrictMono k ∧ aLL (fun j => (hu (k j)).toLp (u (k j))) U ∧
      (∀ i, aLL (fun j => (hV (k j) i).toLp (V (k j) i)) (W i)) ∧
      (∀ᵐ p ∂mu, Tendsto (fun j => u (k j) p) atTop (𝓝 (U p))) ∧
      (∀ i, aaK i (W i) U S) ∧
      Monotone L ∧ Qo L ∧ (∀ x, L (x + c9) = L x + D) ∧ |L 0| ≤ B ∧
      (∀ x, Tendsto (fun j => b (k j) x) atTop (𝓝 (L x))) ∧
      (∀ phi : aW → ℝ, Qm ℝ 1 phi →
        (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
        (∫ p in S, phi p * W 0 p) + (∫ p in S, fderiv ℝ phi p e0 * U p) =
          D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) ∧
      ∀ phi : aW → ℝ, Qm ℝ 1 phi →
        (∀ x : ℝ, phi (g8 x 1) = 0) →
        (∫ p in S, phi p * W 1 p) + (∫ p in S, fderiv ℝ phi p e1 * U p) =
          -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * L x) := by
  have hbounded := oAi b hb hp hB
  obtain ⟨k0, L, hk0, hL, fKE, k96, us7⟩ :=
    M64.ozw b hb hbounded
  have p8 (x : ℝ) : L (x + c9) = L x + D := by
    obtain ⟨lo, hi, hbound⟩ := hbounded x
    have hbelow : IsBoundedUnder (· ≥ ·) atTop (fun j => b (k0 j) x) :=
      isBoundedUnder_of ⟨lo, fun j => (hbound (k0 j)).1⟩
    have habove : IsBoundedUnder (· ≤ ·) atTop (fun j => b (k0 j) x) :=
      isBoundedUnder_of ⟨hi, fun j => (hbound (k0 j)).2⟩
    rw [fKE, fKE]
    simp_rw [hp]
    exact liminf_add_const atTop (fun j => b (k0 j) x) D habove.isCobounded_ge hbelow
  have k97 (j : ℕ) : ∀ᵐ x ∂nu, ‖b j x‖ ≤ B + |D| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact k98 (b j) (hb j) (hp j) (hB j) hx
  have oAj (j : ℕ) : MemLp (b j) 2 nu :=
    MemLp.of_bound (hb j).measurable.aestronglyMeasurable (B + |D|) (k97 j)
  have us8 (j : ℕ) : (∫ x in Icc (0 : ℝ) c9, (b j x) ^ 2) ≤
      c9 * (B + |D|) ^ 2 := by
    have hB0 : 0 ≤ B + |D| := add_nonneg ((abs_nonneg _).trans (hB 0)) (abs_nonneg _)
    have h := integral_mono_ae (oAj j).integrable_sq
      (integrableOn_const (μ := volume) (C := (B + |D|) ^ 2) isCompact_Icc.measure_ne_top)
      ((k97 j).mono fun x hx => by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) hB0).mpr hx)
    simpa only [setIntegral_const, Real.volume_real_Icc, sub_zero,
      max_eq_left (by unfold c9; positivity : 0 ≤ c9), smul_eq_mul] using h
  have jvR (j : ℕ) : (∫ p in S, (u j p) ^ 2) ≤
      2 * (C + c9 * (B + |D|) ^ 2) := by
    have h := us9 (u j) (V j 1) (b j)
      (hu j) (hV j 1) (oAj j) (alh j)
    linarith [hC j 1, us8 j]
  obtain ⟨k1, U, W, hk1, hU, hW, ha, aaj⟩ := uta
    (fun j => u (k0 j)) (fun j => V (k0 j)) (fun j => hu (k0 j))
    (fun j => hV (k0 j)) (fun j => hw (k0 j)) (fun j => jvR (k0 j)) (fun j => hC (k0 j))
  let k := k0 ∘ k1
  have jvS (phi : aW → ℝ) (jw : Qm ℝ 1 phi)
      (hmatch : ∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) :
      (∫ p in S, phi p * W 0 p) + (∫ p in S, fderiv ℝ phi p e0 * U p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) :=
    oAh (fun j => u (k j)) (fun j => V (k j) 0) (fun j => hu (k j))
      (fun j => hV (k j) 0) hU (hW 0) 0 phi jw tendsto_const_nhds
      (fun j => ajN (k j) phi jw hmatch)
  have h8e (phi : aW → ℝ) (jw : Qm ℝ 1 phi)
      (htop : ∀ x : ℝ, phi (g8 x 1) = 0) :
      (∫ p in S, phi p * W 1 p) + (∫ p in S, fderiv ℝ phi p e1 * U p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * L x) := by
    have hph : Qo (fun x => phi (g8 x 0)) :=
      jw.continuous.comp (by unfold g8; fun_prop)
    have ht : Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 0) * b (k j) x) atTop
        (𝓝 (∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * L x)) := by
      apply tendsto_integral_of_dominated_convergence
        (fun x => ‖phi (g8 x 0)‖ * (B + |D|))
      · intro j
        exact hph.aestronglyMeasurable.mul (hb (k j)).measurable.aestronglyMeasurable
      · exact (hph.norm.mul continuous_const).integrableOn_Icc
      · intro j
        filter_upwards [k97 (k j)] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      · filter_upwards [ae_restrict_of_ae us7] with x hx
        exact tendsto_const_nhds.mul (hx.comp hk1.tendsto_atTop)
    exact oAh (fun j => u (k j)) (fun j => V (k j) 1) (fun j => hu (k j))
      (fun j => hV (k j) 1) hU (hW 1) 1 phi jw ht.neg
      (fun j => alh (k j) phi jw htop)
  have afe : Qo L := k9A U
    (fun i => W i) L D (fun i => Lp.memLp (W i)) hL p8 jvS h8e
  have hlim (x : ℝ) : Tendsto (fun j => b (k j) x) atTop (𝓝 (L x)) :=
    (k96 x afe.continuousAt).comp hk1.tendsto_atTop
  have hL0 : |L 0| ≤ B := le_of_tendsto' (hlim 0).abs (fun j => hB (k j))
  exact ⟨k, U, W, L, hk0.comp hk1, hU, hW, ha, aaj, hL, afe,
    p8, hL0, hlim, jvS, h8e⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => interior pJ
theorem upY
    (g : RiemannianMetric n M) (b : M) (s : ℝ) (hs : s ≠ 0)
    (u : aW → E) (W : Fin 2 → aW → E)
    (phi : aW → E) (hp : ContDiff ℝ ∞ phi) (p : aW) :
    let D := aIg s hs
    let G := g.c7 (extChartAt (𝓡 n) b).symm
    let psi := phi ∘ D.symm
    q6.a6l g b 1 (u ∘ D)
      (fun i z => aWo s i • W i (D z)) phi p =
      s ^ 2 * (fderiv ℝ G (u (D p)) (psi (D p)) (W 0 (D p)) (W 0 (D p)) +
          2 * G (u (D p)) (W 0 (D p)) (fderiv ℝ psi (D p) (EuclideanSpace.single 0 1))) +
      (s ^ 2)⁻¹ * (fderiv ℝ G (u (D p)) (psi (D p)) (W 1 (D p)) (W 1 (D p)) +
          2 * G (u (D p)) (W 1 (D p)) (fderiv ℝ psi (D p) (EuclideanSpace.single 1 1))) := by
  let D := aIg s hs
  let psi := phi ∘ D.symm
  have aad : ContDiff ℝ ∞ psi := hp.comp D.symm.contDiff
  have hcomp : psi ∘ D = phi := by funext z; simp [psi]
  have hd (i : Fin 2) : fderiv ℝ phi p (EuclideanSpace.single i 1) =
      aWo s i •
        fderiv ℝ psi (D p) (EuclideanSpace.single i 1) := by
    have h := oAs s hs (aad.differentiable (by simp)) p i
    rw [hcomp] at h
    exact h
  have hpD : psi (D p) = phi p := congrFun hcomp p
  dsimp only
  simp only [q6.a6l, sub_self, Real.rpow_zero, one_mul,
    Fin.sum_univ_two, Function.comp_apply]
  change _ = s ^ 2 * (_ + 2 * _) + (s ^ 2)⁻¹ * (_ + 2 * _)
  rw [← hpD, hd 0, hd 1]
  simp only [aWo, show (1 : Fin 2) ≠ 0 from by decide,
    ↓reduceIte, map_smul, smul_apply, smul_eq_mul]
  dsimp only [psi, D]
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.comp_apply]
  ring
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def jve (P c : ℝ) (hP : P ≠ 0) : Plane ≃ₜ Cover where
  toFun x := (x 0, (x 1 + c) / P)
  invFun z := z.1 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (P * z.2 - c) • EuclideanSpace.basisFun (Fin 2) ℝ 1
  left_inv x := by
    ext i
    fin_cases i <;> simp [mul_div_cancel₀ _ hP]
  right_inv z := by
    ext <;> simp [hP]
  continuous_toFun := (EuclideanSpace.proj 0).continuous.prodMk
    (((EuclideanSpace.proj 1).continuous.add continuous_const).div_const P)
  continuous_invFun := (continuous_fst.smul continuous_const).add
    (((continuous_const.mul continuous_snd).sub continuous_const).smul continuous_const)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem umz {H : Plane → ℝ} {V : Cover → ℝ}
    (hHc : Qo H)
    (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, Qw V (aVH D H z) z)
    {P : ℝ} (hP : P ≠ 0) {z : Cover} (hz : z ∈ ajY) :
    (𝓝 (a1C H V P z) ≤ map (a1C H V P) (𝓝 z)) ∧
      ∀ᶠ y in 𝓝[≠] z,
        a1C H V P y ≠ a1C H V P z := by
  obtain ⟨r, W, hr, -, hWs, hdW⟩ :=
    juZ D hHs ab7 (bWw hz)
  obtain ⟨amu, umA⟩ := owa D hHc hHs ab7
    hinner o9 hWs (bWw hz)
    (eventually_of_mem (Metric.ball_mem_nhds (afM z) hr) fun y hy => hdW y hy)
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (bO2.mem_nhds hz)
    (bfx.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (afM z) hr)))
  let Q : Cover → ℝ := fun y => V y - W (afM y)
  have hQ (y : Cover) (hy : y ∈ Metric.ball z s) :
      Qw Q (0 : Cover →L[ℝ] ℝ) y := by
    have h := (hdV y (hball hy).1).sub ((hdW _ (hball hy).2).comp y
      (bfx.differentiable (by simp) y).hasFDerivAt)
    simpa only [Q, Function.comp_def, aVH, sub_self] using! h
  obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball z s).isPreconnected
    (fun y hy => (hQ y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hQ y hy).fderiv)
  let T := jve P c hP
  have heq : a1C H V P =ᶠ[𝓝 z]
      T ∘ bSB H W ∘ afM := by
    filter_upwards [Metric.ball_mem_nhds z hs] with y hy
    have hyc : V y - W (afM y) = c := hc y hy
    have hv : V y = W (afM y) + c := by linarith
    ext <;> simp [a1C, T, jve,
      bSB, hv]
  have hmap := Filter.map_mono (m := T) amu
  rw [T.map_nhds_eq, ← oxr (ne_of_gt (lt_trans zero_lt_one hz.1)),
    map_map, map_map] at hmap
  constructor
  · rw [heq.self_of_nhds, map_congr heq]
    exact hmap
  · have hfi := (ulY
      (ne_of_gt (lt_trans zero_lt_one hz.1))).eventually umA
    filter_upwards [hfi, heq.filter_mono nhdsWithin_le_nhds] with y hy dAt
    intro aap
    apply hy
    apply T.injective
    change (T ∘ bSB H W ∘ afM) y =
      (T ∘ bSB H W ∘ afM) z
    rw [← dAt, ← heq.self_of_nhds]
    exact aap
theorem k8d {H : Plane → ℝ} {V : Cover → ℝ}
    (hHc : Qo H)
    (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, Qw V (aVH D H z) z)
    {P : ℝ} (hP : P ≠ 0) {z : Cover} (hz : z ∈ ajY) :
    𝓝 (a1C H V P z) ≤ map (a1C H V P) (𝓝 z) :=
  (umz D hHc hHs ab7 hinner o9 hdV hP hz).1
theorem owK {H : Plane → ℝ} {V : Cover → ℝ}
    (hHc : Qo H)
    (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, Qw V (aVH D H z) z)
    {P : ℝ} (hP : P ≠ 0)
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) :
    IsOpenMap (dmy H V P hrange) := by
  apply isOpenMap_iff_nhds_le.mpr
  intro z
  apply (Filter.map_le_map_iff Subtype.val_injective).mp
  have htarget : IsOpen bSA := isOpen_Ioo.preimage continuous_fst
  rw [map_nhds_subtype_val, htarget.nhdsWithin_eq
    (dmy H V P hrange z).property, map_map]
  have h := k8d D hHc hHs ab7 hinner o9 hdV hP z.property
  rw [← bO2.nhdsWithin_eq z.property, ← map_nhds_subtype_val,
    map_map] at h
  exact h
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem amP.k7h
    (A W : amP (n := n) e c0 c1)
    (hmap : W.map =ᵐ[mu] A.map) (hcol : W.column = A.column)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ) :
    W.anI Q r = A.anI Q r := by
  unfold amP.anI
  rw [hcol]
  apply integral_congr_ae
  filter_upwards [hmap] with p hp
  rw [hp]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem uQW
    (N : ajz) {gamma eta U : ℝ → d6}
    {phi : ℝ → ℝ} {t c : ℝ}
    (hg : Qm ℝ ∞ gamma) (hU : Qm ℝ ∞ U)
    (jw : Qu ℝ phi t) (jh : eta =ᶠ[𝓝 t] gamma ∘ phi)
    {W : d6 → d6}
    (hW : Qu ℝ W (eta t))
    (aaL : ∀ᶠ s in 𝓝 t, W (eta s) = c • U (phi s)) :
    N.connection.connection W (eta t) (deriv eta t) =
      c • (deriv phi t • adf N.connection gamma U (phi t)) := by
  have bHO : Qs eta (deriv phi t • deriv gamma (phi t)) t :=
    ((hg.differentiable (by simp) _).hasDerivAt.scomp t jw.hasDerivAt).congr_of_eventuallyEq jh
  have hleft := hW.hasFDerivAt.comp_hasDerivAt t bHO
  have hright := ((hU.differentiable (by simp) _).hasDerivAt.scomp t
    jw.hasDerivAt).const_smul c
  have fL9 : W ∘ eta =ᶠ[𝓝 t] (fun s => c • U (phi s)) := aaL
  have hderiv : fderiv ℝ W (eta t) (deriv eta t) =
      c • (deriv phi t • deriv U (phi t)) := by
    rw [bHO.deriv]
    exact hleft.deriv.symm.trans (fL9.deriv_eq.trans hright.deriv)
  rw [N.connection.buP hW, hderiv]
  change _ + N.connection.connection (fun _ => W (eta t)) (eta t) (deriv eta t) = _
  rw [N.connection.bbL, aaL.self_of_nhds, bHO.deriv,
    jh.self_of_nhds, lhe N hg hU]
  change _ + abq.aaZ N.metric.jd
      (gamma (phi t)) (deriv phi t • deriv gamma (phi t)) (c • U (phi t)) =
    c • (deriv phi t • (deriv U (phi t) +
      abq.aaZ N.metric.jd
        (gamma (phi t)) (deriv gamma (phi t)) (U (phi t))))
  simp only [map_smul, smul_apply, smul_add, smul_smul]
theorem uQX
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0)
    {eta : ℝ → d6} {phi : ℝ → ℝ} {t : ℝ}
    (jw : ContDiffAt ℝ 2 phi t) (hpd : deriv phi t ≠ 0)
    (jh : eta =ᶠ[𝓝 t] r9 radius ∘ phi)
    {V : d6 → d6}
    (hV : ∀ᶠ s in 𝓝 t, V (eta s) = deriv eta s)
    (hW : DifferentiableAt ℝ (fun x =>
      (N.metric.cV x (V x))⁻¹ • V x) (eta t)) :
    let W := fun x => (N.metric.cV x (V x))⁻¹ • V x
    N.metric.inner (eta t) (W (eta t)) (W (eta t)) = 1 ∧
      N.metric.cV (eta t) (N.connection.connection W (eta t) (V (eta t))) =
        |deriv phi t| *
          (aD1 N.metric N.connection radius (phi t) *
            aot N.metric radius (phi t)) := by
  let gamma := r9 radius
  let U := bFq N.metric radius
  let W := fun x => (N.metric.cV x (V x))⁻¹ • V x
  change N.metric.inner (eta t) (W (eta t)) (W (eta t)) = 1 ∧ _
  have hg := bqB radius
  have hU := fKL N aao
  have hpc : ContinuousAt (deriv phi) t := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      ((jw.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  have lgp : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ phi s :=
    (jw.eventually (by norm_num)).mono fun _ hs => hs.differentiableAt (by norm_num)
  have abx : ∀ᶠ s in 𝓝 t, V (eta s) = deriv phi s • deriv gamma (phi s) := by
    filter_upwards [hV, jh.deriv, lgp] with s hs heq hds
    rw [hs, heq]
    exact ((hg.differentiable (by simp) _).hasDerivAt.scomp s hds.hasDerivAt).deriv
  obtain ⟨c, cxY, hc⟩ : ∃ c : ℝ, |c| = 1 ∧
      ∀ᶠ s in 𝓝 t, |deriv phi s|⁻¹ * deriv phi s = c := by
    rcases lt_or_gt_of_ne hpd with hn | hp
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [hpc.eventually (Iio_mem_nhds hn)] with s hs
      rw [abs_of_neg hs, inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt hs)]
    · refine ⟨1, by norm_num, ?_⟩
      filter_upwards [hpc.eventually (Ioi_mem_nhds hp)] with s hs
      rw [abs_of_pos hs, inv_mul_cancel₀ (ne_of_gt hs)]
  have aaL : ∀ᶠ s in 𝓝 t, W (eta s) = c • U (phi s) := by
    filter_upwards [abx, jh, hc] with s hs heq hcs
    have hnorm : N.metric.cV (eta s) (V (eta s)) =
        |deriv phi s| * aot N.metric radius (phi s) := by
      rw [hs, heq]
      rw [jyz]
      rw [aot, a4e]
      rfl
    change (N.metric.cV (eta s) (V (eta s)))⁻¹ • V (eta s) = _
    rw [hnorm, hs]
    change _ = c • ((aot N.metric radius (phi s))⁻¹ •
      jV (n := 2) (r9 radius) (phi s))
    rw [a4e, mul_inv, smul_smul, smul_smul]
    congr 1
    calc
      _ = (|deriv phi s|⁻¹ * deriv phi s) *
          (aot N.metric radius (phi s))⁻¹ := by ring
      _ = _ := by rw [hcs]
  have hconn := uQW N hg hU
    (jw.differentiableAt (by norm_num)) jh hW aaL
  have hp : eta t = r9 radius (phi t) := jh.self_of_nhds
  constructor
  · change N.metric.jd (eta t) (W (eta t)) (W (eta t)) = 1
    rw [aaL.self_of_nhds, hp]
    change N.metric.inner (r9 radius (phi t))
      (c • U (phi t)) (c • U (phi t)) = 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show N.metric.inner (r9 radius (phi t))
      (U (phi t)) (U (phi t)) = 1 from oH1 N aao _]
    nlinarith [sq_abs c]
  · rw [hV.self_of_nhds, hconn, jyz,
      jyz, cxY, one_mul]
    congr 1
    rw [gu5 N aao]
    change Real.sqrt (N.metric.jd (eta t) _ _) =
      Real.sqrt (N.metric.jd (r9 radius (phi t)) _ _)
    rw [hp]
theorem uQY
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0)
    (e1 e2 : d6 → d6)
    {eta : ℝ → d6} {phi : ℝ → ℝ} {t : ℝ}
    (jw : Qp ℝ 2 phi t) (hpd : deriv phi t ≠ 0)
    (jh : eta =ᶠ[𝓝 t] r9 radius ∘ phi)
    {V : d6 → d6}
    (hV : ∀ᶠ s in 𝓝 t, V (eta s) = deriv eta s)
    (hW : Qu ℝ (fun x =>
      (N.metric.cV x (V x))⁻¹ • V x) (eta t))
    (he1 : N.metric.inner (eta t) (e1 (eta t)) (e1 (eta t)) = 1)
    (he2 : N.metric.inner (eta t) (e2 (eta t)) (e2 (eta t)) = 1)
    (horth : N.metric.inner (eta t) (e1 (eta t)) (e2 (eta t)) = 0) :
    |N.connection.aLc e1 e2
      (fun x => (N.metric.cV x (V x))⁻¹ • V x) V (eta t)| ≤
        |deriv phi t| *
          (aD1 N.metric N.connection radius (phi t) *
            aot N.metric radius (phi t)) := by
  obtain ⟨hunit, hnorm⟩ := uQX
    N aao jw hpd jh hV hW
  exact (N.connection.uAN e1 e2 _ V (eta t)
    he1 he2 horth hunit).trans_eq hnorm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uNl {V : Set d6} (hV : IsOpen V) :
    IsOpen {v : d6 | ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ V} := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  let Omega : Set (d6 × ℝ) := {z | z.2 • z.1 ∈ V}
  have aoV : IsOpen Omega := hV.preimage (by fun_prop)
  have hsub : ({v} : Set d6) ×ˢ Icc (0 : ℝ) 1 ⊆ Omega := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    have hwv : w = v := mem_singleton_iff.mp hw
    simpa only [Omega, mem_ofPred_eq, hwv] using hv t ht
  obtain ⟨S, I, hS, _, hvS, hI, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc aoV hsub
  apply Filter.mem_of_superset (hS.mem_nhds (hvS (mem_singleton v)))
  intro w hw t ht
  exact hprod (show (w, t) ∈ S ×ˢ I from ⟨hw, hI ht⟩)
theorem uFv
    (N : ajz) {p : d6} (hp : p ∈ ap4)
    {R : ℝ} (hR : 0 < R) :
    ∃ (e : d6 → d6) (U : Set d6),
      IsOpen U ∧ (0 : d6) ∈ U ∧ U ⊆ Metric.ball 0 R ∧ e 0 = p ∧
      Qh (𝓡 2) (𝓡 2) ∞ e (Metric.ball 0 R) ∧
      Qh (𝓡 2) (𝓡 2) ∞ e U ∧
      (∀ v w : d6,
        N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 v)
          (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ v w) ∧
      (∀ v ∈ U, ∀ w : d6,
        N.metric.c7 e v v w = inner ℝ v w) ∧
      (∀ v ∈ U, N.metric.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ U}) ∧
      (∀ v ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ U) ∧
      (∀ v ∈ Metric.ball 0 R,
        (∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ ap4) → v ∈ U) ∧
      ∀ q : ℝ → d6, Qm ℝ ∞ q →
        ∀ T : ℝ, 0 < T → T < R → q 0 = p →
          N.metric.og q (Icc 0 T) → MapsTo q (Icc 0 T) ap4 →
            N.metric.inner (q 0) (deriv q 0) (deriv q 0) = 1 →
              ∃ v : d6, v ∈ U ∧ ‖v‖ = T ∧
                ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) = q (T * t) := by
  obtain ⟨G, c, hc, heq, jG, _⟩ := oEl N
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    G.dMs p hR
      (oEk G hc jG p hR)
  let V := Metric.ball (0 : d6) R ∩
    e ⁻¹' {q | G.jd =ᶠ[𝓝 q] N.metric.jd}
  let U : Set d6 := {v | ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ V}
  have hV : IsOpen V := he.continuousOn.isOpen_inter_preimage Metric.isOpen_ball
    (oFL G N.metric)
  have hU : IsOpen U := uNl hV
  have hzero : (0 : d6) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have aO7 : (0 : d6) ∈ U := by
    intro t _
    simpa only [smul_zero, V, mem_inter_iff, mem_preimage, mem_ofPred_eq, he0] using
      And.intro hzero (heq p hp)
  have hUV : U ⊆ V := fun v hv => by simpa only [one_smul] using hv 1 (by norm_num)
  have hball : U ⊆ Metric.ball 0 R := fun _ hv => (hUV hv).1
  have hpoint (v : d6) (hv : v ∈ U) :
      G.jd (e v) = N.metric.jd (e v) :=
    (hUV hv).2.self_of_nhds
  refine ⟨e, U, hU, aO7, hball, he0, he, he.mono hball, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    have hm := G.bZM p
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hzero)) he0 hed hL v w
    have oHD := hpoint 0 aO7
    change G.inner (e 0) = N.metric.inner (e 0) at oHD
    rw [← oHD]
    exact hm
  · intro v hv w
    have hg := abq.eon G he
      (fun z hz => (ow z hz).1)
      (fun z hz t ht => ((ow z hz).2 t ht).1) v (hball hv) w
    have d7 := hpoint v hv
    change G.inner (e v) = N.metric.inner (e v) at d7
    change N.metric.inner (e v) (mfderiv (𝓡 2) (𝓡 2) e v v)
      (mfderiv (𝓡 2) (𝓡 2) e v w) = _
    rw [← d7]
    exact hg
  · intro v hv
    apply leT G N.metric
      (fun t ht => (ow v (hball hv)).1 t (hball ht))
    intro t ht
    exact (hUV ht).2
  · intro v hv t ht s hs
    have hst : s * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 ht.1, (mul_le_mul hs.2 ht.2 ht.1 zero_le_one).trans (by norm_num)⟩
    simpa only [smul_smul] using hv (s * t) hst
  · intro v hv hmap t ht
    refine ⟨?_, heq _ (hmap t ht)⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt
      (by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hv)
  · intro q hq T hT hTR hq0 bzO gvw eNr
    have uNm := leT N.metric G bzO
      (fun t ht => (heq (q t) (gvw ht)).symm)
    have g6Q : G.inner (q 0) (deriv q 0) (deriv q 0) = 1 := by
      have hm := (heq (q 0) (gvw ⟨le_rfl, hT.le⟩)).self_of_nhds
      change G.inner (q 0) = N.metric.inner (q 0) at hm
      rw [hm]
      exact eNr
    have hL' : ∀ v w, G.inner p (L v) (L w) = inner ℝ v w := by
      intro v w
      have hh := hL v w
      change G.c7 (extChartAt (𝓡 2) p).symm
        (extChartAt (𝓡 2) p p) (L v) (L w) = inner ℝ v w at hh
      rw [leS] at hh
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
        RiemannianMetric.jd] using! hh
    have hed' : Qw e L.toContinuousLinearMap 0 := by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hed
    obtain ⟨v, hnorm, hv, a0E⟩ := uIx
      G L hL' he0 hed' (fun z hz => (ow z hz).1) hq hT hTR hq0 uNm g6Q
    refine ⟨v, ?_, hnorm, a0E⟩
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt
        (by simpa only [one_mul, hnorm] using hTR)
    · apply heq
      rw [a0E t ht]
      exact gvw ⟨mul_nonneg hT.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 hT.le).trans_eq (mul_one T)⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
theorem cHI {a b : ℝ}
    (hab : b - a < acA) :
    InjOn (r9 1) (Icc a b) := by
  intro x hx y hy hxy
  apply Circle.exp_injOn_Icc hab hx hy
  apply Subtype.ext
  apply Complex.ext
  · have h := congrArg (fun z : d6 => z 0) hxy
    simp only [r9, one_mul, Matrix.cons_val_zero] at h
    simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using h
  · have h := congrArg (fun z : d6 => z 1) hxy
    simp only [r9, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem jxc
    {g : RiemannianMetric 2 d6} (D : aO g)
    (F : OpenPartialHomeomorph d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    {i j : Fin 3} (hij : i ≠ j)
    {gamma : ℝ → d6} (hg : Qm ℝ ∞ gamma) {a0 a1 : ℝ}
    (ow : g.og gamma (Icc a0 a1)) (hinj : InjOn gamma (Icc a0 a1))
    (hunit : ∀ p ∈ Icc a0 a1, g.inner (gamma p) (deriv gamma p) (deriv gamma p) = 1)
    (himage : (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1 ⊆
      gamma '' Icc a0 a1) :
    a31 D F b Q i j = 0 := by
  let eta : ℝ → d6 := fun t => F (AffineMap.lineMap (b i) (b j) t)
  let V := bsG F b i j
  let W := bCd g F b i j
  have hsrc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap (b i) (b j) t ∈ F.source :=
    hsource ((convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) ht)
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : eta t ∈ F.target := F.map_source (hsrc t ht)
  have iaU : InjOn eta (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    exact AffineMap.lineMap_injective ℝ (b.ind.injective.ne hij)
      (F.injOn (hsrc s hs) (hsrc t ht) heq)
  have kH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Qp ℝ ∞ eta t ∧ deriv eta t = V (eta t) := by
    have h := dkR F b hF hFi hsource i j ht
    refine ⟨contMDiffAt_iff_contDiffAt.mp h.1, ?_⟩
    have hd := h.2
    rw [mfderiv_eq_fderiv] at hd
    change fderiv ℝ eta t 1 = V (eta t) at hd
    simpa only [fderiv_eq_smul_deriv, one_smul] using hd
  have hv : aAu j - aAu i ≠ 0 := by
    intro hz
    have h := congrArg (bEV b) (sub_eq_zero.mp hz)
    rw [cGJ, cGJ] at h
    exact hij (b.ind.injective h).symm
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv eta t ≠ 0 := by
    rw [(kH t ht).2]
    apply aO.fbz (awf F b)
      (ce0 F b hFi)
      (cyV F b hF) hv
    rw [c8k]
    exact htarget t ht
  have hzero (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (cGU : eta t ≠ gamma a0) (hne1 : eta t ≠ gamma a1) :
      D.aLc Q.first Q.second W V (eta t) = 0 := by
    obtain ⟨p, hp, hpt⟩ := himage ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have hp0 : a0 < p := lt_of_le_of_ne hp.1 (by
      intro h
      exact cGU (hpt.symm.trans (congrArg gamma h.symm)))
    have hp1 : p < a1 := lt_of_le_of_ne hp.2 (by
      intro h
      exact hne1 (hpt.symm.trans (congrArg gamma h)))
    have iaV : deriv gamma p ≠ 0 := by
      intro hz
      have hu := hunit p hp
      simp only [hz, map_zero] at hu
      norm_num at hu
    obtain ⟨phi, jw, d7c, hpd, heq⟩ :=
      oFC hg hinj hp iaV
        (kH t (Ioo_subset_Icc_self ht)).1 hpt.symm
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
          (fun s hs => himage ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
        (hreg t (Ioo_subset_Icc_self ht))
    have hT : Qu ℝ W (eta t) := by
      have h := (fFM g F b hF hFi hij).contMDiffAt
        (F.open_target.mem_nhds (htarget t (Ioo_subset_Icc_self ht)))
      have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
      have hW' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ W (eta t) := by
        simpa only [trivializationAt_model_space_apply] using hh
      exact (contMDiffAt_iff_contDiffAt.mp hW').differentiableAt (by simp)
    apply oHs D Q.first Q.second hg ow
      (d7c.symm ▸ hp) (jw.of_le (by norm_cast)) hpd heq _ _ hT
    · rw [d7c]
      filter_upwards [isOpen_Ioo.mem_nhds (show p ∈ Ioo a0 a1 from ⟨hp0, hp1⟩)] with s hs
      exact hunit s (Ioo_subset_Icc_self hs)
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (kH s (Ioo_subset_Icc_self hs)).2.symm
  have hfinite (p : d6) : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ eta t = p}.Finite := by
    apply Set.Subsingleton.finite
    intro s hs t ht
    exact iaU hs.1 ht.1 (hs.2.trans ht.2.symm)
  unfold a31
  apply intervalIntegral.integral_zero_ae
  filter_upwards [(hfinite (gamma a0)).countable.ae_notMem volume,
    (hfinite (gamma a1)).countable.ae_notMem volume, volume.ae_ne (1 : ℝ)] with t hn0 hn1 h1 ht
  have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
  exact hzero t ⟨ht'.1, lt_of_le_of_ne ht'.2 h1⟩
    (fun heq => hn0 ⟨⟨ht'.1.le, ht'.2⟩, heq⟩)
    (fun heq => hn1 ⟨⟨ht'.1.le, ht'.2⟩, heq⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uMP
    {g : RiemannianMetric 2 d6} (D : aO g)
    (F : OpenPartialHomeomorph d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    {i j : Fin 3} (hij : i ≠ j)
    {gamma : ℝ → d6} (hg : Qm ℝ ∞ gamma) {T : ℝ}
    (ow : g.og gamma (Icc 0 T))
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hunit : ∀ p ∈ Icc 0 T, g.inner (gamma p) (deriv gamma p) (deriv gamma p) = 1)
    (himage : (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1 ⊆
      gamma '' Icc 0 T) :
    a31 D F b Q i j = 0 := by
  let eta : ℝ → d6 := fun t => F (AffineMap.lineMap (b i) (b j) t)
  let V := bsG F b i j
  let W := bCd g F b i j
  have hsrc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap (b i) (b j) t ∈ F.source :=
    hsource ((convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) ht)
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : eta t ∈ F.target := F.map_source (hsrc t ht)
  have iaU : InjOn eta (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    exact AffineMap.lineMap_injective ℝ (b.ind.injective.ne hij)
      (F.injOn (hsrc s hs) (hsrc t ht) heq)
  have kH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Qp ℝ ∞ eta t ∧ deriv eta t = V (eta t) := by
    have h := dkR F b hF hFi hsource i j ht
    refine ⟨contMDiffAt_iff_contDiffAt.mp h.1, ?_⟩
    have hd := h.2
    rw [mfderiv_eq_fderiv] at hd
    change fderiv ℝ eta t 1 = V (eta t) at hd
    simpa only [fderiv_eq_smul_deriv, one_smul] using hd
  have hv : aAu j - aAu i ≠ 0 := by
    intro hz
    have h := congrArg (bEV b) (sub_eq_zero.mp hz)
    rw [cGJ, cGJ] at h
    exact hij (b.ind.injective h).symm
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv eta t ≠ 0 := by
    rw [(kH t ht).2]
    apply aO.fbz (awf F b)
      (ce0 F b hFi)
      (cyV F b hF) hv
    rw [c8k]
    exact htarget t ht
  have hzero (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hne : eta t ≠ gamma 0) :
      D.aLc Q.first Q.second W V (eta t) = 0 := by
    obtain ⟨p, hp, hpt⟩ := himage ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have hp0 : 0 < p := lt_of_le_of_ne hp.1 (by
      intro h
      exact hne (hpt.symm.trans (congrArg gamma h.symm)))
    have hpT : p < T := lt_of_le_of_ne hp.2 (by
      intro h
      exact hne (hpt.symm.trans ((congrArg gamma h).trans j6.symm)))
    have iaV : deriv gamma p ≠ 0 := by
      intro hz
      have hu := hunit p hp
      simp only [hz, map_zero] at hu
      norm_num at hu
    obtain ⟨phi, jw, d7c, hpd, heq⟩ :=
      uM0 hg j6 hinj ⟨hp0, hpT⟩ iaV
        (kH t (Ioo_subset_Icc_self ht)).1 hpt.symm
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
          (fun s hs => himage ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
        (hreg t (Ioo_subset_Icc_self ht))
    have hT : Qu ℝ W (eta t) := by
      have h := (fFM g F b hF hFi hij).contMDiffAt
        (F.open_target.mem_nhds (htarget t (Ioo_subset_Icc_self ht)))
      have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
      have hW' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ W (eta t) := by
        simpa only [trivializationAt_model_space_apply] using hh
      exact (contMDiffAt_iff_contDiffAt.mp hW').differentiableAt (by simp)
    apply oHs D Q.first Q.second hg ow
      (d7c.symm ▸ hp) (jw.of_le (by norm_cast)) hpd heq _ _ hT
    · rw [d7c]
      filter_upwards [isOpen_Ioo.mem_nhds (show p ∈ Ioo (0 : ℝ) T from ⟨hp0, hpT⟩)] with s hs
      exact hunit s (Ioo_subset_Icc_self hs)
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (kH s (Ioo_subset_Icc_self hs)).2.symm
  have hfinite : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ eta t = gamma 0}.Finite := by
    apply Set.Subsingleton.finite
    intro s hs t ht
    exact iaU hs.1 ht.1 (hs.2.trans ht.2.symm)
  unfold a31
  apply intervalIntegral.integral_zero_ae
  filter_upwards [hfinite.countable.ae_notMem volume, volume.ae_ne (1 : ℝ)] with t hnot h1 ht
  have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
  exact hzero t ⟨ht'.1, lt_of_le_of_ne ht'.2 h1⟩
    (fun heq => hnot ⟨⟨ht'.1.le, ht'.2⟩, heq⟩)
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
theorem uHp
    {alpha beta : ℝ → d6}
    (ha : Qm ℝ ∞ alpha) (hb : Qm ℝ ∞ beta)
    {A0 A B B1 c : ℝ} (haA : A0 < A) (hBb : B < B1) (hc : 0 < c)
    (hai : InjOn alpha (Icc A0 A)) (hbi : InjOn beta (Icc B B1))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    (nZ : ∀ s ∈ Icc A0 A, ∀ t ∈ Icc B B1,
      alpha s = beta t → s = A ∧ t = B)
    (ffc : ∀ t ∈ Ioo A0 A, deriv alpha t ≠ 0)
    (ffd : ∀ t ∈ Ioo B B1, deriv beta t ≠ 0)
    {K U V : Set d6} (hK : Qc K) (hpK : alpha A ∉ K)
    (cHL : ∀ t ∈ Ioo A0 A, alpha t ∉ K)
    (cAb : ∀ t ∈ Ioo B B1, beta t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc A0 A ∪ beta '' Icc B B1 ∪ K)
    (hfV : frontier V = frontier U) :
    ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧
      (∀ t ∈ Ioo A0 A, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        alpha t + r • (sigma • ajJ (deriv alpha t)) ∈ U) ∧
      ∀ t ∈ Ioo B B1, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        beta t + r • (sigma • ajJ (deriv beta t)) ∈ U := by
  have hKA : Qc (beta '' Icc B B1 ∪ K) :=
    (isCompact_Icc.image hb.continuous).union hK
  have hKB : Qc (alpha '' Icc A0 A ∪ K) :=
    (isCompact_Icc.image ha.continuous).union hK
  have oFm (s : ℝ) (hs : s ∈ Ioo A0 A) : alpha s ∉ beta '' Icc B B1 ∪ K := by
    rintro (⟨t, ht, heq⟩ | hp)
    · exact hs.2.ne (nZ s (Ioo_subset_Icc_self hs) t ht heq.symm).1
    · exact cHL s hs hp
  have uHq (t : ℝ) (ht : t ∈ Ioo B B1) : beta t ∉ alpha '' Icc A0 A ∪ K := by
    rintro (⟨s, hs, heq⟩ | hp)
    · exact ht.1.ne' (nZ s hs t (Ioo_subset_Icc_self ht) heq).2
    · exact cAb t ht hp
  have bkB : frontier U = alpha '' Icc A0 A ∪ (beta '' Icc B B1 ∪ K) := by
    rw [cW, union_assoc]
  have a6D : frontier U = beta '' Icc B B1 ∪ (alpha '' Icc A0 A ∪ K) := by
    rw [cW]
    ac_rfl
  obtain ⟨sigma, oO, gvK⟩ := h9R
    ha haA hai ffc hKA oFm hU hV hUV bkB hfV
  rcases oO with rfl | rfl
  · have uHr : ∀ t ∈ Ioo A0 A, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        alpha t + r • ajJ (deriv alpha t) ∈ U := by
      simpa only [one_smul] using gvK
    refine ⟨1, Or.inl rfl, gvK, ?_⟩
    simpa only [one_smul] using oFn
      ha hb haA hBb hc hai hbi j6 hreg aks nZ ffc ffd
      hK hpK cAb hU hV hUV cW hfV uHr
  · obtain ⟨tau, kB, oFo⟩ := h9R
      ha haA hai ffc hKA oFm hV hU hUV.symm (hfV.trans bkB) hfV.symm
    have uHs : ∀ t ∈ Ioo A0 A, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        alpha t + r • ajJ (deriv alpha t) ∈ V := by
      rcases kB with rfl | rfl
      · simpa only [one_smul] using oFo
      · exfalso
        have hp : (A0 + A) / 2 ∈ Ioo A0 A := ⟨by linarith, by linarith⟩
        obtain ⟨r, hrU, hrV⟩ := ((gvK _ hp).and (oFo _ hp)).exists
        exact disjoint_left.mp hUV hrU hrV
    have uHt := oFn
      ha hb haA hBb hc hai hbi j6 hreg aks nZ ffc ffd
      hK hpK cAb hV hU hUV.symm (hfV.trans cW) hfV.symm uHs
    obtain ⟨h9S, ffj, oFp⟩ := h9R
      hb hBb hbi ffd hKB uHq hU hV hUV a6D hfV
    rcases ffj with rfl | rfl
    · exfalso
      have hp : (B + B1) / 2 ∈ Ioo B B1 := ⟨by linarith, by linarith⟩
      obtain ⟨r, hrU, hrV⟩ := ((oFp _ hp).and (uHt _ hp)).exists
      exact disjoint_left.mp hUV (by simpa only [one_smul] using hrU) hrV
    · exact ⟨-1, Or.inr rfl, gvK, oFp⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
def eNR
    (N : ajz) (alpha l u : ℝ) : ℝ :=
  ∫ x in Ioo l u ∩
    {x | alpha < aD1 N.metric N.connection 1 x},
    aot N.metric 1 x
theorem uHE
    (N : ajz) (alpha l u : ℝ) :
    0 ≤ eNR N alpha l u :=
  integral_nonneg (fun _ => Real.sqrt_nonneg _)
theorem uHF
    (N : ajz) {alpha l u : ℝ} (hlu : l ≤ u) :
    alpha * eNR N alpha l u ≤
      aMs N.metric N.connection 1 l u := by
  let speed := aot N.metric 1
  let density := fun x => aD1 N.metric N.connection 1 x * speed x
  let Y := Ioo l u ∩
    {x | alpha < aD1 N.metric N.connection 1 x}
  have oM :=
    (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
  have hdensity :=
    dQa N (by norm_num : (1 : ℝ) ≠ 0)
  have h8T : IntegrableOn speed (Ioo l u) :=
    oM.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h8V : IntegrableOn density (Ioo l u) :=
    hdensity.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hY : Qv Y := measurableSet_Ioo.inter
    (isOpen_lt continuous_const
      (fKZ N
        (by norm_num : (1 : ℝ) ≠ 0))).measurableSet
  have hpoint : (∫ x in Y, alpha * speed x) ≤ ∫ x in Y, density x := by
    apply setIntegral_mono_on
      ((h8T.mono_set inter_subset_left).const_mul alpha)
      (h8V.mono_set inter_subset_left) hY
    intro x hx
    exact mul_le_mul_of_nonneg_right hx.2.le (Real.sqrt_nonneg _)
  have ajC : (∫ x in Y, density x) ≤ ∫ x in Ioo l u, density x := by
    apply setIntegral_mono_set h8V
    · exact Eventually.of_forall (fun x =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact Eventually.of_forall (fun _ hx => hx.1)
  rw [integral_const_mul] at hpoint
  change alpha * eNR N alpha l u ≤ _ at hpoint
  apply hpoint.trans
  calc
    (∫ x in Y, density x) ≤ ∫ x in Ioo l u, density x := ajC
    _ = ∫ x in Ioc l u, density x := setIntegral_congr_set Ioo_ae_eq_Ioc
    _ = aMs N.metric N.connection 1 l u := by
      rw [aMs, intervalIntegral.integral_of_le hlu]
theorem uHG
    (N : ajz) {delta r alpha l u : ℝ}
    (hdelta : 0 < delta) (hr : 0 < r) (hlu : l ≤ u)
    (uj : aki N.metric 1 l u = r)
    (p8 : u ≤ l + acA) (aqn : N.bdL delta r)
    (aal : 100 * delta / r ≤ alpha) :
    eNR N alpha l u < r / 100 := by
  have h8W :
      aMs N.metric N.connection 1 l u < delta :=
    aqn l u hlu p8 (by rw [uj])
  have jg := mul_le_mul_of_nonneg_right aal
    (uHE N alpha l u)
  have clG :=
    (jg.trans
      (uHF N hlu)).trans_lt h8W
  have xg : 0 < 100 * delta / r := by positivity
  have heq : delta = (100 * delta / r) * (r / 100) := by
    field_simp [hr.ne']
  apply (mul_lt_mul_iff_right₀ xg).mp
  exact clG.trans_eq heq
theorem uHH
    (N : ajz) {l u : ℝ} {S : Set ℝ} (hS : Qv S)
    (hsub : S ⊆ Icc l u) {height : ℝ → ℝ} (hh : Measurable height)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (aeW : ENNReal.ofReal (c ^ 2) *
      (∫⁻ s in S, ENNReal.ofReal (aot N.metric 1 s) *
        ENNReal.ofReal (height s)) ≤ ENNReal.ofReal (aAU N.metric)) :
    dmV N S height R ≤
      aAU N.metric / (c ^ 2 * R) := by
  let A := S ∩ {s | R ≤ height s}
  let speed := aot N.metric 1
  have hA : Qv A := hS.inter (measurableSet_le measurable_const hh)
  have oM :=
    (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
  have ld5 : IntegrableOn speed A :=
    oM.integrableOn_Icc.mono_set (inter_subset_left.trans hsub)
  have hnonneg : 0 ≤ᵐ[volume.restrict A] speed :=
    Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
  have j8 : ENNReal.ofReal R * (∫⁻ s in A, ENNReal.ofReal (speed s)) ≤
      ∫⁻ s in S, ENNReal.ofReal (speed s) * ENNReal.ofReal (height s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (setLIntegral_mono' hA (fun s hs => ?_)).trans
      (lintegral_mono_set inter_subset_left)
    rw [mul_comm]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hs.2)
  have aqO :=
    (mul_le_mul' (le_refl (ENNReal.ofReal (c ^ 2))) j8).trans aeW
  rw [← ofReal_integral_eq_lintegral_ofReal ld5 hnonneg] at aqO
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top aqO
  have ld6 : 0 ≤ aAU N.metric := by
    rw [ld7]
    exact ENNReal.toReal_nonneg
  have uj : 0 ≤ ∫ s in A, speed s :=
    integral_nonneg (fun _ => Real.sqrt_nonneg _)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c),
    ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal uj,
    ENNReal.toReal_ofReal ld6] at hreal
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hc) hR)).mpr
  change (∫ s in A, speed s) * (c ^ 2 * R) ≤ aAU N.metric
  nlinarith only [hreal]
theorem uHI
    (N : ajz) {l u : ℝ} {S : Set ℝ} (hS : Qv S)
    (hsub : S ⊆ Icc l u) {height : ℝ → ℝ} (hh : Measurable height)
    {c R r : ℝ} (hc : 0 < c) (hR : 0 < R) (hr : 0 < r)
    (aeW : ENNReal.ofReal (c ^ 2) *
      (∫⁻ s in S, ENNReal.ofReal (aot N.metric 1 s) *
        ENNReal.ofReal (height s)) ≤ ENNReal.ofReal (aAU N.metric))
    (cQ : aAU N.metric < c ^ 2 * R * (r / 10)) :
    dmV N S height R < r / 10 := by
  have hbound := uHH N hS hsub hh hc hR aeW
  have jg : 0 < c ^ 2 * R := mul_pos (sq_pos_of_pos hc) hR
  have uHJ : 0 < r / 10 := div_pos hr (by norm_num)
  have hdiv : aAU N.metric / (c ^ 2 * R) < r / 10 := by
    apply (div_lt_iff₀ jg).mpr
    nlinarith only [cQ, uHJ]
  exact hbound.trans_lt hdiv
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
private theorem oHZ
    (G : RiemannianMetric 2 d6)
    {normal : ℝ → d6} {u : ℝ × ℝ → d6}
    (j6 : ∀ z : ℝ × ℝ, ∃ epsilon : ℝ, 0 < epsilon ∧
      ∃ gamma : ℝ → d6,
        G.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
        gamma 0 = r9 1 z.1 ∧
        Qs gamma (z.2 • normal z.1) 0 ∧ gamma 1 = u z)
    {a lo hi : ℝ} (hzero : (0 : ℝ) ∈ Ioo lo hi)
    {gamma : ℝ → d6} (kN : G.og gamma (Ioo lo hi))
    (oC : gamma 0 = r9 1 a)
    (hderiv : Qs gamma (normal a) 0) :
    G.og (fun t => u (a, t)) (Ioo lo hi) := by
  intro t ht
  obtain ⟨p, q, w, hlocal⟩ := kN t ht
  refine ⟨p, q, w, ?_⟩
  filter_upwards [hlocal, isOpen_Ioo.mem_nhds ht] with r hr hrI
  exact ⟨(oEz G j6 hzero kN oC hderiv hrI).trans
    hr.1, hr.2⟩
theorem uOq
    (G : RiemannianMetric 2 d6)
    {normal : ℝ → d6} {u : ℝ × ℝ → d6}
    (hnormal : Qm ℝ ∞ normal)
    (j6 : ∀ z : ℝ × ℝ, ∃ epsilon : ℝ, 0 < epsilon ∧
      ∃ gamma : ℝ → d6,
        G.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
        gamma 0 = r9 1 z.1 ∧
        Qs gamma (z.2 • normal z.1) 0 ∧ gamma 1 = u z)
    (a : ℝ) :
    ∃ S : Set ℝ, ∃ delta : ℝ, IsOpen S ∧ a ∈ S ∧ 0 < delta ∧
      ∀ s ∈ S, G.og (fun t => u (s, t)) (Ioo (-delta) 1) := by
  let A : ajz := ⟨G, G.a6k⟩
  obtain ⟨S, delta, phase, hS, ha, hdelta, _, oC, an1, ow, _⟩ :=
    uOp A (bqB 1) hnormal a
  refine ⟨S, delta, hS, ha, hdelta, ?_⟩
  intro s hs
  have hz : (0 : ℝ) ∈ Ioo (-delta) delta := ⟨by linarith, hdelta⟩
  have lgG : (phase (s, 0)).1 = r9 1 s :=
    congrArg Prod.fst (oC s hs)
  have uOr : Qs (fun t => (phase (s, t)).1) (normal s) 0 := by
    have h : Qs (fun t => (phase (s, t)).1) (phase (s, 0)).2 0 := by
      simpa [aMY] using (an1 s hs 0 hz).hasFDerivAt.fst.hasDerivAt
    rw [show (phase (s, 0)).2 = normal s from congrArg Prod.snd (oC s hs)] at h
    exact h
  have abH := oHZ G j6 hz (ow s hs) lgG uOr
  obtain ⟨epsilon, hepsilon, gamma, kN, axj, uOs, _⟩ := j6 (s, 1)
  have mo := oHZ G j6
    (show (0 : ℝ) ∈ Ioo (-epsilon) (1 + epsilon) from ⟨by linarith, by linarith⟩)
    kN axj (by simpa only [one_smul] using uOs)
  intro t ht
  by_cases hlt : t < 0
  · exact abH t ⟨ht.1, hlt.trans hdelta⟩
  · exact mo t ⟨by linarith [le_of_not_gt hlt], by linarith [ht.2]⟩
theorem uOt
    (N : ajz) (G : RiemannianMetric 2 d6)
    (hG : ∀ p ∈ ap4,
      G.jd =ᶠ[𝓝 p] N.metric.jd)
    {normal : ℝ → d6} {u : ℝ × ℝ → d6}
    (hnormal : Qm ℝ ∞ normal) (hu : Qm ℝ ∞ u)
    (j6 : ∀ z : ℝ × ℝ, ∃ epsilon : ℝ, 0 < epsilon ∧
      ∃ gamma : ℝ → d6,
        G.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
        gamma 0 = r9 1 z.1 ∧
        Qs gamma (z.2 • normal z.1) 0 ∧ gamma 1 = u z)
    {a b : ℝ} (hb : b < 1)
    (himage : ∀ t ∈ Icc (0 : ℝ) b, u (a, t) ∈ ap4) :
    ∃ S I : Set ℝ, IsOpen S ∧ IsOpen I ∧ a ∈ S ∧ Icc (0 : ℝ) b ⊆ I ∧
      Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ u (S ×ˢ I) ∧
      ∀ s ∈ S, N.metric.og (fun t => u (s, t)) I := by
  obtain ⟨S0, delta, hS0, ha0, hdelta, ow⟩ :=
    uOq G hnormal j6 a
  have hJsub : Icc (0 : ℝ) b ⊆ Ioo (-delta) 1 :=
    fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt hb⟩
  obtain ⟨S, I, hS, hI, ha, hsub, hIJ, d7⟩ :=
    uIu N G hG hu.continuous isOpen_Ioo hJsub himage
  refine ⟨S ∩ S0, I, hS.inter hS0, hI, ⟨ha, ha0⟩, hsub,
    (contMDiff_iff_contDiff.mpr hu).contMDiffOn, ?_⟩
  intro s hs
  exact leT G N.metric
    (fun t ht => ow s hs.2 t (hIJ ht)) (fun t ht => d7 s hs.1 t ht)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
namespace PoincareMT
theorem uMI
    (N : ajz) {alpha R : ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (bai : E ⊆ Icc (0 : ℝ) acA)
    {height : ℝ → ℝ} (hh : Measurable height) :
    let X := Ico (0 : ℝ) acA ∩
      {s | aD1 N.metric N.connection 1 s ≤ alpha}
    let S := X \ E
    aki N.metric 1 0 acA -
        feQ N alpha -
        (∫ s in E, aot N.metric 1 s) -
        dmV N S height R ≤
      ∫ s in S ∩ {s | height s < R}, aot N.metric 1 s := by
  let speed := aot N.metric 1
  let B := Ico (0 : ℝ) acA
  let Y := {s | alpha < aD1 N.metric N.connection 1 s}
  let X := B ∩ {s | aD1 N.metric N.connection 1 s ≤ alpha}
  let S := X \ E
  have oM : Continuous speed :=
    (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
  have hY : MeasurableSet Y := (isOpen_lt continuous_const
    (fKZ N (by norm_num : (1 : ℝ) ≠ 0))).measurableSet
  have hXB : X ⊆ B := inter_subset_left
  have hBI : B ⊆ Icc (0 : ℝ) acA := Ico_subset_Icc_self
  have bLc : B \ Y = X := by
    ext s
    simp only [Y, X, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_lt]
  have tW : (∫ s in B ∩ Y, speed s) = feQ N alpha := by
    apply setIntegral_congr_set
    exact Ico_ae_eq_Ioc.inter (ae_eq_refl Y)
  have kL : (∫ s in B, speed s) = aki N.metric 1 0 acA := by
    change (∫ s in Ico (0 : ℝ) acA, speed s) = ∫ s in (0 : ℝ)..acA, speed s
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ acA from Real.two_pi_pos.le)]
    exact setIntegral_congr_set Ico_ae_eq_Ioc
  have ld4 := integral_inter_add_sdiff (μ := volume) (s := B) hY
    (oM.integrableOn_Icc.mono_set hBI)
  rw [bLc, tW, kL] at ld4
  have uHD := integral_inter_add_sdiff (μ := volume) (s := X) hE
    (oM.integrableOn_Icc.mono_set (hXB.trans hBI))
  have hremove : (∫ s in X ∩ E, speed s) ≤ ∫ s in E, speed s := by
    apply setIntegral_mono_set (oM.integrableOn_Icc.mono_set bai)
      (Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
    exact Eventually.of_forall (fun _ hs => hs.2)
  have atN : MeasurableSet {s | R ≤ height s} := measurableSet_le measurable_const hh
  have fLw := integral_inter_add_sdiff (μ := volume) (s := S) atN
    (oM.integrableOn_Icc.mono_set (sdiff_subset.trans (hXB.trans hBI)))
  have b9l : S \ {s | R ≤ height s} = S ∩ {s | height s < R} := by
    ext s
    simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_le]
  change (∫ s in S ∩ {s | R ≤ height s}, speed s) +
    (∫ s in S \ {s | R ≤ height s}, speed s) = ∫ s in S, speed s at fLw
  rw [b9l] at fLw
  change dmV N S height R +
    (∫ s in S ∩ {s | height s < R}, speed s) = ∫ s in S, speed s at fLw
  change aki N.metric 1 0 acA -
      feQ N alpha - (∫ s in E, speed s) -
      dmV N S height R ≤
    ∫ s in S ∩ {s | height s < R}, speed s
  linarith
theorem uGv
    (N : ajz) {delta r alpha R : ℝ}
    (hdelta : 0 < delta) (aGb : delta < 1 / 100) (hr : 0 < r)
    (fO : r < aki N.metric 1 0 acA)
    (aqn : N.bdL delta r) (aal : 100 * delta / r ≤ alpha)
    {E : Set ℝ} (hE : Qv E) (bai : E ⊆ Icc (0 : ℝ) acA)
    {height : ℝ → ℝ} (hh : Measurable height)
    (hfocus : (∫ s in E, aot N.metric 1 s) <
      3 * aki N.metric 1 0 acA / 50)
    (aeW : dmV N
        ((Ico (0 : ℝ) acA ∩
          {s | aD1 N.metric N.connection 1 s ≤ alpha}) \ E) height R <
      aki N.metric 1 0 acA / 10) :
    (3 / 4 : ℝ) * aki N.metric 1 0 acA <
      (1 - delta) *
        ∫ s in ((Ico (0 : ℝ) acA ∩
          {s | aD1 N.metric N.connection 1 s ≤ alpha}) \ E) ∩
            {s | height s < R}, aot N.metric 1 s := by
  have acn := oDo N hdelta hr fO aqn aal
  have b0R := uMI N hE bai hh
    (alpha := alpha) (R := R)
  dsimp only at b0R
  let L := aki N.metric 1 0 acA
  let Z := ((Ico (0 : ℝ) acA ∩
    {s | aD1 N.metric N.connection 1 s ≤ alpha}) \ E) ∩
      {s | height s < R}
  have hL : 0 < L := hr.trans fO
  have hZ : (41 / 50 : ℝ) * L < ∫ s in Z, aot N.metric 1 s := by
    dsimp only [L, Z]
    linarith
  have mo : 0 < 1 - delta := by linarith
  have jg := mul_lt_mul_of_pos_left hZ mo
  have aB6 : (3 / 4 : ℝ) < (1 - delta) * (41 / 50) := by linarith
  have abK := mul_lt_mul_of_pos_right aB6 hL
  change (3 / 4 : ℝ) * L < (1 - delta) * ∫ s in Z, aot N.metric 1 s
  nlinarith only [jg, abK]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Euclidean aPG
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin (n + 1))
local instance : Qj (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qr ℝ (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qj (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qr ℝ (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qj
    (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qr ℝ
    (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem lbd {E : Type*} [Qj E]
    {ι : Type*} [Finite ι] {K : Set Plane} (hK : Qc K)
    {f : ι → Plane → E} (hf : ∀ i, Qq (f i) K) :
    ∃ C : ℝ, ∀ i z, z ∈ K → ‖f i z‖ ≤ C := by
  let := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_pi.mpr hf)
  exact ⟨C, fun i z hz => (norm_le_pi_norm (fun j => f j z) i).trans (hC z hz)⟩
private theorem oCp {E : Type*} [Qj E] [Qr ℝ E]
    {O : Set Plane} (hO : IsOpen O) {u U : Plane → E} (heq : EqOn U u O) :
    EqOn (fderiv ℝ U) (fderiv ℝ u) O := by
  intro z hz
  have h : U =ᶠ[𝓝 z] u := mem_of_superset (hO.mem_nhds hz) heq
  exact h.fderiv_eq
theorem uy8
    {K W0 W1 W2 W3 O : Set Plane} {T : Set Target}
    (hK : Qc K) (hKD : UniqueDiffOn ℝ K)
    (hW0 : IsOpen W0) (jws : Qc (closure W0))
    (hWK : W0 ∩ {z : Plane | 0 ≤ z 0} ⊆ K)
    (hW1 : IsOpen W1) (lbb : Qc (closure W1)) (h10 : closure W1 ⊆ W0)
    (hW2 : IsOpen W2) (jwt : Qc (closure W2)) (h21 : closure W2 ⊆ W1)
    (hW3 : IsOpen W3) (lbc : Qc (closure W3)) (h32 : closure W3 ⊆ W2)
    (hO : IsOpen O) (hOc : Qc (closure O)) (hconv : Convex ℝ O)
    (hOH : O ⊆ Half) (hO3 : closure O ⊆ W3) (hT : IsOpen T)
    {u : Plane → Target}
    {B : Fin (n + 1) → Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    (hc : Ql ℝ 1 u K) (hs : Ql ℝ ∞ u (W0 ∩ Half))
    (hu : ∀ j, ac4 2 2 (fun z => u z j) (W0 ∩ Half))
    (hB : ∀ j, Ql ℝ 2 (B j) T) (huT : MapsTo u K T)
    (hn : ∀ z ∈ K, z 0 = 0 →
      (fderivWithin ℝ u K z (EuclideanSpace.single 0 1)) 0 = 0)
    (ht : ∀ j : Fin (n + 1), j ≠ 0 → ∀ z ∈ K, z 0 = 0 → u z j = 0)
    (heq : ∀ j z, z ∈ W0 ∩ Half →
      -(∑ i : Fin 2, (fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) j) =
      cz6 (B j) u (fun i => bSI i u) z) :
    Ql ℝ 2 u (closure O) := by
  have hS0 : IsOpen (W0 ∩ Half) := hW0.inter ayw
  have hSK : W0 ∩ Half ⊆ K := by
    intro z hz
    exact hWK ⟨hz.1, (show 0 < z 0 from hz.2).le⟩
  obtain ⟨U, hUc, hU⟩ := k87 hK.isClosed hc.continuousOn
  have hUS : EqOn U u (W0 ∩ Half) := hU.mono hSK
  have hUD : EqOn (fderiv ℝ U) (fderiv ℝ u) (W0 ∩ Half) := oCp hS0 hUS
  have uy9 : EqOn (fderiv ℝ (fderiv ℝ U)) (fderiv ℝ (fderiv ℝ u)) (W0 ∩ Half) :=
    oCp hS0 hUD
  have hUs : Ql ℝ ∞ U (W0 ∩ Half) := hs.congr hUS
  have hUh (j : Fin (n + 1)) : ac4 2 2 (fun z => U z j) (W0 ∩ Half) := by
    apply (bu0 (by norm_num) hS0 ?_).mpr (hu j)
    filter_upwards [ae_restrict_mem hS0.measurableSet] with z hz
    exact congrArg (fun y => y j) (hUS hz)
  have ars (z : Plane) (hz : z ∈ W0 ∩ Half) :
      fderiv ℝ U z = fderivWithin ℝ u K z := by
    rw [hUD hz, fderivWithin_of_mem_nhds (mem_of_superset (hS0.mem_nhds hz) hSK)]
  have hDC : Qq (fderivWithin ℝ u K) K := hc.continuousOn_fderivWithin hKD le_rfl
  let d : Plane → ℝ := fun z => (fderivWithin ℝ u K z (EuclideanSpace.single 0 1)) 0
  have hdc : Qq d K :=
    (EuclideanSpace.proj 0).continuous.comp_continuousOn (hDC.clm_apply continuousOn_const)
  let dK : C(K, ℝ) := ⟨fun z => d z, continuousOn_iff_continuous_domRestrict.mp hdc⟩
  obtain ⟨v, hv⟩ := dK.exists_restrict_eq hK.isClosed
  have hvK : EqOn v d K := fun z hz => ContinuousMap.congr_fun hv ⟨z, hz⟩
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hDC
  obtain ⟨C0, hC0⟩ := lbd hK
    (fun j => (hB j).continuousOn.comp hc.continuousOn huT)
  have hDB (j : Fin (n + 1)) : Ql ℝ 1 (fderiv ℝ (B j)) T :=
    (hB j).fderiv_of_isOpen hT (by norm_num)
  obtain ⟨C1, hC1⟩ := lbd hK
    (fun j => (hDB j).continuousOn.comp hc.continuousOn huT)
  obtain ⟨C2, hC2⟩ := lbd hK
    (fun j => ((hDB j).continuousOn_fderiv_of_isOpen hT le_rfl).comp hc.continuousOn huT)
  have hreg : Ql ℝ 2 U (closure O) := by
    apply uyM hW0 jws hW1 lbb h10
      hW2 jwt h21 hW3 lbc h32 hO hOc hconv hOH hO3 hT hUc hUs hUh hB
    · intro z hz
      rw [hUS hz]
      exact huT (hSK hz)
    · intro j z hz
      rw [hUS hz]
      exact hC0 j z (hSK hz)
    · intro j z hz
      rw [hUS hz]
      exact hC1 j z (hSK hz)
    · intro j z hz
      rw [hUS hz]
      exact hC2 j z (hSK hz)
    · intro i z hz
      change ‖fderiv ℝ U z (EuclideanSpace.single i 1)‖ ≤ A
      rw [ars z hz]
      calc
        _ ≤ ‖fderivWithin ℝ u K z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          (fderivWithin ℝ u K z).le_opNorm _
        _ = ‖fderivWithin ℝ u K z‖ := by simp
        _ ≤ A := hA z (hSK hz)
    · exact v.continuous
    · intro z hz hz0
      have hzK := hWK ⟨hz, by simp [hz0]⟩
      exact (hvK hzK).trans (hn z hzK hz0)
    · intro z hz
      rw [hvK (hSK hz)]
      change (fderivWithin ℝ u K z (EuclideanSpace.single 0 1)) 0 =
        (fderiv ℝ U z (EuclideanSpace.single 0 1)) 0
      rw [ars z hz]
    · intro j hj z hz hz0
      have hzK := hWK ⟨hz, by simp [hz0]⟩
      rw [hU hzK]
      exact ht j hj z hzK hz0
    · intro j z hz
      simpa only [uy9 hz, cz6, bSI, hUD hz, hUS hz]
        using heq j z hz
  apply hreg.congr
  have hOK : O ⊆ K := by
    intro z hz
    apply hSK
    refine ⟨?_, hOH hz⟩
    have hz3 := hO3 (subset_closure hz)
    have hz2 := h32 (subset_closure hz3)
    have hz1 := h21 (subset_closure hz2)
    exact h10 (subset_closure hz1)
  intro z hz
  exact (hU (closure_minimal hOK hK.isClosed hz)).symm
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Topology ContDiff Manifold
namespace PoincareMT
variable {M : Type*} [Qb M] [Qd lQ M]
  [Qg (𝓡 3) ∞ M]
omit [Qg (𝓡 3) ∞ M] in
theorem osx {J : Set ℝ} (hJ : IsOpen J)
    (c : ℝ → ℝ → M)
    (hc : Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun z => c z.2 z.1) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun x => c x t) := by
  intro x
  have h := hc.contMDiffAt (x := (t, x))
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hs : Qm ℝ ∞ (fun y : ℝ => (t, y)) := contDiff_const.prodMk contDiff_id
  exact (h.comp x hs.contMDiff.contMDiffAt).of_le (by simp)
theorem t9z {J : Set ℝ} (hJ : IsOpen J)
    (c : ℝ → ℝ → M)
    (hc : Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun z => c z.2 z.1) (J ×ˢ univ))
    (hp : ∀ t ∈ J, ∀ x, c (x + c9) t = c x t)
    (fallback : yW (M := M)) :
    ∃ loops : ℝ → yW (M := M),
      ∀ t ∈ J, ∀ x, qo (loops t) x = c x t := by
  classical
  let loops (t : ℝ) : yW (M := M) :=
    if ht : t ∈ J then
      jt9 (fun x => c x t) (osx hJ c hc ht) (hp t ht)
    else fallback
  refine ⟨loops, ?_⟩
  intro t ht x
  simp only [loops, dif_pos ht]
  exact k5Z _ _ _ x
set_option maxHeartbeats 600000 in
theorem t9A
    {a b : ℝ} (F : bY 3 M (Icc a b))
    {J : Set ℝ} (hJ : IsOpen J) (c : ℝ → ℝ → M)
    (hc : Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun z => c z.2 z.1) (J ×ˢ univ))
    (ad5 : ∀ t ∈ J, ∀ x,
      jV (n := 3) (fun y => c y t) x ≠ 0 ∧
      jV (n := 3) (fun q => c x q) t = adK F c t x)
    (loops : ℝ → yW (M := M))
    (heq : ∀ t ∈ J, ∀ x, qo (loops t) x = c x t)
    (aAc : ∀ t ∈ J, Nonempty (aok (F.metric t) (loops t))) :
    ∃ L : bFj F J, L.loops = loops ∧
      ∀ t ∈ J, ∀ x, jV (n := 3) (fun q => qo (L.loops q) x) t =
        adK F (fun y q => qo (L.loops q) y) t x := by
  have hs (t : ℝ) (ht : t ∈ J) : qo (loops t) = fun y => c y t :=
    funext (heq t ht)
  have hswap : Qm ℝ ∞ (fun z : ℝ × ℝ => (z.2, z.1)) :=
    contDiff_snd.prodMk contDiff_fst
  let L : bFj F J := {
    loops := loops
    aoa := (hc.comp hswap.contMDiff.contMDiffOn
      (fun z hz => ⟨hz.2, mem_univ _⟩)).congr
        (fun z hz => heq z.2 hz.2 z.1)
    immersed := fun t ht x => by rw [hs t ht]; exact (ad5 t ht x).1
    filled := aAc }
  refine ⟨L, rfl, ?_⟩
  intro t ht x
  have htime : (fun q => qo (loops q) x) =ᶠ[𝓝 t] (fun q => c x q) := by
    filter_upwards [hJ.mem_nhds ht] with q hq
    exact heq q hq x
  have hv : jV (n := 3) (fun q => qo (loops q) x) t =
      jV (n := 3) (fun q => c x q) t := by
    exact congrArg (fun D : ℝ →L[ℝ] lQ => D 1)
      (htime.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  change jV (n := 3) (fun q => qo (loops q) x) t = _
  rw [hv, (ad5 t ht x).2]
  let curvature (f : ℝ → M) : lQ :=
    ((F.metric t).cV (f x) (jV f x))⁻¹ •
      adf (F.connection t) f
        (fun y => ((F.metric t).cV (f y) (jV f y))⁻¹ •
          jV f y) x
  exact congrArg curvature (hs t ht).symm
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT
open aaI.Bootstrap
private noncomputable def eMC (n : ℕ) :
    Jet ℝ (csE n) 2 →L[ℝ] dmm n where
  toFun z := (z 0 (fun _ => 1), z 1 (fun _ => 1), z 2 (fun _ => 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    exact ((continuous_eval_const (fun _ => 1)).comp (continuous_apply 0)).prodMk
      (((continuous_eval_const (fun _ => 1)).comp (continuous_apply 1)).prodMk
        ((continuous_eval_const (fun _ => 1)).comp (continuous_apply 2)))
private theorem k57 {n : ℕ}
    (Y : ℝ × ℝ → csE n) (z : ℝ × ℝ) :
    eMC n (ah6 2 Y z) =
      (Y z, deriv (fun x => Y (z.1, x)) z.2,
        deriv (deriv (fun x => Y (z.1, x))) z.2) := by
  change (iteratedDeriv 0 (fun x => Y (z.1, x)) z.2,
    iteratedDeriv 1 (fun x => Y (z.1, x)) z.2,
    iteratedDeriv 2 (fun x => Y (z.1, x)) z.2) = _
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] {a b : ℝ} {F : bY n M (Icc a b)}
private theorem uam {κ : Type*} {circumference : κ → ℝ}
    (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k)) (p : M)
    {r s : ℝ} (hsub : Icc r s ⊆ Ioo a b) {K : Set M}
    (hKs : K ⊆ (chartAt (Qa ℝ (Fin n)) p).source)
    (m : ℕ)
    (hv : ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      ‖iteratedFDeriv ℝ m (oc (P k).flow (c k) t) x‖ ≤ B)
    (hf : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s → (c k x t).1 ∈ K →
      ‖iteratedFDeriv ℝ m (dAa (P k) (c k) p j t) x‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s → (c k x t).1 ∈ K →
      ‖iteratedFDeriv ℝ m (fun y => bft (P k) (c k) p (t, y)) x‖ ≤ B := by
  let E := Qa ℝ (Fin n)
  let L : ((E × ℝ) × (ℝ × (E × ℝ))) →L[ℝ] csE n :=
    { toFun := fun z => (z.1.2, (z.1.1, (z.2.1, z.2.2.2)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  obtain ⟨A, hA, ha⟩ := hv
  obtain ⟨B, hB, hb⟩ := hf 0
  obtain ⟨C, hC, hcB⟩ := hf 1
  refine ⟨‖L‖ * max B (max A C), mul_nonneg (norm_nonneg _)
    (hB.trans (le_max_left _ _)), ?_⟩
  intro k t x ht hx
  have h0 := k58 (P k) (c k) (hc k) p 0
    (hsub ht) (hKs hx)
  have h1 := k58 (P k) (c k) (hc k) p 1
    (hsub ht) (hKs hx)
  have oM : Qp ℝ ∞ (oc (P k).flow (c k) t) x :=
    ((oY.bqj (P k).flow (c k) (hc k)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, hsub ht⟩)).contDiffAt
  let f : ℝ → (E × ℝ) × (ℝ × (E × ℝ)) := fun y =>
    (dAa (P k) (c k) p 0 t y,
      oc (P k).flow (c k) t y, dAa (P k) (c k) p 1 t y)
  have bB3 : (fun y => bft (P k) (c k) p (t, y)) = L ∘ f := rfl
  rw [bB3]
  apply (L.norm_iteratedFDeriv_comp_left (h0.prodMk (oM.prodMk h1))
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [iteratedFDeriv_prodMk h0 (oM.prodMk h1)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m), ContinuousMultilinearMap.opNorm_prod,
    iteratedFDeriv_prodMk oM h1
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m), ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hb k t x ht hx) (max_le_max (ha k t x ht) (hcB k t x ht hx))
omit [T2Space M] in
private theorem uan {κ : Type*} {circumference : κ → ℝ}
    (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point) (p : M) {r s bCw : ℝ}
    (hsub : Icc r s ⊆ Ioo a b) (b0I : 0 < bCw)
    {K : Set M} (hK : Qc K)
    (hKs : K ⊆ (chartAt (Qa ℝ (Fin n)) p).source)
    (S : κ → Set (ℝ × ℝ))
    (hS : ∀ k z, z ∈ S k → z.1 ∈ Icc r s ∧ (c k z.2 z.1).1 ∈ K)
    (hv : ∀ k z, z ∈ S k → bCw ≤ oc (P k).flow (c k) z.1 z.2)
    (ag1 : ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ k z, z ∈ S k →
      ‖iteratedFDeriv ℝ m (fun x => bft (P k) (c k) p (z.1, x)) z.2‖ ≤ B)
    (j : ℕ) :
    ∃ C : Set (Jet ℝ (csE n) (2 + j)), Qc C ∧
      C ⊆ (aR2 2 j) ⁻¹'
        (eMC n ⁻¹' eMD (a := a) (b := b) p) ∧
      ∀ k, MapsTo (ah6 (2 + j) (bft (P k) (c k) p)) (S k) C := by
  classical
  let V := csE n
  let e := chartAt (Qa ℝ (Fin n)) p
  have hH : Qc (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  choose B hB hb using ag1
  let T : Jet ℝ V (2 + j) → V := fun z => (eMC n (aR2 2 j z)).1
  have hT : Qo T :=
    continuous_fst.comp ((eMC n).continuous.comp (aR2 2 j).continuous)
  let D : Set V := Icc r s ×ˢ ((e '' K) ×ˢ (Ici bCw ×ˢ univ))
  have hD : IsClosed D := isClosed_Icc.prod (hH.isClosed.prod (isClosed_Ici.prod isClosed_univ))
  let C : Set (Jet ℝ V (2 + j)) :=
    {z | ∀ l : Fin (2 + j + 1), z l ∈ Metric.closedBall 0 (B l)} ∩ T ⁻¹' D
  have hball (l : Fin (2 + j + 1)) :
      Qc (Metric.closedBall (0 : ℝ [×(l : ℕ)]→L[ℝ] V) (B l)) := by
    have h := (isCompact_closedBall (0 : V) (B l)).image
      (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (l : ℕ)) V).continuous
    simpa only [LinearIsometryEquiv.image_closedBall, map_zero] using h
  have hC : Qc C :=
    (isCompact_pi_infinite hball).inter_right (hD.preimage hT)
  refine ⟨C, hC, ?_, ?_⟩
  · intro z hz
    have hvalue : T z ∈ D := hz.2
    obtain ⟨q, hq, heq⟩ := hvalue.2.1
    refine ⟨hsub hvalue.1, ?_, b0I.trans_le hvalue.2.2.1⟩
    change (T z).2.1 ∈ e.target
    rw [← heq]
    exact e.map_source (hKs hq)
  · intro k z hz
    constructor
    · intro l
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hb l k z hz
    · change T (ah6 (2 + j) (bft (P k) (c k) p) z) ∈ D
      dsimp only [T]
      rw [dAb, k57]
      exact ⟨(hS k z hz).1, ⟨_, (hS k z hz).2, rfl⟩, hv k z hz, mem_univ _⟩
private theorem osQ {κ : Type*} {circumference : κ → ℝ}
    (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k)) (p : M) {r s bCw : ℝ}
    (hsub : Icc r s ⊆ Ioo a b) (b0I : 0 < bCw)
    {K : Set M} (hK : Qc K)
    (hKs : K ⊆ (chartAt (Qa ℝ (Fin n)) p).source)
    (J U : κ → Set ℝ) (S : κ → Set (ℝ × ℝ))
    (hJ : ∀ k, IsOpen (J k)) (hU : ∀ k, IsOpen (U k))
    (afm : ∀ k, S k ⊆ J k ×ˢ U k)
    (htime : ∀ k, J k ⊆ Ioo a b)
    (lC : ∀ k z, z ∈ J k ×ˢ U k →
      (c k z.2 z.1).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (hS : ∀ k z, z ∈ S k → z.1 ∈ Icc r s ∧ (c k z.2 z.1).1 ∈ K)
    (hv : ∀ k z, z ∈ S k → bCw ≤ oc (P k).flow (c k) z.1 z.2)
    (ag1 : ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ k z, z ∈ S k →
      ‖iteratedFDeriv ℝ m (fun x => bft (P k) (c k) p (z.1, x)) z.2‖ ≤ B) :
    ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ k z, z ∈ S k →
      ‖iteratedFDeriv ℝ m (bft (P k) (c k) p) z‖ ≤ B := by
  let Ω := eMC n ⁻¹' eMD (a := a) (b := b) p
  let Q := d6m F p ∘ eMC n
  have hΩ : IsOpen Ω :=
    (jue p).preimage (eMC n).continuous
  have hQ : Ql ℝ ∞ Q Ω := (osR F p).comp
    (eMC n).contDiff.contDiffOn (fun _ hz => hz)
  have hf (k : κ) : Ql ℝ ∞ (bft (P k) (c k) p) (J k ×ˢ U k) :=
    fun z hz => (fd8 (P k) (c k) (hc k) p
      (htime k hz.1) (lC k z hz)).contDiffWithinAt
  have hrange (k : κ) (z : ℝ × ℝ) (hz : z ∈ J k ×ˢ U k) :
      ah6 2 (bft (P k) (c k) p) z ∈ Ω := by
    change eMC n (ah6 2 (bft (P k) (c k) p) z) ∈
      eMD (a := a) (b := b) p
    rw [k57]
    exact uao (P k) (c k) (hc k) p
      (htime k hz.1) (lC k z hz)
  have aoC (k : κ) (z : ℝ × ℝ) (hz : z ∈ J k ×ˢ U k) :
      deriv (fun t => bft (P k) (c k) p (t, z.2)) z.1 =
        Q (ah6 2 (bft (P k) (c k) p) z) := by
    dsimp only [Q, Function.comp_apply]
    rw [k57]
    exact (osS (P k) (c k) (hc k) p
      (htime k hz.1) (lC k z hz)).deriv
  have hfinite (j : ℕ) := uan P c p hsub b0I hK hKs
    S hS hv ag1 j
  have h := eqP (⊤ : Filter κ) hΩ hQ
    (fun k => bft (P k) (c k) p) J U S hf hJ hU afm hrange aoC
    (fun j => by
      obtain ⟨B, hB, hb⟩ := ag1 j
      exact ⟨B, hB, Eventually.of_forall hb⟩)
    (fun j => by
      obtain ⟨C, hC, hCd, hCr⟩ := hfinite j
      exact ⟨C, hC, hCd, Eventually.of_forall hCr⟩)
  simpa only [clv, eventually_top] using h
omit [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M] [T2Space M] in
private theorem uap {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℕ → C(Ω, M)} {q : C(Ω, M)} (hseq : Tendsto f atTop (𝓝 q))
    (z : Ω) {V : Set M} (hV : IsOpen V) (hzV : q z ∈ V) :
    ∃ J U : Set ℝ, IsOpen J ∧ IsOpen U ∧ z.1.1 ∈ J ∧ z.1.2 ∈ U ∧
      ∃ hJU : J ×ˢ U ⊆ Ω, (∀ w (hw : w ∈ J ×ˢ U), q ⟨w, hJU hw⟩ ∈ V) ∧
        ∀ᶠ k in atTop, ∀ w (hw : w ∈ J ×ˢ U), f k ⟨w, hJU hw⟩ ∈ V := by
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have hpair : Tendsto (fun v : ℕ × Ω => (f v.1, v.2)) (atTop ×ˢ 𝓝 z) (𝓝 (q, z)) :=
    (hseq.comp tendsto_fst).prodMk_nhds tendsto_snd
  have heval : Tendsto (fun v : ℕ × Ω => f v.1 v.2) (atTop ×ˢ 𝓝 z) (𝓝 (q z)) :=
    (continuous_eval.tendsto (q, z)).comp hpair
  obtain ⟨pa, hpa, pb, hpb, hab⟩ :=
    eventually_prod_iff.mp (heval (hV.mem_nhds hzV))
  obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.mp
    (inter_mem hpb (q.continuous.continuousAt (hV.mem_nhds hzV)))
  have hO : IsOpen (Subtype.val '' W : Set (ℝ × ℝ)) := hΩ.isOpenMap_subtype_val W hW
  obtain ⟨J, U, hJ, hzJ, hU, hzU, k59⟩ :=
    mem_nhds_prod_iff'.mp (hO.mem_nhds ⟨z, hzW, rfl⟩)
  have hJU : J ×ˢ U ⊆ Ω := by
    intro w hw
    obtain ⟨y, _hy, rfl⟩ := k59 hw
    exact y.property
  refine ⟨J, U, hJ, hU, hzJ, hzU, hJU, ?_, ?_⟩
  · intro w hw
    obtain ⟨y, hy, rfl⟩ := k59 hw
    exact (hWsub hy).2
  · filter_upwards [hpa] with k hk w hw
    obtain ⟨y, hy, rfl⟩ := k59 hw
    exact hab hk (hWsub hy).1
private theorem uaq
    {circumference : ℕ → ℝ} (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k)) (p : M)
    {r s bCw : ℝ} (hsub : Icc r s ⊆ Ioo a b) (b0I : 0 < bCw)
    {J U : Set ℝ} (hJ : IsOpen J) (hU : IsOpen U) (cHz : J ⊆ Icc r s)
    {K : Set M} (hK : Qc K)
    (hKs : K ⊆ (chartAt (Qa ℝ (Fin n)) p).source)
    (lP : ∀ k z, z ∈ J ×ˢ U → (c k z.2 z.1).1 ∈ K)
    (hv : ∀ k z, z ∈ J ×ˢ U → bCw ≤ oc (P k).flow (c k) z.1 z.2)
    (hu : ∀ z ∈ J ×ˢ U, Tendsto (fun k => aoD (P k) (c k) z.1 z.2) atTop (𝓝 0))
    (ag1 : ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ k z, z ∈ J ×ˢ U →
      ‖iteratedFDeriv ℝ m (fun x => bft (P k) (c k) p (z.1, x)) z.2‖ ≤ B)
    (q : ℝ × ℝ → M) (hq : MapsTo q (J ×ˢ U) K)
    (hC0 : ∀ z ∈ J ×ˢ U, Tendsto (fun k => (c k z.2 z.1).1) atTop (𝓝 (q z))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Y : ℝ × ℝ → csE n,
      Ql ℝ ∞ Y (J ×ˢ U) ∧
      (∀ m C, Qc C → C ⊆ J ×ˢ U → Qe
        (fun k => iteratedFDeriv ℝ m (bft (P (σ k)) (c (σ k)) p))
        (iteratedFDeriv ℝ m Y) atTop C) ∧
      (∀ z ∈ J ×ˢ U, (Y z).1 = z.1 ∧
        (Y z).2.1 = (chartAt (Qa ℝ (Fin n)) p) (q z) ∧
        bCw ≤ (Y z).2.2.1 ∧ (Y z).2.2.2 = 0) ∧
      (∀ z ∈ J ×ˢ U, bAd F p (z.1, (Y z).2.1)
          (fderiv ℝ Y z (0, 1)).2.1 (fderiv ℝ Y z (0, 1)).2.1 = (Y z).2.2.1 ^ 2 ∧
        (fderiv ℝ Y z (0, 1)).2.1 ≠ 0) ∧
      ∀ z ∈ J ×ˢ U, Qs (fun t => Y (t, z.2))
        (d6m F p (dmn Y z)) z.1 := by
  have lC (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ J ×ˢ U) := hKs (lP k z hz)
  have kL := osQ P c hc p hsub b0I hK hKs
    (fun _ => J) (fun _ => U) (fun _ => J ×ˢ U) (fun _ => hJ) (fun _ => hU)
    (fun _ => subset_rfl) (fun _ => cHz.trans hsub) lC
    (fun k z hz => ⟨cHz hz.1, lP k z hz⟩) hv ag1
  let e := chartAt (Qa ℝ (Fin n)) p
  have htarget : e '' K ⊆ e.target := by
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  obtain ⟨σ, hσ, Y, hY, nQ, hval, heq⟩ := uar
    P c hc p (hJ.prod hU) (fun z hz => hsub (cHz hz.1)) lC
    (hK.image_of_continuousOn (e.continuousOn.mono hKs)) htarget
    (fun k z hz => ⟨_, lP k z hz, rfl⟩) b0I hv hu (fun C _hC uat m => by
      obtain ⟨B, _hB, hb⟩ := kL m
      exact ⟨B, Eventually.of_forall (fun k z hz => hb k z (uat hz))⟩)
  have arx (z : ℝ × ℝ) (hz : z ∈ J ×ˢ U) : (Y z).2.1 = e (q z) := by
    have z8 := (nQ 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
      (mem_singleton z)
    have bB3 : Tendsto (fun k => bft (P (σ k)) (c (σ k)) p z)
        atTop (𝓝 (Y z)) := by
      have h := ((continuous_eval_const (fun _ : Fin 0 => (0, 0))).tendsto _).comp z8
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h
    exact tendsto_nhds_unique bB3.snd_nhds.fst_nhds
      ((e.continuousAt (hKs (hq hz))).tendsto.comp ((hC0 z hz).comp hσ.tendsto_atTop))
  refine ⟨σ, hσ, Y, hY, nQ, ?_, ?_, heq⟩
  · intro z hz
    exact ⟨(hval z hz).1, arx z hz, (hval z hz).2.2⟩
  · intro z hz
    exact uau (fun k => P (σ k))
      (fun k => c (σ k)) (fun k => hc (σ k)) p (fun k => lC (σ k)) nQ hz
      (hsub (cHz hz.1)) (htarget (hval z hz).2.1)
      (b0I.trans_le (hval z hz).2.2.1) (hval z hz).2.2.2
private theorem uav (p : M) (c : ℝ → ℝ → M)
    (q : ℝ × ℝ → Qa ℝ (Fin n)) (v : ℝ × ℝ → ℝ)
    {J U : Set ℝ} (hJ : IsOpen J) (hU : IsOpen U)
    (hq : Ql ℝ ∞ q (J ×ˢ U)) (hv : Ql ℝ ∞ v (J ×ˢ U))
    (hsource : ∀ z ∈ J ×ˢ U, c z.2 z.1 ∈
      (chartAt (Qa ℝ (Fin n)) p).source)
    (hrep : ∀ z ∈ J ×ˢ U, q z = (chartAt (Qa ℝ (Fin n)) p) (c z.2 z.1))
    (hpos : ∀ z ∈ J ×ˢ U, 0 < v z)
    (d7 : ∀ z ∈ J ×ˢ U, bAd F p (z.1, q z)
      (deriv (fun y => q (z.1, y)) z.2) (deriv (fun y => q (z.1, y)) z.2) = v z ^ 2)
    (heq : ∀ z ∈ J ×ˢ U, Qs (fun t => q (t, z.2))
      ((v z ^ 2)⁻¹ • (deriv (deriv (fun y => q (z.1, y))) z.2 +
        M04.axl (F.connection z.1)
          (chartAt (Qa ℝ (Fin n)) p) (q z)
          (deriv (fun y => q (z.1, y)) z.2) (deriv (fun y => q (z.1, y)) z.2)) -
        (deriv (fun y => v (z.1, y)) z.2 / v z ^ 3) •
          deriv (fun y => q (z.1, y)) z.2) z.1) :
    Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (fun z => c z.2 z.1) (J ×ˢ U) ∧
      ∀ z ∈ J ×ˢ U, oc F c z.1 z.2 = v z ∧
        jV (n := n) (fun y => c y z.1) z.2 ≠ 0 ∧
        jV (n := n) (fun t => c z.2 t) z.1 = adK F c z.1 z.2 := by
  let E := Qa ℝ (Fin n)
  let e := chartAt E p
  have hi : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have aak : Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z => c z.2 z.1) (J ×ˢ U) := by
    have h := hi.comp hq.contMDiffOn (fun z hz => by
      change q z ∈ e.target
      rw [hrep z hz]
      exact e.map_source (hsource z hz))
    apply h.congr
    intro z hz
    dsimp only [Function.comp_apply]
    rw [hrep z hz, e.left_inv (hsource z hz)]
  have hcs (t : ℝ) (ht : t ∈ J) :
      Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c x t) U :=
    aak.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hx => ⟨ht, hx⟩)
  have hqs (t : ℝ) (ht : t ∈ J) : Ql ℝ ∞ (fun x => q (t, x)) U :=
    hq.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => ⟨ht, hx⟩)
  have hvs (t : ℝ) (ht : t ∈ J) : Ql ℝ ∞ (fun x => v (t, x)) U :=
    hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => ⟨ht, hx⟩)
  have jU (t x : ℝ) (ht : t ∈ J) (hx : x ∈ U) :
      deriv (fun y => q (t, y)) x =
        mfderiv (𝓡 n) (𝓡 n) e (c x t) (jV (fun y => c y t) x) := by
    have h := Proofs.M09.bWa p (fun y => c y t) x
      (hsource (t, x) ⟨ht, hx⟩)
      (((hcs t ht).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    exact (h.congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hrep (t, y) ⟨ht, hy⟩)).deriv
  have oM (t x : ℝ) (ht : t ∈ J) (hx : x ∈ U) : oc F c t x = v (t, x) := by
    have h := d7 (t, x) ⟨ht, hx⟩
    rw [hrep (t, x) ⟨ht, hx⟩, jU t x ht hx,
      gtN F p t (hsource (t, x) ⟨ht, hx⟩)] at h
    change Real.sqrt _ = _
    rw [h, Real.sqrt_sq (hpos (t, x) ⟨ht, hx⟩).le]
  refine ⟨aak, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hz : (t, x) ∈ J ×ˢ U := ⟨ht, hx⟩
  have hv0 : v (t, x) ≠ 0 := (hpos (t, x) hz).ne'
  refine ⟨oM t x ht hx, ?_, ?_⟩
  · intro hzero
    have h := oM t x ht hx
    simp only [oc, RiemannianMetric.cV, hzero, map_zero,
      Real.sqrt_zero] at h
    exact hv0 h.symm
  · let w : ℝ → E := fun y => (v (t, y))⁻¹ • deriv (fun z => q (t, z)) y
    have hw : Ql ℝ ∞ w U :=
      ((hvs t ht).inv (fun y hy => (hpos (t, y) ⟨ht, hy⟩).ne')).smul
        ((hqs t ht).deriv_of_isOpen hU (by simp))
    have acP : afv F c t =ᶠ[𝓝 x]
        (fun y => Proofs.M09.aaf p (w y) (c y t)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hh := Proofs.M09.bms p (c y t)
        (afv F c t y) (hsource (t, y) ⟨ht, hy⟩)
      rw [show mfderiv (𝓡 n) (𝓡 n) e (c y t) (afv F c t y) = w y by
        dsimp only [afv, w]
        rw [map_smul, oM t y ht hy, ← jU t y ht hy]] at hh
      exact hh.symm
    have hcov := oY.fIH (F.connection t) p
      (((hcs t ht).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (hsource (t, x) hz) hU hx w hw
    rw [← oY.bsN (F.connection t) acP, ← jU t x ht hx] at hcov
    have hdv := ((hvs t ht).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdq : Qu ℝ (deriv (fun y => q (t, y))) x :=
      (((hqs t ht).deriv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdw : deriv w x = (v (t, x))⁻¹ • deriv (deriv (fun y => q (t, y))) x +
        (-deriv (fun y => v (t, y)) x / v (t, x) ^ 2) • deriv (fun y => q (t, y)) x :=
      ((hdv.hasDerivAt.inv hv0).smul hdq.hasDerivAt).deriv
    have htime : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun τ => c x τ) J :=
      aak.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
        (fun _ hτ => ⟨hτ, hx⟩)
    have hct := Proofs.M09.bWa p (fun τ => c x τ) t
      (hsource (t, x) hz)
      ((htime.contMDiffAt (hJ.mem_nhds ht)).mdifferentiableAt (by simp))
    have k6a := hct.congr_of_eventuallyEq (by
      filter_upwards [hJ.mem_nhds ht] with τ hτ
      exact hrep (τ, x) ⟨hτ, hx⟩)
    have he := (M04.eqM
      (contMDiffOn_chart (I := 𝓡 n)) (contMDiffOn_chart_symm (I := 𝓡 n))
      (hsource (t, x) hz))
    apply he.injective
    rw [k6a.unique (heq (t, x) hz)]
    change _ = mfderiv (𝓡 n) (𝓡 n) e (c x t)
      ((oc F c t x)⁻¹ • _)
    rw [map_smul, oM t x ht hx, hcov, hdw]
    dsimp only [w]
    rw [← hrep (t, x) hz]
    simp only [map_smul, smul_add, smul_smul]
    have ha : (v (t, x))⁻¹ * (v (t, x))⁻¹ = (v (t, x) ^ 2)⁻¹ := by ring
    have hb : (v (t, x))⁻¹ * (-(deriv (fun y => v (t, y)) x) / v (t, x) ^ 2) =
        -(deriv (fun y => v (t, y)) x / v (t, x) ^ 3) := by field_simp
    rw [ha, hb, neg_smul, sub_eq_add_neg]
    abel
private theorem osT {V W : Type*} [Qj V]
    [Qr ℝ V] [Qj W] [Qr ℝ W]
    (L : V →L[ℝ] W) {Y : ℝ × ℝ → V} {t x : ℝ}
    (hY : Qp ℝ ∞ Y (t, x)) :
    deriv (fun y => L (Y (t, y))) x = L (fderiv ℝ Y (t, x) (0, 1)) ∧
      deriv (deriv (fun y => L (Y (t, y)))) x =
        L (iteratedFDeriv ℝ 2 Y (t, x) (fun _ => (0, 1))) := by
  have hd := (hY.differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  refine ⟨(L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv, ?_⟩
  have fO : deriv (fun y : ℝ => (t, y)) = fun _ => (0, 1) := by
    funext y
    exact ((hasDerivAt_const y t).prodMk (hasDerivAt_id y)).deriv
  have h := iteratedDeriv_vcomp_two
    ((L.contDiff.contDiffAt.comp (t, x) hY).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (show ContDiffAt ℝ 2 (fun y : ℝ => (t, y)) x by fun_prop)
  rw [L.iteratedFDeriv_comp_left hY (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)] at h
  simpa only [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_zero,
    fO, deriv_const, map_zero, add_zero,
    ContinuousLinearMap.compContinuousMultilinearMap_coe] using h
private theorem uaw (p : M) (c : ℝ → ℝ → M)
    {Y : ℝ × ℝ → csE n} {J U : Set ℝ}
    (hJ : IsOpen J) (hU : IsOpen U) (hY : Ql ℝ ∞ Y (J ×ˢ U))
    (hsource : ∀ z ∈ J ×ˢ U, c z.2 z.1 ∈
      (chartAt (Qa ℝ (Fin n)) p).source)
    (hrep : ∀ z ∈ J ×ˢ U, (Y z).1 = z.1 ∧
      (Y z).2.1 = (chartAt (Qa ℝ (Fin n)) p) (c z.2 z.1) ∧ 0 < (Y z).2.2.1)
    (d7 : ∀ z ∈ J ×ˢ U, bAd F p (z.1, (Y z).2.1)
      (fderiv ℝ Y z (0, 1)).2.1 (fderiv ℝ Y z (0, 1)).2.1 = (Y z).2.2.1 ^ 2)
    (heq : ∀ z ∈ J ×ˢ U, Qs (fun t => Y (t, z.2))
      (d6m F p (dmn Y z)) z.1) :
    Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (fun z => c z.2 z.1) (J ×ˢ U) ∧
      ∀ z ∈ J ×ˢ U, oc F c z.1 z.2 = (Y z).2.2.1 ∧
        jV (n := n) (fun y => c y z.1) z.2 ≠ 0 ∧
        jV (n := n) (fun t => c z.2 t) z.1 = adK F c z.1 z.2 := by
  let L : csE n →L[ℝ] Qa ℝ (Fin n) :=
    { toFun := fun y => y.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  let V : csE n →L[ℝ] ℝ :=
    { toFun := fun y => y.2.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  have nQ (z : ℝ × ℝ) (hz : z ∈ J ×ˢ U) :
      deriv (fun y => (Y (z.1, y)).2.1) z.2 = (fderiv ℝ Y z (0, 1)).2.1 ∧
        deriv (deriv (fun y => (Y (z.1, y)).2.1)) z.2 =
          (iteratedFDeriv ℝ 2 Y z (fun _ => (0, 1))).2.1 :=
    osT L (hY.contDiffAt ((hJ.prod hU).mem_nhds hz))
  have k6b (z : ℝ × ℝ) (hz : z ∈ J ×ˢ U) :
      deriv (fun y => (Y (z.1, y)).2.2.1) z.2 = (fderiv ℝ Y z (0, 1)).2.2.1 :=
    (osT V (hY.contDiffAt ((hJ.prod hU).mem_nhds hz))).1
  apply uav p c (fun z => (Y z).2.1) (fun z => (Y z).2.2.1)
    hJ hU hY.snd.fst hY.snd.snd.fst hsource (fun z hz => (hrep z hz).2.1)
    (fun z hz => (hrep z hz).2.2)
  · intro z hz
    rw [(nQ z hz).1]
    exact d7 z hz
  · intro z hz
    have h := L.hasFDerivAt.comp_hasDerivAt z.1 (heq z hz)
    change HasDerivAt (fun t => (Y (t, z.2)).2.1) _ z.1 at h
    change HasDerivAt _ (eME F p (dmn Y z)) _ at h
    rw [(nQ z hz).1, (nQ z hz).2, k6b z hz]
    dsimp only [eME, dmn] at h
    rw [(hrep z hz).1] at h
    exact h
private theorem uax {V : Type*} [Qj V]
    [Qr ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (f : ℕ → ℝ × ℝ → V)
    (hf : ∀ k, Ql ℝ ∞ (f k) Ω)
    (hb : ∀ m, ∃ B : ℝ, ∀ k z, z ∈ Ω → ‖iteratedFDeriv ℝ m (f k) z‖ ≤ B)
    {g : ℝ × ℝ → V} (hg : ∀ z ∈ Ω, Tendsto (fun k => f k z) atTop (𝓝 (g z)))
    (m : ℕ) {C : Set (ℝ × ℝ)} (hC : Qc C) (hCΩ : C ⊆ Ω) :
    Qe (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m g) atTop C := by
  let fs := fun k => UniformFun.ofFun (fun z : C => iteratedFDeriv ℝ m (f k) z)
  let gs := UniformFun.ofFun (fun z : C => iteratedFDeriv ℝ m g z)
  have ht : Tendsto fs atTop (𝓝 gs) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨σ, hσ, Y, _hY, nQ⟩ :=
      Poincare.Analysis.Calculus.dPG
        (E := fun _ : ℕ => ℝ × ℝ) (F := fun _ : ℕ => V)
        (fun _ => hΩ) (fun _ k => f (ns k)) (fun _ k => hf (ns k))
        (fun _ K _hK hKΩ l => by
          obtain ⟨B, hB⟩ := hb l
          exact ⟨B, Eventually.of_forall (fun k z hz => hB (ns k) z (hKΩ hz))⟩)
    have heq : EqOn (Y 0) g Ω := by
      intro z hz
      have hzero := (nQ 0 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
        (mem_singleton z)
      have hval : Tendsto (fun k => f (ns (σ k)) z) atTop (𝓝 (Y 0 z)) := by
        simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
          ((continuous_eval_const (fun _ : Fin 0 => (0, 0))).tendsto _).comp hzero
      exact tendsto_nhds_unique hval ((hg z hz).comp (hns.comp hσ.tendsto_atTop))
    have aap : EqOn (iteratedFDeriv ℝ m (Y 0)) (iteratedFDeriv ℝ m g) C := by
      intro z hz
      have hn : Y 0 =ᶠ[𝓝 z] g := by
        filter_upwards [hΩ.mem_nhds (hCΩ hz)] with w hw
        exact heq hw
      exact (hn.iteratedFDeriv ℝ m).self_of_nhds
    exact ⟨σ, UniformFun.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_restrict.mp ((nQ 0 m C hC hCΩ).congr_right aap))⟩
  exact tendstoUniformlyOn_iff_restrict.mpr (UniformFun.tendsto_iff_tendstoUniformly.mp ht)
set_option maxHeartbeats 2400000 in
theorem uak
    (hcompact : Qc (univ : Set M)) {circumference : ℕ → ℝ}
    (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k))
    {r s C bCw : ℝ} (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b)
    (hC : 0 ≤ C) (hRm : ∀ t ∈ Icc r s, ∀ q, (F.connection t).iQ q ≤ C)
    (v₀ : ℕ → ℝ) (oC : ∀ k x, oc (P k).flow (c k) r x = v₀ k)
    (aom : ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      |oc (P k).flow (c k) t x| ≤ B)
    (hbound : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      ((P k).flow.metric t).cV (c k x t)
        (cao (P k).flow (c k) j t x) ≤ B)
    (b0I : 0 < bCw) (jG : ∀ k t x, t ∈ Icc r s →
      bCw ≤ oc (P k).flow (c k) t x)
    (hu : ∀ t ∈ Ioo r s, ∀ x,
      Tendsto (fun k => aoD (P k) (c k) t x) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ clim : ℝ → ℝ → M,
      (∀ t ∈ Ioo r s, ∀ x, Tendsto (fun k => (c (σ k) x t).1) atTop (𝓝 (clim x t))) ∧
      Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (fun z => clim z.2 z.1) (Ioo r s ×ˢ univ) ∧
      (∀ t ∈ Ioo r s, ∀ x, clim (x + c9) t = clim x t) ∧
      (∀ t ∈ Ioo r s, ∀ x, bCw ≤ oc F clim t x ∧
        jV (n := n) (fun y => clim y t) x ≠ 0 ∧
        jV (n := n) (fun τ => clim x τ) t = adK F clim t x) ∧
      ∀ z ∈ Ioo r s ×ˢ (univ : Set ℝ), ∃ (p : M) (J U : Set ℝ),
        IsOpen J ∧ IsOpen U ∧ z.1 ∈ J ∧ z.2 ∈ U ∧ J ×ˢ U ⊆ Ioo r s ×ˢ univ ∧
        (∀ w ∈ J ×ˢ U, clim w.2 w.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) ∧
        ∀ m K, Qc K → K ⊆ J ×ˢ U → Qe
          (fun k => iteratedFDeriv ℝ m (fun w : ℝ × ℝ =>
            (chartAt (Qa ℝ (Fin n)) p) (c (σ k) w.2 w.1).1))
          (iteratedFDeriv ℝ m (fun w : ℝ × ℝ =>
            (chartAt (Qa ℝ (Fin n)) p) (clim w.2 w.1))) atTop K := by
  classical
  obtain ⟨N, p, K, hK, hKs, hcover, ag1⟩ :=
    uay hcompact P c hc hrs hsub v₀ oC aom hbound
  obtain ⟨B₀, hB₀, oM⟩ := aom
  obtain ⟨B₁, hB₁, kq⟩ := hbound 1
  obtain ⟨σ, hσ, q, hseq⟩ := osz hcompact P c hc
    hrs hsub hC hB₀ hB₁ hRm (fun k t x ht => (le_abs_self _).trans (oM k t x ht))
    (fun k t x ht => kq k t x ht)
  let Ω : Set (ℝ × ℝ) := Ioo r s ×ˢ univ
  let clim : ℝ → ℝ → M := fun x t => if h : (t, x) ∈ Ω then q ⟨(t, x), h⟩ else (c 0 0 r).1
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  have hrep (z : ℝ × ℝ) (hz : z ∈ Ω) : clim z.2 z.1 = q ⟨z, hz⟩ := dif_pos hz
  have hpoint (z : ℝ × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun k => (c (σ k) z.2 z.1).1) atTop (𝓝 (clim z.2 z.1)) := by
    rw [hrep z hz]
    exact ((continuous_eval_const (⟨z, hz⟩ : Ω)).tendsto q).comp hseq
  have hlocal (z : ℝ × ℝ) (hz : z ∈ Ω) :
      ∃ (p : M) (J U : Set ℝ), IsOpen J ∧ IsOpen U ∧ z.1 ∈ J ∧ z.2 ∈ U ∧ J ×ˢ U ⊆ Ω ∧
        Qh 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (fun w => clim w.2 w.1) (J ×ˢ U) ∧
        (∀ w ∈ J ×ˢ U, bCw ≤ oc F clim w.1 w.2 ∧
          jV (n := n) (fun y => clim y w.1) w.2 ≠ 0 ∧
          jV (n := n) (fun τ => clim w.2 τ) w.1 = adK F clim w.1 w.2) ∧
        (∀ w ∈ J ×ˢ U, clim w.2 w.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) ∧
        ∀ m D, Qc D → D ⊆ J ×ˢ U → Qe
          (fun k => iteratedFDeriv ℝ m (fun w : ℝ × ℝ =>
            (chartAt (Qa ℝ (Fin n)) p) (c (σ k) w.2 w.1).1))
          (iteratedFDeriv ℝ m (fun w : ℝ × ℝ =>
            (chartAt (Qa ℝ (Fin n)) p) (clim w.2 w.1))) atTop D := by
    obtain ⟨i, hi⟩ := hcover (q ⟨z, hz⟩)
    obtain ⟨J, U, hJ, hU, hzJ, hzU, hJU, hqK, htail⟩ :=
      uap hΩ hseq ⟨z, hz⟩ isOpen_interior hi
    obtain ⟨l, hl⟩ := eventually_atTop.mp htail
    let τ : ℕ → ℕ := fun k => σ (k + l)
    have hτ : Tendsto τ atTop atTop := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat l)
    have lP (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ J ×ˢ U) : (c (τ k) w.2 w.1).1 ∈ K i :=
      interior_subset (hl (k + l) (Nat.le_add_left l k) w hw)
    have osU (w : ℝ × ℝ) (hw : w ∈ J ×ˢ U) : clim w.2 w.1 ∈ K i := by
      rw [hrep w (hJU hw)]
      exact interior_subset (hqK w hw)
    have cHz : J ⊆ Icc r s := by
      intro t ht
      have h : (t, z.2) ∈ Ω := hJU ⟨ht, hzU⟩
      exact Ioo_subset_Icc_self h.1
    have bB3 : ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ k w, w ∈ J ×ˢ U →
        ‖iteratedFDeriv ℝ m
          (fun x => bft (P (τ k)) (c (τ k)) (p i) (w.1, x)) w.2‖ ≤ B := by
      intro m
      obtain ⟨B, hB, hb⟩ := uam P c hc (p i) hsub (hKs i) m
        (ag1 m).1 ((ag1 m).2 i)
      exact ⟨B, hB, fun k w hw => hb (τ k) w.1 w.2 (cHz hw.1) (lP k w hw)⟩
    have hlo (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ J ×ˢ U) := jG (τ k) w.1 w.2 (cHz hw.1)
    have hp (w : ℝ × ℝ) (hw : w ∈ J ×ˢ U) :
        Tendsto (fun k => (c (τ k) w.2 w.1).1) atTop (𝓝 (clim w.2 w.1)) :=
      (hpoint w (hJU hw)).comp (tendsto_add_atTop_nat l)
    obtain ⟨_ρ, _hρ, Y, hY, _hjets, hval, d7, heq⟩ := uaq
      (fun k => P (τ k)) (fun k => c (τ k)) (fun k => hc (τ k)) (p i) hsub b0I
      hJ hU cHz (hK i) (hKs i) lP hlo
      (fun w hw => (hu w.1 (hJU hw).1 w.2).comp hτ) bB3
      (fun w => clim w.2 w.1) (fun w hw => osU w hw) hp
    have hsource := fun w hw => hKs i (osU w hw)
    obtain ⟨hsmooth, ad5⟩ := uaw (p i) clim hJ hU hY hsource
      (fun w hw => ⟨(hval w hw).1, (hval w hw).2.1, b0I.trans_le (hval w hw).2.2.1⟩)
      (fun w hw => (d7 w hw).1) heq
    refine ⟨p i, J, U, hJ, hU, hzJ, hzU, hJU, hsmooth, ?_, hsource, ?_⟩
    · intro w hw
      exact ⟨(ad5 w hw).1 ▸ (hval w hw).2.2.1, (ad5 w hw).2⟩
    · have lC := fun k w hw => hKs i (lP k w hw)
      have aox := osQ
        (fun k => P (τ k)) (fun k => c (τ k)) (fun k => hc (τ k)) (p i) hsub b0I
        (hK i) (hKs i) (fun _ => J) (fun _ => U) (fun _ => J ×ˢ U)
        (fun _ => hJ) (fun _ => hU) (fun _ => subset_rfl)
        (fun _ => cHz.trans hsub) lC
        (fun k w hw => ⟨cHz hw.1, lP k w hw⟩) hlo bB3
      let L : csE n →L[ℝ] Qa ℝ (Fin n) :=
        { toFun := fun y => y.2.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          cont := by fun_prop }
      let f : ℕ → ℝ × ℝ → Qa ℝ (Fin n) := fun k w =>
        (chartAt (Qa ℝ (Fin n)) (p i)) (c (τ k) w.2 w.1).1
      have hf (k : ℕ) : Ql ℝ ∞ (f k) (J ×ˢ U) := by
        intro w hw
        exact (L.contDiff.contDiffAt.comp w (fd8
          (P (τ k)) (c (τ k)) (hc (τ k)) (p i)
          (hsub (cHz hw.1)) (lC k w hw))).contDiffWithinAt
      have hb (m : ℕ) : ∃ B : ℝ, ∀ k w, w ∈ J ×ˢ U → ‖iteratedFDeriv ℝ m (f k) w‖ ≤ B := by
        obtain ⟨B, _hB, hb⟩ := aox m
        refine ⟨‖L‖ * B, ?_⟩
        intro k w hw
        exact (L.norm_iteratedFDeriv_comp_left (fd8
          (P (τ k)) (c (τ k)) (hc (τ k)) (p i) (hsub (cHz hw.1)) (lC k w hw))
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).trans
          (mul_le_mul_of_nonneg_left (hb k w hw) (norm_nonneg L))
      have hfp (w : ℝ × ℝ) (hw : w ∈ J ×ˢ U) : Tendsto (fun k => f k w) atTop
          (𝓝 ((chartAt (Qa ℝ (Fin n)) (p i)) (clim w.2 w.1))) :=
        (((chartAt (Qa ℝ (Fin n)) (p i)).continuousAt
          (hsource w hw)).tendsto).comp (hp w hw)
      intro m D hD uaz
      have ht := uax (hJ.prod hU) f hf hb hfp m hD uaz
      apply tendstoUniformlyOn_iff_restrict.mpr
      apply UniformFun.tendsto_iff_tendstoUniformly.mp
      exact (tendsto_add_atTop_iff_nat l).mp
        (UniformFun.tendsto_iff_tendstoUniformly.mpr (tendstoUniformlyOn_iff_restrict.mp ht))
  refine ⟨σ, hσ, clim, (fun t ht x => hpoint (t, x) ⟨ht, mem_univ _⟩), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, J, U, hJ, hU, hzJ, hzU, _, hsmooth, _⟩ := hlocal z hz
    exact (hsmooth.contMDiffAt ((hJ.prod hU).mem_nhds ⟨hzJ, hzU⟩)).contMDiffWithinAt
  · intro t ht x
    have hleft := hpoint (t, x + c9) ⟨ht, mem_univ _⟩
    have hright := hpoint (t, x) ⟨ht, mem_univ _⟩
    exact tendsto_nhds_unique
      (hleft.congr (fun k => congrArg Prod.fst ((hc (σ k)).periodic t
        (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self ht))) x))) hright
  · intro t ht x
    obtain ⟨_, _, _, _, _, htJ, hxU, _, _, hg, _⟩ := hlocal (t, x) ⟨ht, mem_univ _⟩
    exact hg (t, x) ⟨htJ, hxU⟩
  · intro z hz
    obtain ⟨p, J, U, hJ, hU, hzJ, hzU, hJU, _, _, hs, hj⟩ := hlocal z hz
    exact ⟨p, J, U, hJ, hU, hzJ, hzU, hJU, hs, hj⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff Manifold
namespace PoincareMT.aAy
open amO atB ak2
variable {M : Type*} [Qb M] [T2Space M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem tRz (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ t : ℝ, jV (n := 3) (qo gamma) t ≠ 0)
    (W : (p : M) → Qf (𝓡 3) p)
    (hW : ∀ s, W (qo gamma s) = bSv.dzK connection gamma s) :
    Qo (fun theta => g.inner (S.disk.map (Proofs.lT.lO theta))
      (W (S.disk.map (Proofs.lT.lO theta)))
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
        (Proofs.lT.lO theta) (Proofs.lT.lO theta))) := by
  let B := fun theta => g.inner (S.disk.map (Proofs.lT.lO theta))
    (W (S.disk.map (Proofs.lT.lO theta)))
    (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
      (Proofs.lT.lO theta) (Proofs.lT.lO theta))
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨gE, DE, r, d, C, F, hr, hd, hdr, _hC, hH, hF, _hF1,
      _hDF, _hholder, _hradial, fq⟩ :=
    S.olJ hinj hsmooth l7 W hW a
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let P := e ∘ awh (e.symm (Proofs.lT.lO a))
  let H := (chartAt lQ (S.disk.map (Proofs.lT.lO a))) ∘ S.disk.map ∘ P
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let J := Icc (-d) d
  let T := fun t : ℝ => (F (t : ℂ)).1
  let A := fun t : ℝ => gE.inner (H (t : ℂ))
    (deriv T t + ajw DE (H (t : ℂ))
      (fderivWithin ℝ H K (t : ℂ) 1) (T t)) (F (t : ℂ)).2
  have hmap : MapsTo (fun t : ℝ => (t : ℂ)) J K := by
    intro t ht
    refine ⟨mem_closedBall_zero_iff.mpr ?_, by simp⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans (by linarith)
  have hJ : J ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hd
  have h0 : (0 : ℝ) ∈ J := ⟨by linarith, hd.le⟩
  have hH0 : Qt (fun t : ℝ => H (t : ℂ)) 0 :=
    (hH.continuousOn.comp continuous_ofReal.continuousOn hmap).continuousAt hJ
  have hF0 : Qt (fun t : ℝ => F (t : ℂ)) 0 :=
    (hF.comp continuous_ofReal.continuousOn hmap).continuousAt hJ
  have k2S : Qt (fun t : ℝ => fderivWithin ℝ H K (t : ℂ) 1) 0 :=
    (((hH.continuousOn_fderivWithin
      (bsY hr).2.2.1 le_rfl).clm_apply continuousOn_const).comp
        continuous_ofReal.continuousOn hmap).continuousAt hJ
  have hT0 : Qp ℝ 1 T 0 := (fq 0 h0).1
  have hDT : Qt (deriv T) 0 := by
    simpa only [fderiv_apply_one_eq_deriv] using
      ((hT0.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
        (continuousAt_const (x := (0 : ℝ)) (y := (1 : ℝ))))
  have hG : Qt (fun t : ℝ => gE.jd (H (t : ℂ))) 0 :=
    (contDiff_iff_contDiffAt.mpr gE.afL).continuous.continuousAt.comp
      hH0
  have ahj : Qt (fun t : ℝ => ajw DE (H (t : ℂ))) 0 :=
    (bEz DE).continuous.continuousAt.comp hH0
  have hA : Qt A 0 :=
    (hG.clm_apply (hDT.add ((ahj.clm_apply k2S).clm_apply hF0.fst))).clm_apply hF0.snd
  have hshift : Qt (fun s : ℝ => -A (s - a)) a :=
    hA.neg.comp_of_eq (continuousAt_id.sub_const a) (sub_self a)
  apply hshift.congr
  have iJ : ∀ᶠ s : ℝ in 𝓝 a, s - a ∈ J :=
    (show Tendsto (fun s : ℝ => s - a) (𝓝 a) (𝓝 0) by
      simpa only [id_eq, sub_self] using (continuousAt_id.sub_const a :
        Qt (fun s : ℝ => s - a) a)) hJ
  filter_upwards [iJ] with s hs
  change -A (s - a) = B s
  have hh : A (s - a) = -B ((s - a) + a) := (fq (s - a) hs).2
  rw [hh, neg_neg, sub_add_cancel]
omit [T2Space M] in
theorem olL (S : aAy g connection gamma) :
    ∃ R0 : ℝ, 0 < R0 ∧ R0 < 1 ∧
      ∀ z : aW, R0 < ‖z‖ → ‖z‖ < 1 → 0 < S.aAf z := by
  classical
  let E : Set aW := {z | ‖z‖ < 1 ∧ S.aAf z = 0}
  have hE : E.Finite := S.jr3.subset (by
    intro z hz
    exact ⟨by simpa only [n7, mem_closedBall_zero_iff] using hz.1.le, hz.2⟩)
  obtain ⟨z0, hz0, hmax⟩ := (hE.insert 0).isCompact.exists_isMaxOn
    (insert_nonempty 0 E) continuous_norm.continuousOn
  have d5Z : ‖z0‖ < 1 := by
    rcases hz0 with h | h
    · simp only [h, norm_zero]; norm_num
    · exact h.1
  refine ⟨(‖z0‖ + 1) / 2, by positivity, by linarith, ?_⟩
  intro z hz hz1
  apply lt_of_le_of_ne (S.fIZ z)
  intro hzero
  have hle : ‖z‖ ≤ ‖z0‖ := hmax (mem_insert_of_mem 0 ⟨hz1, hzero.symm⟩)
  linarith
omit [T2Space M] in
theorem olN (S : aAy g connection gamma)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (hpos : ∀ z : aW, ‖z‖ = R → 0 < S.aAf z) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    Continuous (fun theta =>
      let z := e.symm (R • Proofs.lT.lO theta)
      fderiv ℝ (fun w => Real.log (S.aAf (e w))) z z / 2) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let z := fun theta => e.symm (R • Proofs.lT.lO theta)
  let L := fun w => Real.log (S.aAf (e w))
  have hz : Continuous z := e.symm.continuous.comp
    (Proofs.lT.aDi.continuous.const_smul R)
  have hnorm (theta : ℝ) : ‖z theta‖ = R := by
    change ‖orthonormalBasisOneI.repr.symm (R • Proofs.lT.lO theta)‖ = R
    rw [orthonormalBasisOneI.repr.symm.norm_map, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR, Proofs.lT.amC, mul_one]
  apply continuous_iff_continuousAt.mpr
  intro theta
  have hloc : ContDiffAt ℝ 1 L (z theta) :=
    ((S.fI0.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (hnorm theta ▸ hR1)))).log (by
        apply ne_of_gt
        apply hpos
        simpa only [orthonormalBasisOneI.repr.norm_map] using hnorm theta)).of_le (by simp)
  exact ((((hloc.fderiv_right (m := 0) (by norm_num)).continuousAt.comp
    hz.continuousAt).clm_apply hz.continuousAt).div_const 2)
end PoincareMT.aAy
end
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap InnerProductSpace LineDeriv
namespace PoincareMT.avb
open aqW bIl
private theorem jtr {X : Type*} [Qb X]
    [T2Space X] [Qi X] [Qn X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : Qc K) {f : X → ℝ} (hf : Qo f) :
    MemLp f 2 (μ.restrict K) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_compact hK)
private theorem jts {X : Type*} [Qi X] {μ : Measure X}
    {A : ℕ → Lp ℝ 2 μ} {U : Lp ℝ 2 μ} (hA : Tendsto A atTop (𝓝 U))
    {w : X → ℝ} (hw : MemLp w 2 μ) (S : Set X) :
    Tendsto (fun n => ∫ z in S, A n z * w z ∂μ) atTop
      (𝓝 (∫ z in S, U z * w z ∂μ)) := by
  let T := LpToLpRestrictCLM X ℝ ℝ μ 2 S
  let W := (hw.restrict S).toLp w
  have heq (v : Lp ℝ 2 μ) :
      ⟪T v, W⟫_ℝ = ∫ z in S, v z * w z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S v, (hw.restrict S).coeFn_toLp]
      with z hz hwz
    change ⟪(LpToLpRestrictCLM X ℝ ℝ μ 2 S v) z,
      (hw.restrict S).toLp w z⟫_ℝ = v z * w z
    rw [hz, hwz, Real.inner_apply, mul_comm]
  simpa only [Function.comp_def, heq] using (((T.continuous.tendsto U).comp hA).inner
    (𝕜 := ℝ) (tendsto_const_nhds (x := W)))
private theorem t3E (f : aW → ℝ) (hf : Qm ℝ 1 f)
    (test : 𝓢(aW, ℝ)) (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i) * test z +
        f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        f (r • Proofs.lT.lO θ) * test (r • Proofs.lT.lO θ) *
          Proofs.lT.lO θ i) -
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
        ∫ s in (-r)..r,
          f (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) *
            test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let h := fun s : ℝ => f (s • b 0) * test (s • b 0)
  have hc : Qo h :=
    (hf.continuous.comp (continuous_id.smul continuous_const)).mul
      (test.continuous.comp (continuous_id.smul continuous_const))
  have hpi : Proofs.lT.lO Real.pi = -(b 0) := by
    ext j
    fin_cases j <;> simp [b, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  have hzero : Proofs.lT.lO 0 = b 0 := by
    ext j
    fin_cases j <;> simp [b, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  have h5U : Proofs.lT.aoc Real.pi = -(b 1) := by
    ext j
    fin_cases j <;> simp [b, Proofs.lT.aoc, EuclideanSpace.basisFun_apply]
  have aBR : Proofs.lT.aoc 0 = b 1 := by
    ext j
    fin_cases j <;> simp [b, Proofs.lT.aoc, EuclideanSpace.basisFun_apply]
  have u6 : (∫ s in (0 : ℝ)..r,
      (f (s • Proofs.lT.lO Real.pi) * test (s • Proofs.lT.lO Real.pi) *
        Proofs.lT.aoc Real.pi i) -
      (f (s • Proofs.lT.lO 0) * test (s • Proofs.lT.lO 0) *
        Proofs.lT.aoc 0 i)) = -(b 1 i * ∫ s in (-r)..r, h s) := by
    simp only [hpi, hzero, h5U, aBR, PiLp.neg_apply, smul_neg, ← neg_smul]
    have heq (s : ℝ) :
        f ((-s) • b 0) * test ((-s) • b 0) * (-b 1 i) -
          f (s • b 0) * test (s • b 0) * b 1 i =
            -(b 1 i * (h (-s) + h s)) := by dsimp only [h]; ring
    simp_rw [heq]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hneg : IntervalIntegrable (fun x => h (-x)) volume 0 r :=
      (hc.comp continuous_neg).intervalIntegrable 0 r
    rw [intervalIntegral.integral_add hneg (hc.intervalIntegrable 0 r),
      intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-r) 0)
        (hc.intervalIntegrable 0 r)]
  have heq := t2g f test hf (test.smooth 1) i hr
  rw [u6] at heq
  exact heq
private theorem t3F {ε R H : ℝ} (hε : 0 < ε) (hRH : R ≤ H)
    {r θ : ℝ} (hr : r ∈ Icc ε R) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    ad2 0 (r, θ) ∈ closedBall (0 : aW) H ∩ {z | 0 ≤ z 1} := by
  have hr0 : 0 ≤ r := hε.le.trans hr.1
  constructor
  · rw [mem_closedBall_zero_iff]
    simpa only [ad2, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,
      Proofs.lT.amC, mul_one] using hr.2.trans hRH
  · change 0 ≤ (0 + r • Proofs.lT.lO θ) 1
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul, Proofs.lT.lO,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact mul_nonneg hr0 (Real.sin_nonneg_of_mem_Icc hθ)
private theorem jtt {ε R H : ℝ} (hε : 0 < ε) (hRH : R ≤ H) :
    Measure.map (ad2 0)
      ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))) ≤
        (ENNReal.ofReal ε)⁻¹ •
          volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}) := by
  let μ := (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))
  let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
  have hm := (csr (0 : aW)).measurable
  have hangle : Icc (0 : ℝ) Real.pi ⊆ Icc (-Real.pi) Real.pi :=
    Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl
  have hbound : Measure.map (ad2 0) μ ≤
      (ENNReal.ofReal ε)⁻¹ • (volume : Measure aW) :=
    (Measure.map_mono (Measure.prod_mono le_rfl
      (Measure.restrict_mono hangle le_rfl)) hm).trans (eL8 0 hε)
  have hmem : ∀ᵐ z ∂Measure.map (ad2 0) μ, z ∈ K := by
    apply (ae_map_iff hm.aemeasurable (by measurability)).mpr
    change ∀ᵐ p ∂μ, ad2 0 p ∈ K
    dsimp only [μ]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    exact t3F hε hRH hp.1 hp.2
  calc
    Measure.map (ad2 0) μ = (Measure.map (ad2 0) μ).restrict K :=
      (Measure.restrict_eq_self_of_ae_mem hmem).symm
    _ ≤ ((ENNReal.ofReal ε)⁻¹ • (volume : Measure aW)).restrict K :=
      Measure.restrict_mono Subset.rfl hbound
    _ = _ := Measure.restrict_smul _ _ _
theorem opC {ε R H : ℝ} (hε : 0 < ε) (hRH : R ≤ H)
    (f : ℕ → aW → ℝ) (hf : ∀ n, Qm ℝ 1 (f n))
    (A : ℕ → Lp ℝ 2 (volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (D : ℕ → Fin 2 → Lp ℝ 2 (volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (U : Lp ℝ 2 (volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (d : Fin 2 → Lp ℝ 2 (volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (B : ℕ → Lp ℝ 2 (volume.restrict (Icc (-H) H)))
    (b : Lp ℝ 2 (volume.restrict (Icc (-H) H)))
    (hA : ∀ n, A n =ᵐ[volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})] f n)
    (hD : ∀ n i, D n i =ᵐ[volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})]
        fun z => fderiv ℝ (f n) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (hB : ∀ n, B n =ᵐ[volume.restrict (Icc (-H) H)]
      fun s => f n (s • EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (hAU : Tendsto A atTop (𝓝 U))
    (hDd : ∀ i, Tendsto (fun n => D n i) atTop (𝓝 (d i)))
    (hBb : Tendsto B atTop (𝓝 b)) :
    ∀ᵐ r ∂volume.restrict (Icc ε R),
      MemLp (fun θ => U (r • Proofs.lT.lO θ))
        2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
        (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
          d i z * test z + U z *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          r * (∫ θ in (0 : ℝ)..Real.pi,
            U (r • Proofs.lT.lO θ) * test (r • Proofs.lT.lO θ) *
              Proofs.lT.lO θ i) -
            (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
              ∫ s in (-r)..r, b s * test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
  let μ : Measure aW := volume.restrict K
  let ρ : Measure ℝ := volume.restrict (Icc ε R)
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) Real.pi)
  let C := (ENNReal.ofReal ε)⁻¹
  have hC : C ≠ (⊤ : ENNReal) :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  have hdom : Measure.map (ad2 0) (ρ.prod ν) ≤ C • μ :=
    jtt hε hRH
  have hm := (csr (0 : aW)).measurable
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (ρ.prod ν) :=
    bg2.b98 (ad2 0) hm.aemeasurable hC hdom
  have hT (V : Lp ℝ 2 μ) : T V =ᵐ[ρ.prod ν] fun p => V (p.1 • Proofs.lT.lO p.2) := by
    simpa only [Function.comp_def, ad2, zero_add] using
      bg2.c9E (ad2 0) hm.aemeasurable hC hdom V
  have hTf (n : ℕ) : T (A n) =ᵐ[ρ.prod ν]
      fun p => f n (p.1 • Proofs.lT.lO p.2) := by
    have ha := ae_of_ae_map hm.aemeasurable
      (ae_mono hdom (Measure.ae_smul_measure (hA n) C))
    apply (hT (A n)).trans
    filter_upwards [ha] with p hp
    simpa only [ad2, zero_add] using hp
  obtain ⟨σ, hσ, sO⟩ :=
    eL9 ((T.continuous.tendsto U).comp hAU)
  have hfn : ∀ᵐ r ∂ρ, ∀ n, ∀ᵐ θ ∂ν,
      T (A n) (r, θ) = f n (r • Proofs.lT.lO θ) :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (hTf n))
  have hu := Measure.ae_ae_of_ae_prod (hT U)
  filter_upwards [sO, hfn, hu, ae_restrict_mem measurableSet_Icc]
    with r t3G hfr hur hr
  obtain ⟨hVn, hV0, k4b⟩ := t3G
  let Vn (n : ℕ) := (hVn n).toLp (fun θ => T (A (σ n)) (r, θ))
  let V0 := hV0.toLp (fun θ => T U (r, θ))
  have t3H (n : ℕ) : Vn n =ᵐ[ν] fun θ => f (σ n) (r • Proofs.lT.lO θ) :=
    (hVn n).coeFn_toLp.trans (hfr (σ n))
  have oqa : V0 =ᵐ[ν] fun θ => U (r • Proofs.lT.lO θ) :=
    hV0.coeFn_toLp.trans hur
  refine ⟨(Lp.memLp V0).ae_eq oqa, ?_⟩
  intro test i
  have hr0 : 0 < r := hε.trans_le hr.1
  have hrH : r ≤ H := hr.2.trans hRH
  let Kr := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  have gts : Kr ⊆ K := inter_subset_inter
    (closedBall_subset_closedBall hrH) Subset.rfl
  have hK : Qc K := (isCompact_closedBall (0 : aW) H).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have af3 : MemLp test 2 μ := jtr hK test.continuous
  have hpartial : Qo (fun z =>
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    ((test.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dzR : MemLp (fun z =>
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) 2 μ :=
    jtr hK hpartial
  have hleft := (jts ((hDd i).comp hσ.tendsto_atTop) af3 Kr).add
    (jts (hAU.comp hσ.tendsto_atTop) dzR Kr)
  have jtu (V W : Lp ℝ 2 μ) :
      (∫ z in Kr, V z * test z ∂μ) +
        (∫ z in Kr, W z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂μ) =
      ∫ z in Kr, V z * test z +
        W z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    have hVI : Integrable (fun z => V z * test z) (μ.restrict Kr) :=
      ((Lp.memLp V).integrable_mul af3).integrableOn
    have hWI : Integrable (fun z => W z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) (μ.restrict Kr) :=
      ((Lp.memLp W).integrable_mul dzR).integrableOn
    rw [← integral_add hVI hWI]
    exact congrArg (fun m : Measure aW => ∫ z,
      V z * test z + W z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂m)
      (Measure.restrict_restrict_of_subset gts)
  change Tendsto (fun n => (∫ z in Kr, D (σ n) i z * test z ∂μ) +
      ∫ z in Kr, A (σ n) z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂μ) atTop
    (𝓝 ((∫ z in Kr, d i z * test z ∂μ) + ∫ z in Kr, U z *
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂μ)) at hleft
  simp_rw [jtu] at hleft
  let w := fun θ => test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i
  have hw : MemLp w 2 ν := jtr isCompact_Icc (by
    dsimp only [w]
    have hang := Proofs.lT.aDi.continuous
    fun_prop)
  have c9P := jts k4b hw univ
  simp only [setIntegral_univ] at c9P
  have oqb (V : Lp ℝ 2 ν) (q : ℝ → ℝ) (hVq : V =ᵐ[ν] q) :
      (∫ θ, V θ * w θ ∂ν) = ∫ θ in (0 : ℝ)..Real.pi,
        q θ * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hVq] with θ hθ
    dsimp only [w]
    rw [hθ, mul_assoc]
  have oqc := c9P.congr (fun n => oqb (Vn n) _ (t3H n))
  rw [oqb V0 _ oqa] at oqc
  let wB := fun s : ℝ => test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hwB : MemLp wB 2 (volume.restrict (Icc (-H) H)) :=
    jtr isCompact_Icc
      (test.continuous.comp (continuous_id.smul continuous_const))
  have hdiam := jts (hBb.comp hσ.tendsto_atTop) hwB (Icc (-r) r)
  have k4Q (V : Lp ℝ 2 (volume.restrict (Icc (-H) H))) :
      (∫ s in Icc (-r) r, V s * wB s ∂volume.restrict (Icc (-H) H)) =
        ∫ s in (-r)..r, V s * wB s := by
    rw [Measure.restrict_restrict_of_subset (Icc_subset_Icc (neg_le_neg hrH) hrH),
      intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← integral_Icc_eq_integral_Ioc]
  simp only [k4Q] at hdiam
  have hright := (oqc.const_mul r).sub
    (hdiam.const_mul ((EuclideanSpace.basisFun (Fin 2) ℝ 1) i))
  apply tendsto_nhds_unique hleft
  apply hright.congr
  intro n
  have hAn : A (σ n) =ᵐ[volume.restrict Kr] f (σ n) :=
    ae_restrict_of_ae_restrict_of_subset gts (hA (σ n))
  have hDn := ae_restrict_of_ae_restrict_of_subset gts (hD (σ n) i)
  have hBn := ae_restrict_of_ae_restrict_of_subset
    ((uIoc_subset_uIcc).trans (by
      rw [uIcc_of_le (by linarith : -r ≤ r)]
      exact Icc_subset_Icc (neg_le_neg hrH) hrH)) (hB (σ n))
  have t3I : (∫ z in Kr, D (σ n) i z * test z +
      A (σ n) z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      ∫ z in Kr, fderiv ℝ (f (σ n)) z (EuclideanSpace.basisFun (Fin 2) ℝ i) * test z +
        f (σ n) z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    apply integral_congr_ae
    filter_upwards [hAn, hDn] with z haz hdz
    rw [haz, hdz]
  have t3J : (∫ s in (-r)..r, B (σ n) s * wB s) =
      ∫ s in (-r)..r, f (σ n) (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) * wB s := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hBn] with s hs
    rw [hs]
  dsimp only [Function.comp_def]
  rw [t3J]
  exact (t3I.trans (t3E _ (hf (σ n)) test i hr0)).symm
private theorem t3K {ε R H : ℝ} (hε : 0 < ε) (hRH : R ≤ H) :
    let μ := volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})
    let ν := (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))
    ∃ T : (Fin 2 → Lp ℝ 2 μ) →L[ℝ] Lp ℝ 2 ν,
      ∀ d, T d =ᵐ[ν] fun p =>
        -p.1 * Real.sin p.2 * d 0 (p.1 • Proofs.lT.lO p.2) +
          p.1 * Real.cos p.2 * d 1 (p.1 • Proofs.lT.lO p.2) := by
  let μ := volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})
  let ν := (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))
  have hC : (ENNReal.ofReal ε)⁻¹ ≠ (⊤ : ENNReal) :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  have hm := (csr (0 : aW)).measurable
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
    bg2.b98 (ad2 0) hm.aemeasurable hC
      (jtt hε hRH)
  have hL (v : Lp ℝ 2 μ) : L v =ᵐ[ν]
      fun p => v (p.1 • Proofs.lT.lO p.2) := by
    simpa only [Function.comp_def, ad2, zero_add] using
      bg2.c9E (ad2 0) hm.aemeasurable hC
        (jtt hε hRH) v
  let c (i : Fin 2) (p : ℝ × ℝ) := if i = 0 then -p.1 * Real.sin p.2
    else p.1 * Real.cos p.2
  have hc (i : Fin 2) : Continuous (c i) := by
    dsimp only [c]
    split_ifs <;> fun_prop
  have hb (i : Fin 2) : ∀ᵐ p ∂ν, ‖c i p‖ ≤ R := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    have hp0 : 0 ≤ p.1 := hε.le.trans hp.1.1
    dsimp only [c]
    split_ifs
    · simp only [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hp0]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one p.2) hp0).trans
        (by simpa only [mul_one] using hp.1.2)
    · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp0]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one p.2) hp0).trans
        (by simpa only [mul_one] using hp.1.2)
  let A (i : Fin 2) (p : ℝ × ℝ) := c i p • ContinuousLinearMap.id ℝ ℝ
  have hA (i : Fin 2) : AEStronglyMeasurable (A i) ν :=
    ((hc i).smul continuous_const).aestronglyMeasurable
  have hAb (i : Fin 2) : ∀ᵐ p ∂ν, ‖A i p‖ ≤ R := by
    filter_upwards [hb i] with p hp
    simpa only [A, norm_smul, ContinuousLinearMap.norm_id, mul_one] using hp
  let B (i : Fin 2) := Lp.bs1 (A i) (hA i) R (hAb i)
  let T : (Fin 2 → Lp ℝ 2 μ) →L[ℝ] Lp ℝ 2 ν :=
    ((B 0).comp L).comp (ContinuousLinearMap.proj 0) +
      ((B 1).comp L).comp (ContinuousLinearMap.proj 1)
  refine ⟨T, ?_⟩
  intro d
  filter_upwards [Lp.coeFn_add (B 0 (L (d 0))) (B 1 (L (d 1))),
    Lp.c9F (A 0) (hA 0) R (hAb 0) (L (d 0)),
    Lp.c9F (A 1) (hA 1) R (hAb 1) (L (d 1)),
    hL (d 0), hL (d 1)] with p hp h0 h1 hl0 hl1
  change (B 0 (L (d 0)) + B 1 (L (d 1)) : Lp ℝ 2 ν) p = _
  rw [hp]
  change B 0 (L (d 0)) p + B 1 (L (d 1)) p = _
  rw [h0, h1]
  simp [A, c, hl0, hl1]
private theorem t3L (f : aW → ℝ) (hf : Qm ℝ 1 f)
    (r θ : ℝ) :
    deriv (fun t => f (r • Proofs.lT.lO t)) θ =
      -r * Real.sin θ * fderiv ℝ f (r • Proofs.lT.lO θ)
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        r * Real.cos θ * fderiv ℝ f (r • Proofs.lT.lO θ)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  have hv : r • Proofs.lT.aoc θ =
      (-r * Real.sin θ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.cos θ) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [Proofs.lT.aoc, EuclideanSpace.basisFun_apply]
  have hd := ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
    ((Proofs.lT.b4w θ).const_smul r)
  change HasDerivAt (fun t => f (r • Proofs.lT.lO t))
    (fderiv ℝ f (r • Proofs.lT.lO θ) (r • Proofs.lT.aoc θ)) θ at hd
  rw [hd.deriv, hv, map_add, map_smul, map_smul]
  rfl
theorem opD {ε R H : ℝ} (hε : 0 < ε) (hRH : R ≤ H)
    (f : ℕ → aW → ℝ) (hf : ∀ n, Qm ℝ 1 (f n))
    (A : ℕ → Lp ℝ 2 (volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (D : ℕ → Fin 2 → Lp ℝ 2 (volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (U : Lp ℝ 2 (volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (d : Fin 2 → Lp ℝ 2 (volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (B : ℕ → Lp ℝ 2 (volume.restrict (Icc (-H) H)))
    (b : Lp ℝ 2 (volume.restrict (Icc (-H) H)))
    (hA : ∀ n, A n =ᵐ[volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})] f n)
    (hD : ∀ n i, D n i =ᵐ[volume.restrict
      (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})]
        fun z => fderiv ℝ (f n) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (hB : ∀ n, B n =ᵐ[volume.restrict (Icc (-H) H)]
      fun s => f n (s • EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (hAU : Tendsto A atTop (𝓝 U))
    (hDd : ∀ i, Tendsto (fun n => D n i) atTop (𝓝 (d i)))
    (hBb : Tendsto B atTop (𝓝 b)) :
    ∀ᵐ r ∂volume.restrict (Icc ε R),
      MemLp (fun θ => -r * Real.sin θ * d 0 (r • Proofs.lT.lO θ) +
        r * Real.cos θ * d 1 (r • Proofs.lT.lO θ))
          2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 Real.pi ∧
        (v =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
          fun θ => U (r • Proofs.lT.lO θ)) ∧
        v 0 = b r ∧ v Real.pi = b (-r) ∧
        ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          v t - v s = ∫ θ in s..t,
            -r * Real.sin θ * d 0 (r • Proofs.lT.lO θ) +
              r * Real.cos θ * d 1 (r • Proofs.lT.lO θ) := by
  let μ := volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})
  let ρ : Measure ℝ := volume.restrict (Icc ε R)
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) Real.pi)
  let μB : Measure ℝ := volume.restrict (Icc (-H) H)
  have hC : (ENNReal.ofReal ε)⁻¹ ≠ (⊤ : ENNReal) :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hε))
  have hm := (csr (0 : aW)).measurable
  have hdom := jtt hε hRH
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (ρ.prod ν) :=
    bg2.b98 (ad2 0) hm.aemeasurable hC hdom
  have hT (V : Lp ℝ 2 μ) : T V =ᵐ[ρ.prod ν]
      fun p => V (p.1 • Proofs.lT.lO p.2) := by
    simpa only [Function.comp_def, ad2, zero_add] using
      bg2.c9E (ad2 0) hm.aemeasurable hC hdom V
  have hcomp {u v : aW → ℝ} (h : u =ᵐ[μ] v) :
      (fun p : ℝ × ℝ => u (p.1 • Proofs.lT.lO p.2)) =ᵐ[ρ.prod ν]
        fun p => v (p.1 • Proofs.lT.lO p.2) := by
    have hh := ae_of_ae_map hm.aemeasurable
      (ae_mono hdom (Measure.ae_smul_measure h (ENNReal.ofReal ε)⁻¹))
    filter_upwards [hh] with p hp
    simpa only [ad2, zero_add] using hp
  obtain ⟨E, hE⟩ := t3K hε hRH
  let F (n : ℕ) (r θ : ℝ) := f n (r • Proofs.lT.lO θ)
  have hFs (n : ℕ) (r : ℝ) : Qm ℝ 1 (F n r) :=
    (hf n).comp ((Proofs.lT.aDi.of_le (by simp)).const_smul r)
  have hTf (n : ℕ) : T (A n) =ᵐ[ρ.prod ν] fun p => F n p.1 p.2 :=
    (hT (A n)).trans (hcomp (hA n))
  have hEf (n : ℕ) : E (D n) =ᵐ[ρ.prod ν] fun p => deriv (F n p.1) p.2 := by
    filter_upwards [hE (D n), hcomp (hD n 0), hcomp (hD n 1)] with p hp h0 h1
    rw [hp, h0, h1]
    exact (t3L (f n) (hf n) p.1 p.2).symm
  obtain ⟨σ, hσ, eIx⟩ := (tendstoInMeasure_of_tendsto_Lp hBb).exists_seq_tendsto_ae
  have cG4 : ∀ᵐ s ∂μB,
      Tendsto (fun n => f (σ n) (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) atTop
        (𝓝 (b s)) := by
    filter_upwards [eIx, ae_all_iff.mpr hB] with s hs hBs
    exact hs.congr (fun n => hBs (σ n))
  have t3N : (fun s : ℝ => -s) ⁻¹' Icc (-H) H = Icc (-H) H := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
  have oqd := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Icc (-H) H)
  rw [t3N] at oqd
  have aJ4 : Icc ε R ⊆ Icc (-H) H := by
    intro r hr
    have hp : 0 < r := hε.trans_le hr.1
    have hrH : r ≤ H := hr.2.trans hRH
    exact ⟨by linarith, hrH⟩
  have am1 := ae_restrict_of_ae_restrict_of_subset aJ4 cG4
  have h5Y := ae_restrict_of_ae_restrict_of_subset aJ4
    (oqd.quasiMeasurePreserving.ae cG4)
  obtain ⟨τ, hτ, k38⟩ := eL9
    (((T.continuous.tendsto U).comp hAU).comp hσ.tendsto_atTop)
  have ck4 := (E.continuous.tendsto d).comp (tendsto_pi_nhds.mpr hDd)
  obtain ⟨kappa, aaS, jtv⟩ := eL9
    ((ck4.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop)
  have hUf : ∀ᵐ r ∂ρ, ∀ n, ∀ᵐ θ ∂ν, T (A n) (r, θ) = F n r θ :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (hTf n))
  have hDf : ∀ᵐ r ∂ρ, ∀ n, ∀ᵐ θ ∂ν, E (D n) (r, θ) = deriv (F n r) θ :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (hEf n))
  filter_upwards [k38, jtv, hUf, hDf, Measure.ae_ae_of_ae_prod (hT U),
    Measure.ae_ae_of_ae_prod (hE d), am1, h5Y]
    with r hUr hDr t3O t3P hur hdr hbr bl4
  obtain ⟨hUn, hU0, dzT⟩ := hUr
  obtain ⟨hDn, hD0, dzV⟩ := hDr
  let Un (n : ℕ) := (hUn (kappa n)).toLp (fun θ => T (A (σ (τ (kappa n)))) (r, θ))
  let Dn (n : ℕ) := (hDn n).toLp (fun θ => E (D (σ (τ (kappa n)))) (r, θ))
  let U0 := hU0.toLp (fun θ => T U (r, θ))
  let D0 := hD0.toLp (fun θ => E d (r, θ))
  have t3Q (n : ℕ) : Un n =ᵐ[ν] F (σ (τ (kappa n))) r :=
    (hUn (kappa n)).coeFn_toLp.trans (t3O (σ (τ (kappa n))))
  have t3R (n : ℕ) : Dn n =ᵐ[ν] deriv (F (σ (τ (kappa n))) r) :=
    (hDn n).coeFn_toLp.trans (t3P (σ (τ (kappa n))))
  have oqe : D0 =ᵐ[ν] fun θ =>
      -r * Real.sin θ * d 0 (r • Proofs.lT.lO θ) +
        r * Real.cos θ * d 1 (r • Proofs.lT.lO θ) :=
    hD0.coeFn_toLp.trans hdr
  obtain ⟨v, fJp, eMa, hvint, cGt⟩ := ooR Real.pi_pos
    (fun n => F (σ (τ (kappa n))) r) (fun n => hFs (σ (τ (kappa n))) r)
    Un Dn U0 D0 t3Q t3R (dzT.comp aaS.tendsto_atTop) dzV
  have hzero : Proofs.lT.lO 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  have hpi : Proofs.lT.lO Real.pi = -EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  refine ⟨(Lp.memLp D0).ae_eq oqe, v, fJp,
    eMa.trans (hU0.coeFn_toLp.trans hur), ?_, ?_, ?_⟩
  · have hh := cGt 0 ⟨le_rfl, Real.pi_pos.le⟩
    simp only [F, hzero] at hh
    exact tendsto_nhds_unique hh ((hbr.comp hτ.tendsto_atTop).comp aaS.tendsto_atTop)
  · have hh := cGt Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    simp only [F, hpi, smul_neg, ← neg_smul] at hh
    exact tendsto_nhds_unique hh ((bl4.comp hτ.tendsto_atTop).comp aaS.tendsto_atTop)
  · intro s hs t ht
    rw [hvint s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_restrict_of_ae_restrict_of_subset
      ((uIoc_subset_uIcc).trans (uIcc_subset_Icc hs ht)) oqe
end PoincareMT.avb
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
theorem tXb
    {g : RiemannianMetric 3 M} {γ : yW (M := M)}
    (D : aok g γ)
    (K : aW → Matrix (Fin 2) (Fin 2) ℝ) (hpos : ∀ z, (K z).PosDef)
    (Φ : aW ≃ₜ aW)
    (hΦ : ContDiff ℝ ∞ (Φ : aW → aW))
    (hΨ : ContDiff ℝ ∞ (Φ.symm : aW → aW))
    (hclosed : ∀ z, ‖Φ z‖ ≤ 1 ↔ ‖z‖ ≤ 1)
    (hopen : ∀ z, ‖Φ z‖ < 1 ↔ ‖z‖ < 1)
    (hiso : ∀ z ∈ n7, ∃ c : ℝ, 0 < c ∧
      let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (fderiv ℝ (Φ : aW → aW) z).toLinearMap
      B.transpose * K (Φ z) * B = c • 1)
    (aiL : IntegrableOn
      (fun z => Matrix.cfJ (K z) (xZ g D.map z))
      n7 volume) :
    ∃ D' : aok g γ, D'.area = D.area ∧
      IntegrableOn (agl g D'.map) n7 volume ∧
      (∫ z in n7, agl g D'.map z) =
        ∫ z in n7, Matrix.cfJ (K z) (xZ g D.map z) := by
  have hs : MeasurableSet n7 := isClosed_closedBall.measurableSet
  have eMb : MapsTo Φ n7 n7 := fun z hz =>
    mem_closedBall_zero_iff.mpr ((hclosed z).mpr (mem_closedBall_zero_iff.mp hz))
  have fdL : MapsTo Φ.symm n7 n7 := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    exact (hclosed (Φ.symm z)).mp (by
      simpa only [Φ.apply_symm_apply] using (mem_closedBall_zero_iff.mp hz))
  have agL (z : aW) (hz : ‖z‖ = 1) : ‖Φ z‖ = 1 :=
    le_antisymm ((hclosed z).mpr hz.le) (not_lt.mp (fun hlt => by
      have h := (hopen z).mp hlt
      linarith))
  have h5t (z : aW) (hz : ‖z‖ = 1) : ‖Φ.symm z‖ = 1 := by
    apply le_antisymm
    · exact (hclosed (Φ.symm z)).mp (by simpa only [Φ.apply_symm_apply] using hz.le)
    · apply not_lt.mp
      intro hlt
      have h := (hopen (Φ.symm z)).mpr hlt
      rw [Φ.apply_symm_apply, hz] at h
      exact (lt_irrefl 1) h
  have himage : Φ '' n7 = n7 := by
    apply Subset.antisymm eMb.image_subset
    intro z hz
    exact ⟨Φ.symm z, fdL hz, Φ.apply_symm_apply z⟩
  have hdiff (z : aW) : DifferentiableAt ℝ (Φ : aW → aW) z :=
    (hΦ.differentiable (by simp)).differentiableAt
  have gs4 : ∀ᵐ z ∂volume, z ∈ n7 →
      MDifferentiableAt (𝓡 2) (𝓡 3) D.map (Φ z) := by
    let N := {y | y ∈ n7 ∧ ¬MDifferentiableAt (𝓡 2) (𝓡 3) D.map y}
    have hN : volume N = 0 := by
      simpa only [Classical.not_imp, N] using ae_iff.mp D.beY
    have aag : volume (Φ.symm '' N) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun _ _ => (hΨ.differentiable (by simp)).differentiableAt.differentiableWithinAt) hN
    apply ae_iff.mpr
    apply measure_mono_null _ aag
    intro z hz
    have hz' : z ∈ n7 ∧ ¬MDifferentiableAt (𝓡 2) (𝓡 3) D.map (Φ z) :=
      Classical.not_imp.mp hz
    exact ⟨Φ z, ⟨eMb hz'.1, hz'.2⟩, Φ.symm_apply_apply z⟩
  let W := fun z => Matrix.cfJ (K z) (xZ g D.map z)
  have hdensity : agl g (D.map ∘ Φ) =ᵐ[volume.restrict n7]
      fun z => |(fderiv ℝ (Φ : aW → aW) z).det| • W (Φ z) := by
    filter_upwards [(ae_restrict_iff' hs).mpr gs4, ae_restrict_mem hs] with z hDz hz
    obtain ⟨c, hc, tXc⟩ := hiso z hz
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let B := LinearMap.toMatrix b b (fderiv ℝ (Φ : aW → aW) z).toLinearMap
    have hdet : B.det = (fderiv ℝ (Φ : aW → aW) z).det :=
      LinearMap.det_toMatrix b _
    rw [agl, tXd g D.map Φ z hDz (hdiff z)]
    change (1 / 2 : ℝ) * (B.transpose * xZ g D.map (Φ z) * B).trace = _
    simpa only [hdet, smul_eq_mul, W] using
      Matrix.onY (K (Φ z)) B (xZ g D.map (Φ z))
        (hpos (Φ z)) hc tXc
  have hderiv : ∀ z ∈ n7, HasFDerivWithinAt (Φ : aW → aW)
      (fderiv ℝ (Φ : aW → aW) z) n7 z :=
    fun z _ => (hdiff z).hasFDerivAt.hasFDerivWithinAt
  have aqO : IntegrableOn
      (fun z => |(fderiv ℝ (Φ : aW → aW) z).det| • W (Φ z))
      n7 volume := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hderiv
      Φ.injective.injOn W).mp
    rw [himage]
    exact aiL
  have zQ : (∫ z in n7, agl g (D.map ∘ Φ) z) =
      ∫ z in n7, W z := by
    calc
      _ = ∫ z in n7, |(fderiv ℝ (Φ : aW → aW) z).det| • W (Φ z) :=
        integral_congr_ae hdensity
      _ = ∫ z in Φ '' n7, W z :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume hs hderiv
          Φ.injective.injOn W).symm
      _ = _ := by rw [himage]
  obtain ⟨D', hmap, aeW, _⟩ := onZ D Φ Φ.symm
    (fun _ _ => hΦ.contDiffAt.of_le (by simp))
    (fun _ _ => hΨ.contDiffAt.of_le (by simp)) eMb fdL agL h5t
    (fun z _ => Φ.symm_apply_apply z) (fun z _ => Φ.apply_symm_apply z)
  refine ⟨D', aeW, ?_, ?_⟩
  · rw [hmap]
    exact aqO.congr hdensity.symm
  · rw [hmap]
    exact zQ
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT
open aqW
theorem tXj
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qc (univ : Set M)) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧
      ∀ (U : Set aW) (F : atO e U) (x : aW) (r : ℝ),
        0 < r → closedBall x r ⊆ U →
        ∀ V W : ℝ → Qa ℝ (Fin N),
          AbsolutelyContinuousOnInterval V (-Real.pi) Real.pi →
          V (-Real.pi) = V Real.pi →
          MapsTo V (Icc (-Real.pi) Real.pi) (range e) →
          (V =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
            fun θ => e (F.value (ad2 x (r, θ)))) →
          MemLp W 2 (volume.restrict (Icc (-Real.pi) Real.pi)) →
          (∀ s ∈ Icc (-Real.pi) Real.pi, ∀ t ∈ Icc (-Real.pi) Real.pi,
            V t - V s = ∫ θ in s..t, W θ) →
          (∀ θ ∈ Icc (-Real.pi) Real.pi, ‖V θ - V (-Real.pi)‖ < δ) →
          (∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
            (∫ z in closedBall x r, F.derivative i z j * test z +
              e (F.value z) j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
              r * ∫ θ in (-Real.pi)..Real.pi,
                e (F.value (ad2 x (r, θ))) j * test (ad2 x (r, θ)) *
                  Proofs.lT.lO θ i) →
          ∃ G : atO e U,
            (∀ z ∉ closedBall x r, G.value z = F.value z ∧
              ∀ i, G.derivative i z = F.derivative i z) ∧
            (∫ z in closedBall x r, axJ g e G.value G.derivative z) ≤
              A * ∫ θ in Icc (-Real.pi) Real.pi, ‖W θ‖ ^ 2 := by
  obtain ⟨δ, B, hδ, hB, abp⟩ := tXk e he hinj hemb compact
  obtain ⟨c, C, _, hC, d7⟩ := eqk g e he hinj compact
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let A := (C * B ^ 2 / 4) * (1 + (2 * Real.pi) ^ 2) * B ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨δ, A, hδ, hA, ?_⟩
  intro U F x r hr hDU V W hV hper htarget htrace hW hinc cQ alh
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hstart : -Real.pi ∈ Icc (-Real.pi) Real.pi := ⟨le_rfl, hπ⟩
  obtain ⟨q0, hq0⟩ := htarget hstart
  obtain ⟨p, L, P, ρ, hρ, _, hL, hP, hD, w7⟩ := abp q0
  let v := fun θ => L (V θ - e p)
  let d := fun θ => L (W θ)
  have hcap (θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
      ‖v θ‖ < ρ / 4 ∧ e (P (v θ)) = V θ := by
    obtain ⟨q, hq⟩ := htarget hθ
    have hdist : dist (e q) (e q0) < δ := by
      rw [hq, hq0, dist_eq_norm]
      exact cQ θ hθ
    have h := w7 q hdist
    constructor
    · simpa only [v, hq] using h.1
    · simpa only [v, hq] using congrArg e h.2
  obtain ⟨hv, hd, hvi⟩ := tXl L (e p) hV hW hinc
  have hvc : Qq v (Icc (-Real.pi) Real.pi) := by
    simpa only [uIcc_of_le hπ] using hv.continuousOn
  have hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ) := by
    intro θ hθ
    rw [mem_closedBall_zero_iff]
    linarith [(hcap θ hθ).1]
  have h0 := hvb hstart
  have hg : Ql ℝ 1 (e ∘ P) (ball 0 (2 * ρ)) :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn hP)
  have htr : (fun θ => P (v θ)) =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun θ => F.value (ad2 x (r, θ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, htrace] with θ hθ ht
    exact hemb.injective ((hcap θ hθ).2.trans ht)
  have cPQ : v (-Real.pi) = v Real.pi := by simp only [v, hper]
  obtain ⟨G, aWl, anQ⟩ := F.tXm x hr hρ hB.le hDU P
    hv cPQ hg h0 hvb hd hvi hD htr alh
  refine ⟨G, anQ, ?_⟩
  have hcone := (tXn g e he hinj hemb compact hCpos.le
    (fun q w => (d7 q w).2) P hr hρ hB.le hvc hg h0 hvb hd hD x).2
  have jU := tXo hπ hvc hd hvi
  have aj7 := tXp L hW
  have hnorm : ‖L‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg L) hL 2
  have fJk : 0 ≤ ∫ θ in Icc (-Real.pi) Real.pi, ‖W θ‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ = ∫ z in closedBall x r,
        axJ g e (aYN P r (v (-Real.pi)) v x)
          (aTu (e ∘ P) r (v (-Real.pi)) v d x) z := by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro z hz
      unfold axJ
      simp only [(aWl z hz).1, (aWl z hz).2, v, d]
    _ ≤ (C * B ^ 2 / 4) * ∫ θ in Icc (-Real.pi) Real.pi,
        (‖v θ - v (-Real.pi)‖ ^ 2 + ‖d θ‖ ^ 2) := hcone
    _ ≤ (C * B ^ 2 / 4) *
        ((1 + (2 * Real.pi) ^ 2) * ∫ θ in Icc (-Real.pi) Real.pi, ‖d θ‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [d, sub_neg_eq_add, two_mul] using jU
    _ ≤ (C * B ^ 2 / 4) *
        ((1 + (2 * Real.pi) ^ 2) * (‖L‖ ^ 2 * ∫ θ in Icc (-Real.pi) Real.pi, ‖W θ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left aj7 (by positivity)) (by positivity)
    _ ≤ (C * B ^ 2 / 4) *
        ((1 + (2 * Real.pi) ^ 2) * (B ^ 2 * ∫ θ in Icc (-Real.pi) Real.pi, ‖W θ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm fJk)
          (by positivity)) (by positivity)
    _ = _ := by dsimp only [A]; ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped Topology Manifold ContDiff Bundle Matrix.Norms.Elementwise
universe u
namespace PoincareMT
private def eqw (mu : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + mu.re) ^ 2 + mu.im ^ 2, 2 * mu.im;
    2 * mu.im, (1 - mu.re) ^ 2 + mu.im ^ 2]
private theorem opq {mu : ℂ} (hmu : ‖mu‖ < 1) :
    (eqw mu).PosDef := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1 + mu.re, mu.im; mu.im, 1 - mu.re]
  have hd : 0 < S.det := by
    have hsq : mu.re ^ 2 + mu.im ^ 2 < 1 := by
      have hn : ‖mu‖ ^ 2 = mu.re ^ 2 + mu.im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        ring
      nlinarith [mul_self_lt_mul_self (norm_nonneg mu) hmu]
    simp only [S, det_fin_two, of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one]
    nlinarith only [hsq]
  have hS : Function.Injective S.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det S).mpr
      (isUnit_iff_ne_zero.mpr hd.ne'))
  have hrep : eqw mu = S.conjTranspose * S := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [eqw, S, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hrep]
  exact Matrix.PosDef.conjTranspose_mul_self S hS
private theorem t1K {mu : ℂ} (hmu : ‖mu‖ < 1)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H 1 0 = H 0 1) :
    Matrix.cfJ (eqw mu) H =
      ((1 + ‖mu‖ ^ 2) * ((H 0 0 + H 1 1) / 2) -
        mu.re * (H 0 0 - H 1 1) - 2 * mu.im * H 0 1) / (1 - ‖mu‖ ^ 2) := by
  let d := 1 - ‖mu‖ ^ 2
  have hd : 0 < d := by
    have hh := (sq_lt_sq₀ (norm_nonneg mu) (by norm_num : (0 : ℝ) ≤ 1)).mpr hmu
    dsimp only [d]
    nlinarith only [hh]
  have hnorm : ‖mu‖ ^ 2 = mu.re ^ 2 + mu.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have hdet : (eqw mu).det = d ^ 2 := by
    simp only [eqw, det_fin_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one, d, hnorm]
    ring
  rw [Matrix.cfJ, hdet, Real.sqrt_sq hd.le,
    Matrix.inv_def, hdet, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, eqw, of_apply, cons_val_zero, cons_val_one,
    cons_val_fin_one, hH]
  change _ = _ / d
  rw [hnorm]
  dsimp only [d] at hd ⊢
  rw [hnorm] at hd ⊢
  field_simp [hd.ne']
  ring
private theorem t1L {N : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
    (d : Fin 2 → EuclideanSpace ℝ (Fin N)) (A : aW →L[ℝ] aW) :
    let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A.toLinearMap
    let G : Matrix (Fin 2) (Fin 2) ℝ := fun i j => H (d i) (d j)
    (1 / 2 : ℝ) * ∑ i : Fin 2,
      H (∑ j : Fin 2, (A (EuclideanSpace.basisFun (Fin 2) ℝ i)) j • d j)
        (∑ j : Fin 2, (A (EuclideanSpace.basisFun (Fin 2) ℝ i)) j • d j) =
      (1 / 2 : ℝ) * (B.transpose * G * B).trace := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
    map_add, map_smul, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring
variable {M : Type u} [Qb M] [Qd lQ M]
  [Qg (𝓡 3) ∞ M] {N : ℕ} {e : M → Qa ℝ (Fin N)}
  {gamma : q9 → M}
private theorem t1M (g : RiemannianMetric 3 M)
    (p : M) (v w : Qa ℝ (Fin N)) :
    aTv g e p v w = aTv g e p w v := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (Qf (𝓡 3) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qf (𝓡 3) : M → Type _) p
  have : CompleteSpace (Qf (𝓡 3) p) := FiniteDimensional.complete ℝ _
  unfold aTv
  exact aqW.ooq _ v w
def awE.gtk (F : awE e gamma)
    (g : RiemannianMetric 3 M) (mu : aW → ℂ) (z : aW) : ℝ :=
  let H := aTv g e (F.value z)
  let a := H (F.derivative 0 z) (F.derivative 0 z)
  let b := H (F.derivative 0 z) (F.derivative 1 z)
  let c := H (F.derivative 1 z) (F.derivative 1 z)
  ((1 + ‖mu z‖ ^ 2) * ((a + c) / 2) - (mu z).re * (a - c) -
    2 * (mu z).im * b) / (1 - ‖mu z‖ ^ 2)
set_option maxHeartbeats 1600000 in
theorem t1d (g : RiemannianMetric 3 M)
    (he : Qo e) (kN : Qo gamma) (F : awE e gamma)
    (mu : aW → ℂ) (hmu : Qm ℝ ∞ mu)
    (hzero : ∀ᶠ z in 𝓝 (0 : aW), mu z = 0)
    (hout : ∀ z, 1 ≤ ‖z‖ → mu z = 0) (hsub : ∀ z, ‖mu z‖ < 1) :
    ∃ G : awE e gamma,
      G.energy g = ∫ z in n7, F.gtk g mu z := by
  let K := fun z => eqw (mu z)
  have hK : Qm ℝ ∞ K := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hr := Complex.reCLM.contDiff.comp hmu
    have hi := Complex.imCLM.contDiff.comp hmu
    fin_cases i <;> fin_cases j
    · exact ((contDiff_const.add hr).pow 2).add (hi.pow 2)
    · exact contDiff_const.mul hi
    · exact contDiff_const.mul hi
    · exact ((contDiff_const.sub hr).pow 2).add (hi.pow 2)
  have h5P : eqw 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [eqw]
  have hzK : ∀ᶠ z in 𝓝 (0 : aW), K z = (1 : ℝ) • 1 := by
    filter_upwards [hzero] with z hz
    simp only [K, hz, h5P, one_smul]
  have hoK (z : aW) (hz : 1 ≤ ‖z‖) : K z = (1 : ℝ) • 1 := by
    simp only [K, hout z hz, h5P, one_smul]
  obtain ⟨dQ, aaV, aMq, hclosed, hopen, hiso⟩ :=
    onU K hK (fun z => opq (hsub z))
      1 hzK hoK
  have opr : MapsTo dQ n7 n7 := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr ((hclosed z).mpr (mem_closedBall_zero_iff.mp hz))
  have opu : MapsTo dQ.symm n7 n7 := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    apply (hclosed (dQ.symm z)).mp
    simpa only [dQ.apply_symm_apply] using mem_closedBall_zero_iff.mp hz
  have t1N (z : aW) (hz : ‖z‖ = 1) : ‖dQ z‖ = 1 := by
    apply le_antisymm ((hclosed z).mpr hz.le)
    exact le_of_not_gt (fun hh => hz.not_lt ((hopen z).mp hh))
  have t1O (z : aW) (hz : ‖z‖ = 1) : ‖dQ.symm z‖ = 1 := by
    have hl : ‖dQ.symm z‖ ≤ 1 := by
      apply (hclosed (dQ.symm z)).mp
      simpa only [dQ.apply_symm_apply] using hz.le
    apply le_antisymm hl
    apply le_of_not_gt
    intro hh
    have hh' := (hopen (dQ.symm z)).mpr hh
    simp only [dQ.apply_symm_apply, hz, lt_self_iff_false] at hh'
  obtain ⟨G, hvalue, _hparameter, aYO⟩ := ooU he kN F
    dQ dQ.symm (aaV.of_le (by simp)) (fun z _ => (aMq.of_le (by simp)).contDiffAt)
    opr opu t1N t1O (fun z _ => dQ.symm_apply_apply z)
    (fun z _ => dQ.apply_symm_apply z)
  let H (z : aW) : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => aTv g e (F.value z) (F.derivative i z) (F.derivative j z)
  have aiL (z : aW) : Matrix.cfJ (K z) (H z) =
      F.gtk g mu z :=
    t1K (hsub z) (H z) (t1M g _ _ _)
  have hdensity : axJ g e G.value (fun i z => G.derivative i z)
      =ᵐ[volume.restrict n7] fun z =>
        |(fderiv ℝ (dQ : aW → aW) z).det| •
          F.gtk g mu (dQ z) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_all_iff.mpr aYO] with z hz hdz
    obtain ⟨c, hc, hiso⟩ := hiso z hz
    let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fderiv ℝ (dQ : aW → aW) z).toLinearMap
    change (1 / 2 : ℝ) * ∑ i : Fin 2,
      aTv g e (G.value z) (G.derivative i z) (G.derivative i z) = _
    simp_rw [hdz, hvalue]
    rw [t1L]
    change (1 / 2 : ℝ) * (B.transpose * H (dQ z) * B).trace = _
    rw [Matrix.onY (K (dQ z)) B (H (dQ z))
      (opq (hsub (dQ z))) hc hiso, aiL]
    have hdet : B.det = (fderiv ℝ (dQ : aW → aW) z).det :=
      LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _
    rw [hdet]
    rfl
  refine ⟨G, ?_⟩
  change (∫ z in n7,
    axJ g e G.value (fun i z => G.derivative i z) z) = _
  rw [integral_congr_ae hdensity]
  have himage : dQ '' n7 = n7 := by
    apply Subset.antisymm opr.image_subset
    intro z hz
    exact ⟨dQ.symm z, opu hz, dQ.apply_symm_apply z⟩
  calc
    _ = ∫ z in dQ '' n7, F.gtk g mu z :=
      (integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
        (fun z _ => (aaV.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
        (show InjOn dQ n7 from dQ.injective.injOn)
        (F.gtk g mu)).symm
    _ = _ := by rw [himage]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
local notation "ang" => (fun x : ℝ =>
  (Subtype.mk (Proofs.lT.lO x) (Proofs.lT.amC x) : q9))
variable {M : Type u} [Qb M] [Qd lQ M]
  [Qg (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {J : Set ℝ}
omit [T2Space M] [CompactSpace M] in
private theorem t8U (C : bFj F J)
    (hJ : IsOpen J) (K : Set ℝ) (hK : Qc K) (hKJ : K ⊆ J) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ t ∈ K, ∀ x y : q9,
      dist x y < rho → C.loops t x = C.loops t y → x = y := by
  let Gamma : ℝ → ℝ → yW (M := M) := fun _ => C.loops
  have ahj : Qh 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) 1
      (fun z => qo (Gamma z.1.2 z.2) z.1.1)
      ((univ ×ˢ ball 0 1) ×ˢ J) :=
    (C.aoa.of_le (by simp)).comp
      (contDiff_fst.fst.prodMk contDiff_snd).contMDiff.contMDiffOn
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  obtain ⟨d, rho, hd, _hd1, jD, adh⟩ :=
    osj Gamma J K 1 hJ one_pos hK hKJ ahj
      (fun t ht => C.immersed t (hKJ ht))
  exact ⟨rho, jD, fun t ht => (adh 0 (mem_ball_self hd) t ht).2⟩
set_option maxHeartbeats 1800000 in
theorem t8V (C : bFj F J)
    (hJ : IsOpen J) (K : Set ℝ) (hK : Qc K) (hKJ : K ⊆ J) :
    ∃ (N : ℕ) (delta : ℝ) (Gamma : (Fin N → ℝ) → ℝ → yW (M := M))
        (Bad : Set (Fin N → ℝ)),
      0 < delta ∧
      Qh 𝓘(ℝ, (Fin N → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
        (fun w => qo (Gamma w.1 w.2.2) w.2.1) (ball 0 delta ×ˢ (univ ×ˢ J)) ∧
      (∀ t ∈ J, ∀ x, qo (Gamma 0 t) x = qo (C.loops t) x) ∧
      (∀ p ∈ ball 0 delta, ∀ t ∈ K, ∀ x,
        jV (n := 3) (qo (Gamma p t)) x ≠ 0) ∧
      volume Bad = 0 ∧ ∀ p ∈ ball 0 delta, p ∉ Bad →
        {t | t ∈ K ∧ ¬Function.Injective (Gamma p t : q9 → M)}.Finite := by
  classical
  obtain ⟨aWb, cOX, cHy⟩ := t8U C hJ K hK hKJ
  obtain ⟨k, d, Gamma, q, O, hd, hO, ahj, hbase, hcover, l7⟩ :=
    t8L C hJ K hK hKJ (aWb / 2) (half_pos cOX)
  have t8W : Qh 𝓘(ℝ, (ℝ × (Fin (k * 3) → ℝ)) × ℝ) (𝓡 3) 1
      (fun z => qo (Gamma z.1.2 z.2) z.1.1) ((univ ×ˢ ball 0 d) ×ˢ J) :=
    (ahj.of_le (by simp)).comp
      (contDiff_fst.snd.prodMk (contDiff_fst.fst.prodMk contDiff_snd)).contMDiff.contMDiffOn
      (fun _ hz => ⟨hz.1.2, mem_univ _, hz.2⟩)
  have t8X (t : ℝ) (ht : t ∈ K) (x : ℝ) :
      jV (n := 3) (qo (Gamma 0 t)) x ≠ 0 := by
    rw [show qo (Gamma 0 t) = qo (C.loops t) from
      funext (hbase t (hKJ ht))]
    exact C.immersed t (hKJ ht) x
  obtain ⟨d1, t8Y, hd1, hd1d, bK3, czM⟩ :=
    osj Gamma J K d hJ hd hK hKJ t8W t8X
  let rho := min t8Y (aWb / 2)
  have jD : 0 < rho := lt_min bK3 (half_pos cOX)
  let S : Set lQ := fJS K ∩
    {z | rho ≤ dist (ang (z 0)) (ang (z 1))}
  have hang (i : Fin 3) : Qo (fun z : lQ => ang (z i)) :=
    (Proofs.lT.aDi.continuous.comp
      (EuclideanSpace.proj i : lQ →L[ℝ] ℝ).continuous).subtype_mk _
  have hS : Qc S := (or0 K hK).inter_right
    (isClosed_le continuous_const ((hang 0).dist (hang 1)))
  have dmk (z : lQ) (hz : z ∈ S)
      (heq : qo (Gamma 0 (z 2)) (z 0) =
        qo (Gamma 0 (z 2)) (z 1)) : (0, z) ∈ O := by
    have ht : z 2 ∈ K := hz.1.2.2
    have juc : qo (C.loops (z 2)) (z 0) =
        qo (C.loops (z 2)) (z 1) := by
      simpa only [hbase (z 2) (hKJ ht)] using heq
    have agL : C.loops (z 2) (ang (z 0)) = C.loops (z 2) (ang (z 1)) :=
      ((C.loops (z 2)).boundary (ang (z 0))).symm.trans
        (juc.trans ((C.loops (z 2)).boundary (ang (z 1))))
    have acH : aWb ≤ dist (ang (z 0)) (ang (z 1)) := by
      by_contra hn
      have aap := cHy (z 2) ht _ _ (lt_of_not_ge hn) agL
      have hs : rho ≤ dist (ang (z 0)) (ang (z 1)) := hz.2
      rw [aap, dist_self] at hs
      exact (not_le_of_gt jD) hs
    exact hcover z ht ((half_le_self cOX.le).trans acH) juc
  obtain ⟨dc, hdc, t8Z, w7⟩ := t8f Gamma J d hJ hd ahj
    S hS (fun z hz => hKJ hz.1.2.2) O hO dmk
  let r := min d1 dc / 2
  have hr : 0 < r := half_pos (lt_min hd1 hdc)
  have h0g : r < d1 := (half_lt_self (lt_min hd1 hdc)).trans_le (min_le_left _ _)
  have osk : r < dc := (half_lt_self (lt_min hd1 hdc)).trans_le (min_le_right _ _)
  have hrd : r < d := osk.trans_le t8Z
  let Z : Set ((Fin (k * 3) → ℝ) × lQ) :=
    {w | w.1 ∈ closedBall 0 r ∧ w.2 ∈ fJS K ∧
      rho ≤ dist (ang (w.2 0)) (ang (w.2 1)) ∧
      qo (Gamma w.1 (w.2 2)) (w.2 0) =
        qo (Gamma w.1 (w.2 2)) (w.2 1)}
  have hZ : Qc Z := t8h Gamma J K d r rho hJ hrd hK hKJ ahj
  have hzero (q0 : M) (w : Z) : dPF Gamma q0 w.1 = 0 := by
    simp only [dPF, w.2.2.2.2, sub_self]
  have lC (w : Z) :
      ∃ (U : Set (Fin (k * 3) → ℝ)) (W : Set ((Fin (k * 3) → ℝ) × lQ))
          (phi : (Fin (k * 3) → ℝ) → (Fin (k * 3) → ℝ) × lQ)
          (coordinate : (Fin (k * 3) → ℝ) × lQ → (Fin (k * 3) → ℝ)),
        IsOpen U ∧ IsOpen W ∧ w.1 ∈ W ∧ Ql ℝ 1 phi U ∧ Qo coordinate ∧
        ∀ z ∈ Z, z ∈ W → coordinate z ∈ U ∧ phi (coordinate z) = z := by
    have hwO : w.1 ∈ O := w7 w.1.1 (closedBall_subset_ball osk w.2.1)
      w.1.2 ⟨w.2.2.1, w.2.2.2.1⟩ w.2.2.2.2
    obtain ⟨i, hQ, hB⟩ := l7 w.1 hwO
    obtain ⟨U, W, phi, coordinate, hU, hW, hwW, jw, hc, _hforward, wL⟩ :=
      t8E i (dPF Gamma (q i)) w.1 hQ (hzero (q i) w) hB
    exact ⟨U, W, phi, coordinate, hU, hW, hwW, jw, hc,
      fun z hz hzW => wL z hzW (hzero (q i) ⟨z, hz⟩)⟩
  choose U W phi coordinate hU hW hwW jw hc wL using lC
  obtain ⟨Bad, cQm, hfinite⟩ := t8J volume Z hZ Prod.fst
    continuous_fst.continuousOn U W (fun i v => (phi i v).1) coordinate phi hU hW
    (fun i => (jw i).fst) (fun i => (hc i).continuousOn)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hwW ⟨z, hz⟩⟩)
    (fun i z hz hzW => by
      obtain ⟨hmem, hinv⟩ := wL i z hz hzW
      exact ⟨hmem, congrArg Prod.fst hinv, hinv⟩)
  refine ⟨k * 3, r, Gamma, Bad, hr,
    ahj.mono (prod_mono (ball_subset_ball hrd.le) Subset.rfl), hbase,
    fun p hp t ht => (czM p (ball_subset_ball h0g.le hp) t ht).1, cQm, ?_⟩
  intro p hp k51
  apply ((hfinite p k51).image (fun w => w.2 2)).subset
  intro t ht
  obtain ⟨x, y, heq, hxy⟩ := Function.not_injective_iff.mp ht.2
  have acH : rho ≤ dist x y := by
    apply (min_le_left _ _).trans
    by_contra hn
    exact hxy ((czM p (ball_subset_ball h0g.le hp) t ht.1).2 x y (lt_of_not_ge hn) heq)
  obtain ⟨z, hz, h6t⟩ := t8e K x y t ht.1
  have hzx : ang (z 0) = x := congrArg (fun w => w.1.1) h6t
  have hzy : ang (z 1) = y := congrArg (fun w => w.1.2) h6t
  have hzt : z 2 = t := congrArg Prod.snd h6t
  have t80 : rho ≤ dist (ang (z 0)) (ang (z 1)) := by simpa only [hzx, hzy] using acH
  have bgZ : qo (Gamma p (z 2)) (z 0) =
      qo (Gamma p (z 2)) (z 1) := by
    calc
      _ = Gamma p (z 2) (ang (z 0)) := (Gamma p (z 2)).boundary (ang (z 0))
      _ = Gamma p (z 2) (ang (z 1)) := by simpa only [hzt, hzx, hzy] using heq
      _ = _ := ((Gamma p (z 2)).boundary (ang (z 1))).symm
  exact ⟨(p, z), ⟨⟨ball_subset_closedBall hp, hz, t80, bgZ⟩, rfl⟩, hzt⟩
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem fHY
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Qc (univ : Set M))
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    {J : Set ℝ} (hJ : J = Icc a T ∨ J = Ico a T)
    {c : ℝ → ℝ → M} (hc : akG F c J) :
    bom F c J := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  have restrict {d : ℝ → ℝ → M} {K L : Set ℝ}
      (hi : bom F d K) (hsub : L ⊆ K) :
      bom F d L :=
    { cG0 := fun i =>
        (hi.cG0 i).mono (prod_mono Subset.rfl (interior_mono hsub))
      dOp := fun r s har hrs tJm i =>
        hi.dOp r s har hrs (tJm.trans hsub) i }
  have kY7 (d : ℝ → ℝ → M) (i : ℕ) (t : ℝ) :
      (fun x => abb F d i t x) =
        (fun x => abb F (fun y _ => d y t) i t x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      funext x
      change arh F d t (fun y => abb F d i t y) x =
        arh F (fun y _ => d y t) t
          (fun y => abb F (fun z _ => d z t) i t y) x
      rw [ih]
      rfl
  have hY3 (d : ℝ → ℝ → M) (i : ℕ) (t x : ℝ) :
      (⟨d x t, abb F d i t x⟩ : TangentBundle (𝓡 n) M) =
        (⟨d x t, abb F (fun y _ => d y t) i t x⟩ :
          TangentBundle (𝓡 n) M) := by rw [congrFun (kY7 d i t) x]
  have tJn {d : ℝ → ℝ → M} {K : Set ℝ}
      (hi : bom F d K) (heq : ∀ t ∈ K, ∀ x, c x t = d x t) :
      bom F c K := by
    have hb (i : ℕ) (t : ℝ) (ht : t ∈ K) (x : ℝ) :
        (⟨c x t, abb F c i t x⟩ : TangentBundle (𝓡 n) M) =
          (⟨d x t, abb F d i t x⟩ : TangentBundle (𝓡 n) M) :=
      (hY3 c i t x).trans
        ((congrArg (fun gamma : ℝ → M =>
          (⟨gamma x, abb F (fun y _ => gamma y) i t x⟩ :
            TangentBundle (𝓡 n) M)) (funext (heq t ht))).trans
              (hY3 d i t x).symm)
    exact
      { cG0 := fun i => (hi.cG0 i).congr
          (fun z hz => hb i z.2 (interior_subset hz.2) z.1)
        dOp := fun r s har hrs hsub i =>
          (hi.dOp r s har hrs hsub i).congr
            (fun z hz => hb i z.2 (hsub hz.2) z.1) }
  have oh3 {S : ℝ}
      (hprefix : ∀ t ∈ Ico a S, ∃ r, t < r ∧
        bom F c (Icc a r)) :
      bom F c (Ico a S) := by
    refine ⟨?_, ?_⟩
    · intro i
      rw [interior_Ico]
      apply contMDiffOn_of_locally_contMDiffOn
      intro z hz
      obtain ⟨r, htr, hi⟩ := hprefix z.2 (Ioo_subset_Ico_self hz.2)
      refine ⟨univ ×ˢ Iio r, isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, htr⟩, ?_⟩
      apply (hi.cG0 i).mono
      rw [interior_Icc]
      exact fun y hy => ⟨mem_univ _, hy.1.2.1, hy.2.2⟩
    · intro r s har hrs hsub i
      obtain ⟨v, hsv, hi⟩ := hprefix s (hsub ⟨hrs, le_rfl⟩)
      exact hi.dOp r s har hrs
        (fun u hu => ⟨har.le.trans hu.1, hu.2.trans hsv.le⟩) i
  have closed {T0 : ℝ} (fHw : a < T0) (dy1 : T0 ≤ b)
      (hc0 : akG F c (Icc a T0)) :
      bom F c (Icc a T0) := by
    let E : Set ℝ := {r | a < r ∧ r ≤ T0 ∧ bom F c (Icc a r)}
    have hE : E.Nonempty := by
      have ha : a ∈ Icc a T0 := ⟨le_rfl, fHw.le⟩
      obtain ⟨R, haR, _hRb, d, hd, oC, hi⟩ :=
        kX3 F (fun x => c x a)
          (hc0.periodic a ha) (hc0.wA_regular a ha) (hc0.immersed a ha)
      let r := min T0 R
      have har : a < r := lt_min fHw haR
      have hrc : Icc a r ⊆ Icc a T0 := Icc_subset_Icc_right (min_le_left _ _)
      have hrd : Icc a r ⊆ Icc a R := Icc_subset_Icc_right (min_le_right _ _)
      have heq := fH5 F hcompact
        (bsM hc0 hrc) (bsM hd hrd) (fun x => (oC x).symm)
      exact ⟨r, har, min_le_left _ _, tJn (restrict hi hrd) heq⟩
    have hbounded : BddAbove E := ⟨T0, fun r hr => hr.2.1⟩
    let S := sSup E
    have haS : a < S := by
      obtain ⟨r, hr⟩ := hE
      exact hr.1.trans_le (le_csSup hbounded hr)
    have hST : S ≤ T0 := csSup_le hE (fun r hr => hr.2.1)
    have grK : bom F c (Ico a S) := by
      apply oh3
      intro t ht
      obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup hE ht.2
      exact ⟨r, htr, hr.2.2⟩
    have hcS : akG F c (Icc a S) :=
      bsM hc0 (Icc_subset_Icc_right hST)
    have hiS := (ohf F hcompact haS
      (hST.trans dy1) hcS grK).1
    have hTS : T0 ≤ S := by
      by_contra! hlt
      obtain ⟨S', e9N, tJo, tJp⟩ :=
        tHL F hcompact haS hlt dy1 hc0 hiS
      have hmem : S' ∈ E := ⟨haS.trans e9N, tJo, tJp⟩
      exact (not_lt_of_ge (le_csSup hbounded hmem)) e9N
    have kZP : S = T0 := le_antisymm hST hTS
    simpa only [kZP] using hiS
  rcases hJ with rfl | rfl
  · exact closed haT hTb hc
  · apply oh3
    intro t ht
    let r := (t + T) / 2
    have htr : t < r := by dsimp only [r]; linarith [ht.2]
    have hrT : r < T := by dsimp only [r]; linarith [ht.2]
    have har : a < r := ht.1.trans_lt htr
    have hsub : Icc a r ⊆ Ico a T := fun u hu => ⟨hu.1, hu.2.trans_lt hrT⟩
    exact ⟨r, htr, closed har (hrT.le.trans hTb) (bsM hc hsub)⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space bY.aK7 bY.aK8
  bY.aK9 bY.bsl
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qi M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M] {K : oz n M}
theorem yDE (S : afq K)
    (P : agf K) :
    Nonempty (ahf S) := by
  obtain ⟨σ, hσ, kH, qO⟩ := S.yDo P
  have agz : ∀ j, S.blv P j ''
      ((S.ar9 P 0).apv.exhaustion j) ⊆
        (S.ar9 P j).apv.exhaustion (σ j) :=
    fun j => (image_mono subset_closure).trans (kH j)
  let E := fun j => S.mde P j (σ j) (agz j)
  refine ⟨{
    limit := S.dee P
    subsequence := fun j => (S.ar9 P j).apv.subsequence (σ j)
    ahP := S.yDF P hσ
    exhaustion := (S.ar9 P 0).apv.exhaustion
    ae9 := (S.ar9 P 0).apv.ae9
    bhm := (S.ar9 P 0).apv.bhm
    aWt := (S.ar9 P 0).apv.aWt
    a1H := (S.ar9 P 0).apv.a1H
    aM9 := (S.ar9 P 0).apv.aM9
    aR6 := (S.ar9 P 0).apv.aR6
    mcz := f0D
    iCd := mcA
    fpk := yz7
    iCe := mcB
    embedding := E
    wA_time_independent := fun _ _ _ _ _ _ _ => rfl
    ay7 := fun j => S.yDG P j (σ j) (agz j)
    aWC := ?_ }⟩
  intro q j r A hA hAU ε hε
  have iCC : A ⊆ Iio 0 ×ˢ (extChartAt (𝓡 n) q).target :=
    fun p hp => ⟨f0D j (hAU hp).1, (hAU hp).2.1⟩
  have hscalar (a b : Fin n) : Qe
      (fun k => iteratedFDeriv ℝ r (bUk (E k) q a b))
      (iteratedFDeriv ℝ r ((S.dee P).carrier.ahT q
        (fun t x v w => ((S.dee P).flow.metric t).inner x v w) a b))
      atTop A := by
    have h := S.yDH P kH q
      (fun m B hB hBU => S.yDI P
        kH qO q m hB hBU) r a b hA iCC
    apply h.congr
    filter_upwards [eventually_ge_atTop j] with k hk p hp
    let V := (extChartAt (𝓡 n) q).target ∩ (extChartAt (𝓡 n) q).symm ⁻¹'
      (S.ar9 P 0).apv.exhaustion k
    have hV : IsOpen V :=
      (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓡 n) q)
        ((S.ar9 P 0).apv.ae9 k)
    have heq : EqOn (bUk (E k) q a b)
        (fun z => S.fpt P q k (σ k) z
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b))
        ((univ : Set ℝ) ×ˢ V) :=
      fun z hz => S.yDJ P k (σ k) (agz k) q a b hz.2
    exact ((baA (isOpen_univ.prod hV) heq r)
      ⟨mem_univ _, (hAU hp).2.1,
        (S.ar9 P 0).apv.auQ hk (hAU hp).2.2⟩).symm
  have mdf : ∀ᶠ k in atTop, ∀ a b : Fin n, ∀ p ∈ A,
      ‖bUm r (bUk (E k) q a b) A p -
        bUm r ((S.dee P).carrier.ahT q
          (fun t x v w => ((S.dee P).flow.metric t).inner x v w) a b) A p‖ < ε := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    simpa only [bUm, dist_eq_norm, norm_sub_rev] using
      Metric.tendstoUniformlyOn_iff.mp (hscalar a b) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp mdf
  exact ⟨max j N, le_max_left _ _, fun k hk => hN k ((le_max_right _ _).trans hk)⟩
noncomputable def yCx (S : afq K)
    (P : agf K) : ahf S :=
  Classical.choice (S.yDE P)
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qi M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {K : oz n M} {S : afq K}
local instance : (volume : Measure (ℝ × Qa ℝ (Fin n))).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).IsAddHaarMeasure
  infer_instance
theorem p35
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    ∀ᵐ z ∂(volume.restrict (Ioo α β)).prod (volume.restrict (Metric.ball a (r / 2))),
      let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
      let g := G.limit.flow.metric (-z.1)
      let v := fun y => l (e y, z.1)
      2 * deriv (fun τ => l (e z.2, τ)) z.1 +
        fderiv ℝ v z.2 ((g.c7 e z.2).inverse (fderiv ℝ v z.2)) -
        (G.limit.flow.connection (-z.1)).aF (e z.2) + l (e z.2, z.1) / z.1 = 0 := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let O := Metric.ball a (r / 2)
  let I := Ioo α β
  let μ := (volume.restrict I).prod (volume.restrict O)
  let v := fun z : ℝ × EuclideanSpace ℝ (Fin n) => l (e z.2, z.1)
  let u := fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) => G.aA5 k (e z.2) z.1
  let ρ := fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
    (G.limit.flow.metric (-z.1)).zR e z.2
  let R := fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
    (G.limit.flow.connection (-z.1)).aF (e z.2)
  let F := fun z => (R z - G.f0F q l z / ρ z - v z / z.1) / 2
  have hUC : O ⊆ Metric.closedBall a r :=
    (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans Metric.ball_subset_closedBall
  have cQ : Metric.closedBall a r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  obtain ⟨η, hη, zQ⟩ := G.yAP
    P hσ l hlim q hr hα hαβ lC
  have cOK : ∀ᵐ z ∂μ,
      Tendsto (fun k => G.eyC (σ (η k)) q z) atTop
        (𝓝 (G.f0F q l z)) := by
    simpa only [μ, I, O, restrict_Ioo_eq_restrict_Icc] using zQ
  have hidx : Tendsto (fun k => σ (η k)) atTop atTop := hσ.tendsto_atTop.comp hη.tendsto_atTop
  obtain ⟨L, C, hC, zO⟩ := G.eWF
    P q hr hα hαβ lC
  have hu : ∀ᶠ k in atTop, LipschitzOnWith L (u k) (I ×ˢ O) := by
    filter_upwards [zO] with k hk
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa only [u, e, Prod.swap, Prod.dist_eq, max_comm] using hk.1.dist_le_mul z.swap
      ⟨hUC hz.2, ⟨hz.1.1.le, hz.1.2.le⟩⟩ w.swap
      ⟨hUC hw.2, ⟨hw.1.1.le, hw.1.2.le⟩⟩
  have hpoint (z) (hz : z ∈ I ×ˢ O) :
      Tendsto (fun k => u (σ (η k)) z) atTop (𝓝 (v z)) :=
    (hlim.tendsto_at (show (e z.2, z.1) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hα.trans hz.1.1⟩)).comp hη.tendsto_atTop
  have hv : LipschitzOnWith L v (I ×ˢ O) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    apply le_of_tendsto ((hpoint z hz).dist (hpoint w hw))
    exact (hidx.eventually hu).mono fun k hk => hk.dist_le_mul z hz w hw
  have hub : ∀ᶠ k in atTop, ∀ z ∈ I ×ˢ O, ‖u (σ (η k)) z‖ ≤ C := by
    filter_upwards [hidx.eventually zO] with k hk z hz
    have hb := hk.2 z.swap ⟨hUC hz.2, ⟨hz.1.1.le, hz.1.2.le⟩⟩
    exact (abs_of_nonneg hb.1).le.trans hb.2
  have hsource := G.yAQ
    P hσ l hlim q hr hα hαβ lC
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsource
  have hall : ∀ᵐ z ∂μ, ∀ k, N ≤ k →
      2 * fderiv ℝ (u k) z (1, 0) +
        G.eyC k q z /
          ((S.rescaling (G.subsequence k)).flow.metric (-z.1)).zR
            (G.aBJ k q) z.2 -
        ((S.rescaling (G.subsequence k)).flow.connection (-z.1)).aF
          (G.aBJ k q z.2) + u k z / z.1 = 0 := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : N ≤ k
    · exact (hN k hk).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  have hmem : ∀ᵐ z ∂μ, z ∈ I ×ˢ O := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)
  have a6o : ∀ᵐ z ∂μ,
      Tendsto (fun k => fderiv ℝ (u (σ (η k))) z (1, 0)) atTop (𝓝 (F z)) := by
    filter_upwards [cOK, hall, hmem] with z hzE hzS hz
    have hzpos : 0 < z.1 := hα.trans hz.1.1
    have aLe : 0 < ρ z := bY.aAD.dpl G.limit.flow e
      contMDiffOn_chart_symm contMDiffOn_chart (z := (z.2, z.1)) (cQ (hUC hz.2))
    have hρ := ((G.jZW q
      (isCompact_closedBall a r) cQ hzpos).tendsto_at (hUC hz.2)).comp hidx
    have hR := (G.p34 q z.2 hzpos).comp hidx
    apply (((hR.sub (hzE.div hρ aLe.ne')).sub ((hpoint z hz).div_const z.1)).div_const 2).congr'
    filter_upwards [hidx.eventually (eventually_ge_atTop N)] with k hk
    have h := hzS (σ (η k)) hk
    simp only [Function.comp_apply, Pi.div_apply]
    linarith only [h]
  let : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let ν : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))
  let : IsFiniteMeasure (ν.restrict (I ×ˢ O)) := by
    dsimp only [ν]
    rw [← Measure.prod_restrict]
    infer_instance
  have hd : (fun z => fderiv ℝ v z (1, 0)) =ᵐ[μ] F := by
    have yAR : ∀ᵐ z ∂ν.restrict (I ×ˢ O),
        Tendsto (fun k => fderiv ℝ (u (σ (η k))) z (1, 0)) atTop (𝓝 (F z)) := by
      simpa only [μ, ν, Measure.prod_restrict] using a6o
    have h := Poincare.Analysis.Elliptic.yAS
      (μ := ν) (isOpen_Ioo.prod Metric.isOpen_ball)
      (hidx.eventually hu) hv hub hpoint (1, 0) yAR
    simpa only [μ, ν, Measure.prod_restrict] using h
  have hdt := Poincare.Analysis.Elliptic.p36
    isOpen_Ioo Metric.isOpen_ball hv
  filter_upwards [hd, hdt, hmem] with z hz yAT cd4
  have aLe : 0 < ρ z := bY.aAD.dpl G.limit.flow e
    contMDiffOn_chart_symm contMDiffOn_chart (z := (z.2, z.1)) (cQ (hUC cd4.2))
  change fderiv ℝ v z (1, 0) = (R z - (ρ z * _) / ρ z - v z / z.1) / 2 at hz
  rw [mul_div_cancel_left₀ _ aLe.ne'] at hz
  change 2 * deriv (fun τ => v (τ, z.2)) z.1 + _ - R z + v z / z.1 = 0
  rw [yAT]
  linarith
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qi M] [Qn M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
  {K : oz n M} {S : afq K}
theorem yAJ
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let H := fun k x => φ x *
      (((S.rescaling (G.subsequence (σ k))).flow.connection (-τ)).aF
          (G.aBJ (σ k) q x) +
        (G.aA5 (σ k) (e x) τ - (n : ℝ)) / τ) *
      ((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).zR
        (G.aBJ (σ k) q) x
    let H₀ := fun x => φ x * ((G.limit.flow.connection (-τ)).aF (e x) +
      (l (e x, τ) - (n : ℝ)) / τ) * (G.limit.flow.metric (-τ)).zR e x
    IntegrableOn H₀ (Metric.ball a (r / 2)) ∧
      (∀ᶠ k in atTop, IntegrableOn (H k) (Metric.ball a (r / 2))) ∧
      Tendsto (fun k => ∫ x in Metric.ball a (r / 2), H k x) atTop
        (𝓝 (∫ x in Metric.ball a (r / 2), H₀ x)) := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let O := Metric.ball a (r / 2)
  let A := Metric.closedBall a r
  let u := fun k x => G.aA5 (σ k) (e x) τ
  let v := fun x => l (e x, τ)
  let ρ := fun k x => ((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).zR
    (G.aBJ (σ k) q) x
  let R := fun k x => ((S.rescaling (G.subsequence (σ k))).flow.connection (-τ)).aF
    (G.aBJ (σ k) q x)
  let ρ₀ := (G.limit.flow.metric (-τ)).zR e
  let R₀ := fun x => (G.limit.flow.connection (-τ)).aF (e x)
  let H := fun k x => φ x * (R k x + (u k x - (n : ℝ)) / τ) * ρ k x
  let H₀ := fun x => φ x * (R₀ x + (v x - (n : ℝ)) / τ) * ρ₀ x
  have hOA : O ⊆ A :=
    (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans Metric.ball_subset_closedBall
  have cQ : A ⊆ e.source := (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  let : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨L, C, hC, zO⟩ := G.eWF
    P q hr hτ (le_refl τ) lC
  have hu : ∀ᶠ k in atTop, LipschitzOnWith L (u k) A ∧ ∀ x ∈ A, 0 ≤ u k x ∧ u k x ≤ C := by
    filter_upwards [hσ.tendsto_atTop.eventually zO] with k hk
    refine ⟨?_, fun x hx => hk.2 (x, τ) ⟨hx, ⟨le_rfl, le_rfl⟩⟩⟩
    simpa only [mul_one, Function.comp_def] using hk.1.comp
      (LipschitzWith.prodMk_right τ).lipschitzOnWith (fun x hx => ⟨hx, ⟨le_rfl, le_rfl⟩⟩)
  have hpoint (x) : Tendsto (fun k => u k x) atTop (𝓝 (v x)) :=
    hlim.tendsto_at (show (e x, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hτ⟩)
  have hv : LipschitzOnWith L v A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply le_of_tendsto ((hpoint x).dist (hpoint y))
    exact hu.mono fun k hk => hk.1.dist_le_mul x hx y hy
  have hρ₀ : ContinuousOn ρ₀ A := by
    have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
        (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
    intro x hx
    exact ((G.limit.flow.metric (-τ)).aFq
      (contMDiffOn_chart_symm.contMDiffAt (e.open_source.mem_nhds (cQ hx)))
      (hD.mfderiv_injective (cQ hx))).1.continuousAt.continuousWithinAt
  have hR₀ : ContinuousOn R₀ A :=
    (G.limit.flow.connection (-τ)).ayr.comp_continuousOn
      (e.continuousOn.mono cQ)
  have hH₀ : ContinuousOn H₀ A :=
    (hφ.continuousOn.mul (hR₀.add ((hv.continuousOn.sub continuousOn_const).div_const τ))).mul hρ₀
  have yAK : IntegrableOn H₀ O :=
    hH₀.integrableOn_of_subset_isCompact (isCompact_closedBall a r) measurableSet_ball hOA
      (measure_ball_lt_top.ne)
  have fpm := G.jZW q
    (isCompact_closedBall a r) cQ hτ
  have hHl : ∀ᵐ x ∂volume.restrict O, Tendsto (fun k => H k x) atTop (𝓝 (H₀ x)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (((G.p34 q x hτ).comp hσ.tendsto_atTop).add
      (((hpoint x).sub_const (n : ℝ)).div_const τ)).const_mul (φ x) |>.mul
        ((fpm.tendsto_at (hOA hx)).comp hσ.tendsto_atTop)
  have hHm : ∀ᶠ k in atTop, AEStronglyMeasurable (H k) (volume.restrict O) := by
    filter_upwards [hu, hσ.tendsto_atTop.eventually
      (G.eWG q (isCompact_closedBall a r) cQ)] with k hk eSV
    let ek := G.aBJ (σ k) q
    obtain ⟨he, hei⟩ := G.drm (σ k) q
    have hD : ek.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
    have hρc : ContinuousOn (ρ k) O := by
      intro x hx
      exact (((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).aFq
        (he.contMDiffAt (ek.open_source.mem_nhds (eSV (hOA hx))))
        (hD.mfderiv_injective (eSV (hOA hx)))).1.continuousAt.continuousWithinAt
    have hRc : ContinuousOn (R k) O :=
      ((S.rescaling (G.subsequence (σ k))).flow.connection (-τ)).ayr.comp_continuousOn
        (ek.continuousOn.mono (hOA.trans eSV))
    exact ((hφ.continuousOn.mul (hRc.add (((hk.1.continuousOn.mono hOA).sub
      continuousOn_const).div_const τ))).mul hρc).aestronglyMeasurable measurableSet_ball
  obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn hφ.continuousOn
  let D := max D₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  obtain ⟨Cρ, hCρ, hρb⟩ := G.jZX
    q (isCompact_closedBall a r) cQ hτ
  obtain ⟨CR, hCR, hRb⟩ := G.yAL P q hr hτ lC
  have hHb : ∀ᶠ k in atTop, ∀ᵐ x ∂volume.restrict O,
      ‖H k x‖ ≤ D * (CR + (C + (n : ℝ)) / τ) * Cρ := by
    filter_upwards [hu, hσ.tendsto_atTop.eventually hρb, hσ.tendsto_atTop.eventually hRb]
      with k hk hkρ hkR
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxA := hOA hx
    have hub := hk.2 x hxA
    have yAM : |R k x| ≤ CR := by rw [abs_of_nonneg (hkR x hxA).1]; exact (hkR x hxA).2
    have eJz : |u k x - (n : ℝ)| ≤ C + (n : ℝ) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hub.1, abs_of_nonneg (Nat.cast_nonneg n)]; linarith)
    have hsum : |R k x + (u k x - (n : ℝ)) / τ| ≤ CR + (C + (n : ℝ)) / τ := by
      apply (abs_add_le _ _).trans
      exact add_le_add yAM (by rw [abs_div, abs_of_pos hτ]; exact div_le_div_of_nonneg_right eJz hτ.le)
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ((hD₀ x hxA).trans (le_max_left _ _)) hsum
      (abs_nonneg _) hD) (hkρ x hxA).1 (abs_nonneg _) (mul_nonneg hD (by positivity))
  refine ⟨yAK, ?_, ?_⟩
  · filter_upwards [hHm, hHb] with k hkm hkb
    exact (memLp_top_of_bound hkm _ hkb).integrable le_top
  · exact tendsto_integral_filter_of_norm_le_const hHm ⟨_, hHb⟩ hHl
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance afop (C : d5.{0} 3) :
    Qk C.carrier := connectedSpace_iff_univ.mpr C.connected
theorem l8R
    {X : Type*} [Qj X] [Qr ℝ X]
    (f : ℕ → X → aaI.aaT 3)
    (g : X → aaI.aaT 3) {K : Set X} (m : ℕ)
    (hf : ∀ᶠ k : ℕ in atTop, ∀ z ∈ K, Qp ℝ ∞ (f k) z)
    (hg : ∀ z ∈ K, Qp ℝ ∞ g z)
    (xO : ∀ a b : Fin 3, Qe
      (fun k => iteratedFDeriv ℝ m (b2z a b ∘ f k))
      (iteratedFDeriv ℝ m (b2z a b ∘ g)) atTop K) :
    Qe (fun k => iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m g) atTop K := by
  obtain ⟨D, hD, hnorm⟩ := mdQ X m
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η := ε / (2 * D)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hD)
  have hc (a b : Fin 3) := Metric.tendstoUniformlyOn_iff.mp (xO a b) η hη
  filter_upwards [hf, Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (hc a))]
    with k hk hkc z hz
  rw [dist_eq_norm]
  have hbound := hnorm (iteratedFDeriv ℝ m g z - iteratedFDeriv ℝ m (f k) z) η hη.le
    (fun a b => by
      have hd := (hkc a b z hz).le
      rw [dist_eq_norm, (b2z a b).iteratedFDeriv_comp_left (hg z hz) hm,
        (b2z a b).iteratedFDeriv_comp_left (hk z hz) hm] at hd
      have hsub : (b2z a b).compContinuousMultilinearMap
          (iteratedFDeriv ℝ m g z - iteratedFDeriv ℝ m (f k) z) =
          (b2z a b).compContinuousMultilinearMap (iteratedFDeriv ℝ m g z) -
          (b2z a b).compContinuousMultilinearMap (iteratedFDeriv ℝ m (f k) z) := by
        ext v
        exact map_sub (b2z a b) _ _
      rw [hsub]
      exact hd)
  apply hbound.trans_lt
  dsimp [η]
  calc
    D * (ε / (2 * D)) = ε / 2 := by field_simp
    _ < ε := by linarith
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
theorem p50
    (q : G.f9.carrier) (k : ℕ) (t : ℝ)
    (x : Qa ℝ (Fin 3))
    (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (hxe : (extChartAt (𝓡 3) q).symm x ∈ G.exhaustion k) (a b : Fin 3) :
    G.f9.ahT q
      (fun s y v w => bX6 G.f9
        (S.term (G.subsequence k)).carrier
        ((S.term (G.subsequence k)).flow.flow.metric s) (G.embedding k) y v w)
      a b (t, x) =
    ((S.term (G.subsequence k)).flow.flow.metric t).c7
      (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  simpa only [d5.ahT, add_sub_cancel_right] using
    S.p5U G q k (t + 1) x hx hxe a b
theorem p51
    (q : G.f9.carrier)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qc K)
    (hKt : ∀ z ∈ K, z.1 < 0)
    (hKc : ∀ z ∈ K, z.2 ∈ (extChartAt (𝓡 3) q).target) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ K, Qp ℝ ∞
      (fun w : ℝ × Qa ℝ (Fin 3) =>
        ((S.term (G.subsequence k)).flow.flow.metric w.1).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) w.2) z := by
  have hKx : Qc (Prod.snd '' K) := hK.image continuous_snd
  have yGk : Prod.snd '' K ⊆ (extChartAt (𝓡 3) q).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKc z hz
  filter_upwards [S.mdP G q hKx yGk]
    with k hk z hz
  let cJl := Poincare.Geometry.bY.ad8.asr
    (S.term (G.subsequence k)).flow.flow
    (show Iio (0 : ℝ) ⊆ Iic 0 from fun t ht => show t ≤ 0 from ht.le)
    ordConnected_Iio (show (Iio (0 : ℝ)).Nontrivial from
      ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩)
  exact cJl.smooth.cbK isOpen_Iio
    (hk z.2 (mem_image_of_mem _ hz)).contMDiffAt (hKt z hz)
theorem yGl
    (q : G.f9.carrier) (z : ℝ × Qa ℝ (Fin 3))
    (ht : z.1 < 0) (hx : z.2 ∈ (extChartAt (𝓡 3) q).target) :
    Qp ℝ ∞ (fun w : ℝ × Qa ℝ (Fin 3) =>
      (G.m4.metric (w.1 + 1)).c7
        (extChartAt (𝓡 3) q).symm w.2) z := by
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx).contMDiffAt
    (extChartAt_target_mem_nhds' hx)
  have hg := G.m4.smooth.cbK isOpen_Iio hc
    (show z.1 + 1 ∈ Iio (1 : ℝ) by change z.1 + 1 < 1; linarith)
  exact hg.comp z ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
theorem mdT
    (q : G.f9.carrier) (m : ℕ)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qc K)
    (hKt : ∀ z ∈ K, z.1 < 0)
    (hKc : ∀ z ∈ K, z.2 ∈ (extChartAt (𝓡 3) q).target) :
    Qe
      (fun k => iteratedFDeriv ℝ m (fun w : ℝ × Qa ℝ (Fin 3) =>
        ((S.term (G.subsequence k)).flow.flow.metric w.1).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) w.2))
      (iteratedFDeriv ℝ m (fun w : ℝ × Qa ℝ (Fin 3) =>
        (G.m4.metric (w.1 + 1)).c7
          (extChartAt (𝓡 3) q).symm w.2)) atTop K := by
  let c := extChartAt (𝓡 3) q
  let f := fun k (z : ℝ × Qa ℝ (Fin 3)) =>
    ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
      (G.embedding k ∘ c.symm) z.2
  let g := fun z : ℝ × Qa ℝ (Fin 3) =>
    (G.m4.metric (z.1 + 1)).c7 c.symm z.2
  apply l8R f g m
    (S.p51 G q hK hKt hKc)
    (fun z hz => S.yGl G q z
      (hKt z hz) (hKc z hz))
  intro a b
  have hc : Qq (fun z : ℝ × Qa ℝ (Fin 3) => c.symm z.2) K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.comp
      continuous_snd.continuousOn hKc
  obtain ⟨j, hj⟩ := G.aoZ (hK.image_of_continuousOn hc)
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hjN, hN⟩ := S.yFX G q j m K hK
    (fun z hz => ⟨hKt z hz, hKc z hz, hj (mem_image_of_mem _ hz)⟩) ε hε
  filter_upwards [eventually_ge_atTop N] with k hk z hz
  let fs := G.f9.ahT q
    (fun t x v w => bX6 G.f9
      (S.term (G.subsequence k)).carrier ((S.term (G.subsequence k)).flow.flow.metric t)
      (G.embedding k) x v w) a b
  have heq : fs =ᶠ[𝓝 z] (b2z a b ∘ f k) := by
    have hcx := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q (hKc z hz)).contMDiffAt
      (extChartAt_target_mem_nhds' (hKc z hz))
    filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' (hKc z hz)),
      (hcx.continuousAt.comp continuousAt_snd).preimage_mem_nhds
        ((G.ae9 k).mem_nhds (hmono (hjN.trans hk) (hj (mem_image_of_mem _ hz))))]
      with w hw hwe
    convert! S.p50
      G q k w.1 w.2 hw hwe a b using 1
  have abE : G.f9.ahT q
      (fun t x v w => G.f9.aGK (G.m4.metric (t + 1)) x v w)
      a b = b2z a b ∘ g := by
    funext w
    rfl
  have h := hN k hk a b z hz
  rw [abE, show iteratedFDeriv ℝ m fs z =
    iteratedFDeriv ℝ m (b2z a b ∘ f k) z from
      (heq.iteratedFDeriv ℝ m).self_of_nhds] at h
  rw [dist_eq_norm, norm_sub_rev]
  exact h
theorem p5Y
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    (lC : Metric.closedBall x₀ ρ ⊆ (extChartAt (𝓡 3) q).target) :
    ∃ B : ℝ × Qa ℝ (Fin 3) → aaI.aaT 3,
      Ql ℝ ∞ B (Iic 0 ×ˢ Metric.closedBall x₀ ρ) ∧
      ∀ m K, Qc K → K ⊆ Iic 0 ×ˢ Metric.closedBall x₀ ρ →
        Qe
          (fun k => iteratedFDerivWithin ℝ m
            (fun w : ℝ × Qa ℝ (Fin 3) =>
              ((S.term (G.subsequence k)).flow.flow.metric w.1).c7
                (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) w.2)
            (Iic 0 ×ˢ Metric.closedBall x₀ ρ))
          (iteratedFDerivWithin ℝ m B (Iic 0 ×ˢ Metric.closedBall x₀ ρ)) atTop K := by
  let f := fun k (z : ℝ × Qa ℝ (Fin 3)) =>
    ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
      (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) z.2
  let g := fun z : ℝ × Qa ℝ (Fin 3) =>
    (G.m4.metric (z.1 + 1)).c7 (extChartAt (𝓡 3) q).symm z.2
  let Ω : Set (ℝ × Qa ℝ (Fin 3)) := Iic 0 ×ˢ Metric.closedBall x₀ ρ
  have hconvex : Convex ℝ Ω := (convex_Iic 0).prod (convex_closedBall x₀ ρ)
  have hne : (interior Ω).Nonempty := by
    rw [show Ω = Iic 0 ×ˢ Metric.closedBall x₀ ρ from rfl,
      interior_prod_eq, interior_Iic, interior_closedBall x₀ hρ.ne']
    exact ⟨(-1, x₀), by simp [hρ]⟩
  have hunique := uniqueDiffOn_convex hconvex hne
  apply bcx.yFO hρ f
    (S.j0k G q lC)
    (fun m => iteratedFDeriv ℝ m g) ?_ ?_
  · intro m K hK hKU
    have hKt (z) (hz : z ∈ K) : z.1 < 0 := (hKU hz).1
    have hKc (z) (hz : z ∈ K) : z.2 ∈ (extChartAt (𝓡 3) q).target := lC (hKU hz).2
    have hconv := S.mdT G q m hK hKt hKc
    apply hconv.congr
    filter_upwards [S.p51 G q hK hKt hKc]
      with k hk z hz
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hunique
      ((hk z hz).of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
      ⟨(hKt z hz).le, (hKU hz).2⟩).symm
  · intro K hK hKΩ m
    exact S.yF8 G P adh hcomplete q hρ lC hK hKΩ m
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 4000000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bcx
theorem p5W
    {X Y : Type*} [Qj X] [Qr ℝ X]
    [Qj Y] [Qr ℝ Y]
    (f : ℕ → X → Y) (B : X → Y) (Ω : Set X)
    (hzero : ∀ K : Set X, Qc K → K ⊆ Ω →
      Qe (fun k => iteratedFDerivWithin ℝ 0 (f k) Ω)
        (iteratedFDerivWithin ℝ 0 B Ω) atTop K)
    {z : X} (hz : z ∈ Ω) : Tendsto (fun k => f k z) atTop (𝓝 (B z)) := by
  have nQ := hzero {z} isCompact_singleton (singleton_subset_iff.mpr hz)
  have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → X)).comp_tendstoUniformlyOn nQ
  simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using
    hvalue.tendsto_at (mem_singleton z)
private theorem mdS
    {E : Type*} [Qj E] [Qr ℝ E]
    {f : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (h : Tendsto f atTop (𝓝 B)) (v w : E) :
    Tendsto (fun k => f k v w) atTop (𝓝 (B v w)) :=
  ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (B v)).comp
    (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto B).comp h)
end PoincareMT.bcx
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance afon (C : d5.{0} 3) :
    Qk C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
theorem yGb
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qc K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    (B : ℝ × Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)
    (hconv : ∀ t : ℝ, t ≤ 0 → ∀ x ∈ K,
      Tendsto (fun k => ((S.term (G.subsequence k)).flow.flow.metric t).c7
        (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x) atTop (𝓝 (B (t, x)))) :
    (∀ t : ℝ, t ≤ 0 → ∀ x ∈ K, ∀ v w, B (t, x) v w = B (t, x) w v) ∧
    (∀ t : ℝ, t ≤ 0 → ∀ x ∈ K, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v) := by
  constructor
  · intro t ht x hx v w
    have hvw := bcx.mdS (hconv t ht x hx) v w
    have hwv := bcx.mdS (hconv t ht x hx) w v
    have heq : (fun k : ℕ => ((S.term (G.subsequence k)).flow.flow.metric t).c7
        (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x v w) =
        (fun k : ℕ => ((S.term (G.subsequence k)).flow.flow.metric t).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x w v) := by
      funext k
      exact ((S.term (G.subsequence k)).flow.flow.metric t).symm _ _ _
    rw [heq] at hvw
    exact tendsto_nhds_unique hvw hwv
  · intro t ht x hx
    obtain ⟨a, b, ha, _, hbound⟩ := S.mdR
      G P adh hcomplete q hK hKc (le_max_left 1 (-t))
    have htime : t ∈ Icc (-max 1 (-t)) 0 := ⟨by linarith [le_max_right 1 (-t)], ht⟩
    refine ⟨a, ha, fun v => ?_⟩
    apply ge_of_tendsto (bcx.mdS (hconv t ht x hx) v v)
    exact hbound.mono fun k hk => (hk t htime x hx v).1
theorem yGc
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qc K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    (B : ℝ × Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)
    (hzero : ∀ A : Set (ℝ × Qa ℝ (Fin 3)), Qc A →
      A ⊆ Iic 0 ×ˢ K → Qe
        (fun k => iteratedFDerivWithin ℝ 0
          (fun z : ℝ × Qa ℝ (Fin 3) =>
            ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
              (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) z.2) (Iic 0 ×ˢ K))
        (iteratedFDerivWithin ℝ 0 B (Iic 0 ×ˢ K)) atTop A) :
    (∀ t : ℝ, t ≤ 0 → ∀ x ∈ K, ∀ v w, B (t, x) v w = B (t, x) w v) ∧
    (∀ t : ℝ, t ≤ 0 → ∀ x ∈ K, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v) := by
  apply S.yGb G P adh hcomplete q hK hKc B
  intro t ht x hx
  exact bcx.p5W _ B (Iic 0 ×ˢ K) hzero
    (z := (t, x)) ⟨show t ∈ Iic 0 from ht, hx⟩
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 500000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.cck
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoL (D : d5 3) : Qk D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (K : ∀ k, oz 3 (C k).carrier) (p : ∀ k, (C k).carrier)
  (G : al3 C (fun k t => (K k).flow.metric (t - 1)) p 1)
theorem yJl
    (P : auG)
    (hscalar : Tendsto (fun k => ((K k).flow.connection 0).aF (p k))
      atTop (𝓝 0)) (s : ℝ) (hs : s < 1) :
    (G.m4.connection s).iQ G.base = 0 := by
  obtain ⟨a, b, ha, hb, hb1, hsw⟩ := cmY
    (by norm_num : (0 : ℝ) < 1) isCompact_singleton (singleton_subset_iff.mpr hs)
  let aeN (k : ℕ) : bY 3 (C k).carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (K k).flow.bd3 1
  have hsub (k : ℕ) : Ioo a b ⊆ (fun t : ℝ => t - 1) ⁻¹' Iic 0 := by
    intro t ht
    change t - 1 ≤ 0
    linarith [ht.2]
  let W := G.window aeN (ha.trans hb) hb1.le 0 (fun k => hsub (G.subsequence (k + 0)))
  have hconv := W.gDE s (hsw (mem_singleton s)) G.base
  change Tendsto (fun k => ((K (G.subsequence (k + 0))).flow.connection (s - 1)).iQ
      (G.embedding (k + 0) G.base)) atTop
    (𝓝 ((G.m4.connection s).iQ G.base)) at hconv
  simp only [Nat.add_zero, G.ay7] at hconv
  apply le_antisymm ?_ (Real.sqrt_nonneg _)
  apply le_of_tendsto_of_tendsto hconv (hscalar.comp G.ahP.tendsto_atTop)
  exact Eventually.of_forall fun k => P.bmQ (C (G.subsequence k)).carrier
    (K (G.subsequence k)) (s - 1) 0 (by linarith) le_rfl (p (G.subsequence k))
theorem p5N
    (P : auG)
    (hscalar : Tendsto (fun k => ((K k).flow.connection 0).aF (p k))
      atTop (𝓝 0)) :
    ∀ t : ℝ, t < 1 → ∀ x : G.f9.carrier,
      (G.m4.connection t).iQ x = 0 := by
  have hop := gLc C K p G
  have hbase (t : ℝ) (ht : t < 1) :
      (G.m4.connection t).aF G.base = 0 := by
    have hnorm := yJl C K p G P hscalar t ht
    have hbound := (G.m4.connection t).bkD G.base
    rw [hnorm, mul_zero] at hbound
    exact abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _))
  intro t ht x
  have hshift : (fun s : ℝ => s + (t - 1)) '' Icc 0 1 ⊆ Iio 1 := by
    rintro _ ⟨s, hs, rfl⟩
    change s + (t - 1) < 1
    linarith [hs.2]
  have hne : (Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, by norm_num, 1, by norm_num, by norm_num⟩
  let F := G.m4.translate (t - 1) hshift ordConnected_Icc hne
  have htime : (1 : ℝ) + (t - 1) = t := by ring
  have hsec : ∀ s ∈ Icc 0 1, (F.connection s).ahW := by
    intro s hs y v w
    exact (G.m4.connection (s + (t - 1))).aLF
      y (hop _ (by linarith [hs.2]) y) v w
  have hzero : (F.connection 1).aF G.base = 0 := by
    change (G.m4.connection (1 + (t - 1))).aF G.base = 0
    rw [htime]
    exact hbase t ht
  have h := P.ibo G.f9.carrier 1 (by norm_num)
    F hsec G.base hzero 1 (by norm_num) x
  change (G.m4.connection (1 + (t - 1))).iQ x = 0 at h
  rwa [htime] at h
end PoincareMT.cck
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qi M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {K : oz 3 M} {S : afq K}
theorem ahf.yyi
    (G : ahf S)
    (hscalar : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection (-1)).aF x < 2) :
    ∀ᶠ k in atTop, ∀ x ∈ ((S.rescaling (G.subsequence k)).flow.metric (-1)).ball
      (S.base (G.subsequence k)) 1,
      ((S.rescaling (G.subsequence k)).flow.connection (-1)).aF x < 2 := by
  let A := closure ((G.limit.flow.metric (-1)).ball G.limit.base 2)
  have hA : Qc A := (G.limit.flow.metric (-1)).aLd
    (G.limit.complete (-1) (by norm_num)) G.limit.base 2
  have hcompact : Qc ({(-1 : ℝ)} ×ˢ A) := isCompact_singleton.prod hA
  have bFM := G.yzB (B := 2)
    hcompact (fun p hp ↦ by rw [show p.1 = -1 from hp.1]; norm_num)
    (fun p hp ↦ by rw [show p.1 = -1 from hp.1]; exact hscalar p.2)
  filter_upwards [G.evg (t := -1) (r := 1)
    (C := 2) (by norm_num) G.limit.base (by norm_num) (by norm_num), bFM]
    with k hcover hk x hx
  have hbase : ((G.embedding k).toFun (-1, G.limit.base)).2 = S.base (G.subsequence k) :=
    congrArg Prod.snd (G.ay7 k)
  rw [hbase] at hcover
  obtain ⟨y, hy, rfl⟩ := hcover hx
  exact hk (-1, y) ⟨rfl, subset_closure (by simpa using hy)⟩
namespace aUH
variable {τ : ℝ} (R : aUH K τ)
theorem yzC
    (bqm : ∀ t ≤ 0, (K.flow.connection t).adt)
    {s t : ℝ} (hst : s ≤ t) (ht : t < 0) {A : Set M} (hA : Qv A) :
    (R.flow.metric t).e6 A ≤ (R.flow.metric s).e6 A := by
  apply R.flow.yzD (convex_Iio 0)
    (fun t ht x v ↦ ?_) (hst.trans_lt ht) ht hst hA
  rw [R.e4_scale t ht]
  have htt : τ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos R.ai5.le ht.le
  exact ((K.flow.connection (τ * t)).aH9
    (bqm (τ * t) htt) x (K.au2 (τ * t) htt x) v).1
end aUH
theorem ahf.yyh
    (G : ahf S)
    (bqm : ∀ t ≤ 0, (K.flow.connection t).adt)
    (hvol : ENNReal.ofReal fpi ≤
      (G.limit.flow.metric (-1)).e6
        ((G.limit.flow.metric (-1)).ball G.limit.base (1 / 4))) :
    ∀ᶠ k in atTop, ∀ t ≤ -1, ENNReal.ofReal eyz ≤
      ((S.rescaling (G.subsequence k)).flow.metric t).e6
        (((S.rescaling (G.subsequence k)).flow.metric (-1)).ball
          (S.base (G.subsequence k)) (1 / 2)) := by
  filter_upwards [G.yzE hvol] with k hk t ht
  apply hk.trans
  apply (S.rescaling (G.subsequence k)).yzC
    bqm ht (by norm_num)
  let g := (S.rescaling (G.subsequence k)).flow.metric (-1)
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  change MeasurableSet {x | edist (S.base (G.subsequence k)) x < ENNReal.ofReal (1 / 2)}
  exact (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bfX
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
theorem yzA
    {M : Type*} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qi M] [Qn M] [T3Space M]
    [SecondCountableTopology M] [Qk M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (aeV : aC7 g D) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : M,
      D.aF x = 6 * r ∧ D.iQ x ^ 2 = 12 * r ^ 2 := by
  obtain ⟨r, hr, hsec⟩ := aeV
  refine ⟨r, hr, fun x => ?_⟩
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hsym, d7, hunit, hpair, k, e, horder, bxu, asM, hscalar, hnorm⟩ :=
    D.jf2 hD x
  have hk (i : Fin 3) : k i = r := by
    obtain ⟨u, v, huv, hW⟩ := hunit (e i) (e.orthonormal.1 i)
    have adi := hsec x u v huv.1 huv.2.1 huv.2.2
    have kq := hpair u v u v
    rw [hW, bxu, inner_smul_right, e.inner_eq_ite, if_pos rfl, mul_one] at kq
    have acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 1 := by
      rw [huv.1, huv.2.1, huv.2.2]
      norm_num
    unfold aO.oH at adi
    rw [acN, div_one, kq] at adi
    exact adi
  rw [hscalar, hnorm, hk, hk, hk]
  constructor <;> ring
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qi M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {K : oz 3 M} {S : afq K}
theorem pdT
    (G : ahf S)
    (hcompact : CompactSpace G.limit.carrier.carrier)
    (aDO : ∀ k, ((S.rescaling (G.subsequence k)).flow.connection (-1)).adt)
    (abE : (G.limit.flow.connection (-1)).adt)
    (aeV : aC7
      (G.limit.flow.metric (-1)) (G.limit.flow.connection (-1)))
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ k in atTop, ∀ x : M,
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨((S.rescaling (G.subsequence k)).flow.metric (-1)).toRiemannianMetric⟩
      ((S.rescaling (G.subsequence k)).flow.connection (-1)).a4s
        (aDO k) x ∈ a1Q c := by
  let : CompactSpace G.limit.carrier.carrier := hcompact
  let : PreconnectedSpace G.limit.carrier.carrier :=
    ⟨G.limit.carrier.connected.isPreconnected⟩
  let : Nonempty G.limit.carrier.carrier := ⟨Classical.choose G.limit.carrier.connected.nonempty⟩
  let : ConnectedSpace G.limit.carrier.carrier := ⟨inferInstance⟩
  obtain ⟨r, hr, p3A⟩ := yzA
    (G.limit.flow.connection (-1)) abE aeV
  let P (k : ℕ) (p : G.limit.carrier.carrier) : Prop :=
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨((S.rescaling (G.subsequence k)).flow.metric (-1)).toRiemannianMetric⟩
    ((S.rescaling (G.subsequence k)).flow.connection (-1)).a4s
      (aDO k) ((G.embedding k).toFun (-1, p)).2 ∈ a1Q c
  have hlocal (p : G.limit.carrier.carrier) :
      ∃ U ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ q ∈ U, P k q := by
    have hs := (G.p3B (-1, p) (by norm_num)).comp
      (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))
    have hn := (G.gKW (-1, p) (by norm_num)).comp
      (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))
    have hns := hn.pow 2
    rw [(p3A p).1] at hs
    rw [(p3A p).2] at hns
    have he := yzz
      (D := fun z : ℕ × G.limit.carrier.carrier =>
        (S.rescaling (G.subsequence z.1)).flow.connection (-1))
      (fun z => aDO z.1) (fun z => ((G.embedding z.1).toFun (-1, z.2)).2)
      hr hs hns hc
    change ∀ᶠ z : ℕ × G.limit.carrier.carrier in atTop ×ˢ 𝓝 p, P z.1 z.2 at he
    obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp he
    exact ⟨{q | B q}, hB, hA.mono (fun k hk q hq => hAB hk hq)⟩
  classical
  choose U hU aIB using hlocal
  have hC : IsCompact (univ : Set G.limit.carrier.carrier) := isCompact_univ
  obtain ⟨s, hs⟩ := hC.elim_nhds_subcover' (fun p _ => U p) (fun p _ => hU p)
  have hall : ∀ᶠ k in atTop, ∀ p, P k p := by
    filter_upwards [s.eventually_all.mpr (fun p _ => aIB p.1)] with k hk p
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hs (mem_univ p))
    exact hk q hq p hpq
  filter_upwards [hall, G.p3C hcompact] with k hk hφ x
  obtain ⟨φ, hφ⟩ := hφ
  obtain ⟨p, rfl⟩ := φ.surjective x
  have hh := hk p
  dsimp only [P] at hh
  rw [← hφ p] at hh
  exact hh
end PoincareMT.bfX
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30.Cylinder
open PoincareMT.Proofs.M12
theorem yM1 (origin scale : ℝ) (jg : 0 < scale)
    (J : mO) :
    (alD scale jg origin
      (ap5 origin scale jg J)).domain = J.domain := by
  change afw scale origin '' (am6 scale origin '' J.domain) = J.domain
  ext s
  constructor
  · rintro ⟨t, ⟨r, hr, rfl⟩, rfl⟩
    simpa only [cgv scale jg] using hr
  · intro hs
    exact ⟨am6 scale origin s, ⟨s, hs, rfl⟩,
      cgv scale jg origin s⟩
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
theorem mfm [Nonempty C.carrier]
    (e : abI F C origin scale J.domain U) :
    (ap5 origin scale e.iO J).domain ⊆ F.interval := by
  rintro _ ⟨s, hs, rfl⟩
  apply (F.aXf _).mp
  exact ⟨e.forward s hs (Classical.choice (inferInstance : Nonempty C.carrier))⟩
theorem mfl
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval) :
    ∃ G : bY 3 U J.domain,
      ∀ s (hs : s ∈ J.domain) (x : U) (v w : Qf (𝓡 3) x),
        (G.metric s).inner x v w =
          e.abL s hs x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
  let j5 := etr.{u} 3
  obtain ⟨R⟩ := eO2 F (fOK 3) j5
  let K := ap5 origin scale e.iO J
  let eR := clZ R.realization e hI
  have yM2 := j5.gauges F.point Sigma.fst (dBz F)
    R.realization.e9 R.realization.slices R.realization.oZ
    R.realization.jN R.wC
  obtain ⟨H, ⟨W⟩⟩ := yM2.oNE R.equation U K eR
  obtain ⟨N⟩ := M13.fNN K W.flow scale e.iO origin
  have hJ := yM1 origin scale e.iO J
  have hsub : J.domain ⊆ (alD scale e.iO origin K).domain := by
    rw [hJ]
  let G : bY 3 U J.domain := Poincare.Geometry.bY.ad8.asr
    N.flow hsub J.ordConnected J.nontrivial
  refine ⟨G, ?_⟩
  intro s hs x v w
  change (N.flow.metric s).inner x v w = _
  rw [N.ahN, W.ahN]
  change scale * (H.metric (origin + s / scale)).inner x v w = _
  rw [eO4 R.realization e hI H ⟨s, hs⟩
    (R.ag2 (origin + s / scale)) x v w]
  exact mul_div_cancel₀ _ e.iO.ne'
end PoincareMT.M30.Cylinder
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option synthInstance.maxHeartbeats 400000 in
theorem yQ8
    (bFE : c3z.{0, 0, 0, 0, 0})
    {s' s : ℝ} {T0 : ℝ≥0∞} {J : ℕ → Set ℝ}
    (hzero : s' < 0 ∧ 0 < s)
    {S : auw 3 s' s}
    (G : adL S)
    (axR : ∀ k, bY 3 (S.carrier k).carrier (J k))
    (htime : ∀ A : ℝ, 0 < A → ENNReal.ofReal A < T0 →
      ∀ᶠ k in atTop, Icc (-A) 0 ⊆ J k)
    (F : bY 3 G.f9.carrier (acV T0)) :
    let ψ := fun (k : ℕ) (x : G.f9.carrier) =>
      ((G.embedding k).toFun (0, x)).2
    let f := fun (q : G.f9.carrier) k
        (z : ℝ × EuclideanSpace ℝ (Fin 3)) =>
      ((axR (G.subsequence k)).metric z.1).c7
        (ψ k ∘ (extChartAt (𝓡 3) q).symm) z.2
    let g := fun (q : G.f9.carrier)
        (z : ℝ × EuclideanSpace ℝ (Fin 3)) =>
      (F.metric z.1).c7 (extChartAt (𝓡 3) q).symm z.2
    (∀ (q : G.f9.carrier) (m : ℕ)
        (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))),
      IsCompact K → K ⊆ acV T0 ×ˢ
        (extChartAt (𝓡 3) q).target →
      TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ m (f q k)
          (acV T0 ×ˢ (extChartAt (𝓡 3) q).target))
        (iteratedFDerivWithin ℝ m (g q)
          (acV T0 ×ˢ (extChartAt (𝓡 3) q).target)) atTop K) →
    (∀ t ∈ acV T0, ∀ x : G.f9.carrier,
      Tendsto (fun k =>
        ((axR (G.subsequence k)).connection t).agn (ψ k x))
        atTop (𝓝 0)) →
    ∀ t ∈ acV T0, ∀ x : G.f9.carrier,
      Tendsto (fun k =>
        ((axR (G.subsequence k)).connection t).aF (ψ k x))
        atTop (𝓝 ((F.connection t).aF x)) ∧
      Tendsto (fun k =>
        ((axR (G.subsequence k)).connection t).iQ (ψ k x))
        atTop (𝓝 ((F.connection t).iQ x)) ∧
      (F.connection t).aaO x := by
  classical
  intro ψ f g qO aDz t ht x
  have ag1 := yQ9 bFE hzero G axR htime F qO
  let c := extChartAt (𝓡 3) x
  let p := c x
  have hp : p ∈ c.target := mem_extChartAt_target x
  have hcx : c.symm p = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨h, Dh, V, hVo, hpV, hV, heq⟩ :=
    G.f9.bDa (F.metric t) x t p hp
  have hg : ∀ᶠ y in 𝓝 p, ∀ a b : Fin 3,
      h.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      G.f9.ahT x
        (fun _ y v w => G.f9.aGK (F.metric t) y v w) a b (t, y) :=
    Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have iC4 (r : ℕ) (_hr : r ≤ 2) (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => ((axR (G.subsequence k)).metric t).c7
          (ψ k ∘ c.symm) y (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) p) atTop
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => h.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)) := by
    rw [G.f9.bXw
      x _ t p h hg r a b]
    exact ag1 x p hp t ht r a b
  have af9 : IsCompact ({x} : Set G.f9.carrier) := isCompact_singleton
  obtain ⟨N, hN⟩ := G.aoZ af9
  have jw : ∀ᶠ k : ℕ in atTop, ∀ᶠ y in 𝓝 p,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ k ∘ c.symm) y ∧
        Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ k ∘ c.symm) y) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    let W := c.target ∩ c.symm ⁻¹' G.exhaustion k
    have hW : IsOpen W :=
      (contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target x) (G.ae9 k)
    have hpW : p ∈ W := by
      refine ⟨hp, ?_⟩
      change c.symm p ∈ G.exhaustion k
      rw [hcx]
      exact G.auQ hk (hN (mem_singleton x))
    filter_upwards [hW.mem_nhds hpW] with y hy
    have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
      (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy.1).contMDiffAt
        (extChartAt_target_mem_nhds' hy.1)
    have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ k) (c.symm y) :=
      (G.embedding k).aVQ (G.ae9 k) hzero hy.2
    refine ⟨hf.comp y hc, ?_⟩
    rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    exact ((G.embedding k).f0Z
      (G.ae9 k) hzero hy.2).comp hi.injective
  have hd : Tendsto (fun k =>
      ((axR (G.subsequence k)).connection t).agn
        ((ψ k ∘ c.symm) p)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, hcx] using aDz t ht x
  obtain ⟨hscalar, yZ⟩ :=
    p7J
      (fun k : ℕ => (axR (G.subsequence k)).connection t)
      (fun k => ψ k ∘ c.symm) Dh p jw iC4 hd
  have hnorm := aO.fYz
    (fun k : ℕ => (axR (G.subsequence k)).connection t)
    (fun k => ψ k ∘ c.symm) Dh (fun _ : ℕ => p) p jw iC4
  have d7 : ∀ y ∈ V, ∀ u v : TangentSpace (𝓡 3) y,
      h.inner y u v = (F.metric t).inner (c.symm y)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y u)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y v) := by
    intro y hy
    have hB : h.jd y = (F.metric t).c7 c.symm y := by
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro a
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      exact heq y hy a
    intro u v
    exact congrArg (fun B => B u v) hB
  have hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm V :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).mono hV
  have mfo : Dh.aF p = (F.connection t).aF x := by
    have hs := Dh.av9 (F.connection t)
      hVo hsmooth d7 hpV
    simpa only [hcx] using hs
  have mfp :
      Dh.aaO p ↔ (F.connection t).aaO x := by
    have hs := Dh.bOd (F.connection t)
      hVo hsmooth d7 hpV
    simpa only [hcx] using hs
  have icR : Dh.iQ p = (F.connection t).iQ x := by
    have hn := G.f9.exA
      (F.metric t) (F.connection t) x t p hp h Dh hg
    change Dh.iQ p = (F.connection t).iQ (c.symm p) at hn
    rw [hcx] at hn
    exact hn
  rw [mfo] at hscalar
  rw [icR] at hnorm
  refine ⟨?_, ?_, mfp.mp yZ⟩
  · simpa only [Function.comp_apply, hcx] using hscalar
  · simpa only [Function.comp_apply, hcx] using hnorm
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
open ami
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
variable {a b : ℝ} {S : auw 3 a b}
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem yLW
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qc K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m
        (((S.flow (G.subsequence k)).flow.metric 0).c7
          ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
            (extChartAt (𝓡 3) q).symm)) x‖ ≤ B := by
  classical
  let c := extChartAt (𝓡 3) q
  let ψ (k : ℕ) : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun y => ((G.embedding k).toFun (0, y)).2
  let f (k : ℕ) (i j : Fin 3) (x : Qa ℝ (Fin 3)) :=
    G.f9.ahT q
      (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)) i j (0, x)
  let g (i j : Fin 3) (x : Qa ℝ (Fin 3)) :=
    G.f9.ahT q
      (fun t y v w => G.f9.aGK (G.m4.w9 t) y v w) i j (0, x)
  have hconv (i j : Fin 3) : Qe
      (fun k => iteratedFDeriv ℝ m (f k i j)) (iteratedFDeriv ℝ m (g i j)) atTop K :=
    G.j0c q m i j 0 hzero K hK hKc
  have hdiff (i j : Fin 3) (x : Qa ℝ (Fin 3)) (hx : x ∈ K) :
      Qp ℝ ∞ (g i j) x :=
    (G.m4.eyJ q i j (0, x) hzero (hKc hx)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have xO (i j : Fin 3) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k i j) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (fun x hx => ((hdiff i j x hx).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).continuousWithinAt)
    refine ⟨max (B + 1) 0, le_max_right _ _, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv i j) 1 zero_lt_one]
      with k hk x hx
    apply le_trans _ (le_max_left (B + 1) 0)
    exact (norm_le_norm_add_norm_sub (iteratedFDeriv ℝ m (g i j) x)
      (iteratedFDeriv ℝ m (f k i j) x)).trans
        (add_le_add (hB x hx) (by simpa only [dist_eq_norm] using (hk x hx).le))
  choose B hB hbound using xO
  let C := ∑ i : Fin 3, ∑ j : Fin 3, B i j
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB i j
  have hBC (i j : Fin 3) : B i j ≤ C := by
    apply (Finset.single_le_sum (fun j _ => hB i j) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hB i j)
      (Finset.mem_univ i)
  obtain ⟨D, hD, hnorm⟩ := mdQ
    (Qa ℝ (Fin 3)) m
  have hc : Qq c.symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨j, hj⟩ := G.aoZ (hK.image_of_continuousOn hc)
  refine ⟨D * C, mul_nonneg hD.le hC, ?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hbound i)),
    eventually_ge_atTop j] with k hk hjk x hx
  let gk := (S.flow (G.subsequence k)).flow.metric 0
  let A := gk.c7 (ψ k ∘ c.symm)
  have fpD := G.auQ hjk (hj (mem_image_of_mem _ hx))
  have hcx := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q (hKc hx)).contMDiffAt
    (extChartAt_target_mem_nhds' (hKc hx))
  have hψ := (G.embedding k).aVQ (G.ae9 k) hzero fpD
  have hA : Qp ℝ ∞ A x := gk.aii (hψ.comp x hcx)
  apply hnorm _ C hC
  intro i l
  have heq : f k i l =ᶠ[𝓝 x] b2z i l ∘ A := by
    filter_upwards [extChartAt_target_mem_nhds' (hKc hx),
      hcx.continuousAt.preimage_mem_nhds ((G.ae9 k).mem_nhds fpD)]
      with y hy hye
    have hcy := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
    have hψy := (G.embedding k).aVQ (G.ae9 k) hzero hye
    have hd : mfderiv (𝓡 3) (𝓡 3) (ψ k ∘ c.symm) y =
        (mfderiv (𝓡 3) (𝓡 3) (ψ k) (c.symm y)).comp
          (mfderiv (𝓡 3) (𝓡 3) c.symm y) :=
      mfderiv_comp y (hψy.mdifferentiableAt (by simp)) (hcy.mdifferentiableAt (by simp))
    change gk.inner (ψ k (c.symm y))
        (mfderiv (𝓡 3) (𝓡 3) (ψ k) (c.symm y)
          (mfderiv (𝓡 3) (𝓡 3) c.symm y (EuclideanSpace.basisFun (Fin 3) ℝ i)))
        (mfderiv (𝓡 3) (𝓡 3) (ψ k) (c.symm y)
          (mfderiv (𝓡 3) (𝓡 3) c.symm y (EuclideanSpace.basisFun (Fin 3) ℝ l))) =
      gk.inner (ψ k (c.symm y))
        (mfderiv (𝓡 3) (𝓡 3) (ψ k ∘ c.symm) y (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (mfderiv (𝓡 3) (𝓡 3) (ψ k ∘ c.symm) y (EuclideanSpace.basisFun (Fin 3) ℝ l))
    rw [hd]
    rfl
  have hderiv := (heq.iteratedFDeriv ℝ m).self_of_nhds
  rw [(b2z i l).iteratedFDeriv_comp_left hA
    (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)] at hderiv
  exact (hderiv ▸ hk i l x hx).trans (hBC i l)
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem yLZ
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qc K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ∀ v,
      α * ‖v‖ ^ 2 ≤ ((S.flow (G.subsequence k)).flow.metric 0).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘ (extChartAt (𝓡 3) q).symm) x v v ∧
      ((S.flow (G.subsequence k)).flow.metric 0).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘ (extChartAt (𝓡 3) q).symm) x v v ≤
          β * ‖v‖ ^ 2 := by
  let c := extChartAt (𝓡 3) q
  let B := (G.m4.flow.metric 0).c7 c.symm
  have lC {x : Qa ℝ (Fin 3)} (hx : x ∈ K) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q (hKc hx)).contMDiffAt
      (extChartAt_target_mem_nhds' (hKc hx))
  have hB : Qq B K := fun x hx =>
    ((G.m4.flow.metric 0).aii
      (lC hx)).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ K, ∀ v : Qa ℝ (Fin 3), v ≠ 0 → 0 < B x v v := by
    intro x hx v hv
    apply (G.m4.flow.metric 0).pos
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (hKc hx)
    intro hz
    apply hv
    apply hi.injective
    rw [map_zero]
    convert! hz using 1
  obtain ⟨α, hα, jG⟩ := b4G hK hB hpos
  obtain ⟨β, hβ⟩ := hK.exists_bound_of_continuousOn (f := B) hB
  have hc : Qq c.symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  have himage := hK.image_of_continuousOn hc
  obtain ⟨j, hj⟩ := G.aoZ himage
  refine ⟨α / 2, 2 * max β 1, by positivity, by positivity, ?_⟩
  filter_upwards [G.gK9 himage hzero
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop j] with k hk hjk x hx v
  let ψ : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun y => ((G.embedding k).toFun (0, y)).2
  let w := mfderiv (𝓡 3) (𝓡 3) c.symm x v
  have mK := hk (c.symm x) (mem_image_of_mem _ hx) w
  have he := (G.embedding k).aVQ (G.ae9 k) hzero
    (G.auQ hjk (hj (mem_image_of_mem _ hx)))
  have hd : mfderiv (𝓡 3) (𝓡 3) (ψ ∘ c.symm) x =
      (mfderiv (𝓡 3) (𝓡 3) ψ (c.symm x)).comp (mfderiv (𝓡 3) (𝓡 3) c.symm x) :=
    mfderiv_comp x (he.mdifferentiableAt (by simp)) ((lC hx).mdifferentiableAt (by simp))
  have heq : aL1 G.m4 (S.flow (G.subsequence k))
      (G.embedding k) 0 (c.symm x) w w =
      ((S.flow (G.subsequence k)).flow.metric 0).c7 (ψ ∘ c.symm) x v v := by
    unfold RiemannianMetric.c7
    rw [hd]
    rfl
  have href : G.f9.aGK (G.m4.w9 0) (c.symm x) w w =
      B x v v := rfl
  rw [heq, href] at mK
  have j4 : B x v v ≤ max β 1 * ‖v‖ ^ 2 := by
    apply (le_abs_self _).trans
    calc
      |B x v v| ≤ ‖B x‖ * (‖v‖ * ‖v‖) := by
        simpa only [Real.norm_eq_abs, mul_assoc] using (B x).le_opNorm₂ v v
      _ ≤ max β 1 * ‖v‖ ^ 2 := by
        simpa only [pow_two] using
          mul_le_mul_of_nonneg_right ((hβ x hx).trans (le_max_left β 1))
            (mul_nonneg (norm_nonneg v) (norm_nonneg v))
  have hnonneg : 0 ≤ B x v v := le_trans (by positivity) (jG x hx v)
  constructor
  · nlinarith [jG x hx v, mK.1]
  · nlinarith [mK.2]
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qi M] [Qn M] [T2Space M] [T3Space M]
variable [SecondCountableTopology M] [Qk M]
theorem aFS.wcf
    {K : oz 3 M} {p : M} {b : ℝ}
    (A : aFS K p b)
    (aeV : aC7 (A.target.flow.metric 0)
      (A.target.flow.connection 0)) :
    cSt (K.flow.connection b) := by
  obtain ⟨c, hc, hsec⟩ := aeV
  have d7 : ame (K.flow.metric b) (A.target.flow.metric 0)
      (Diffeomorph.refl (𝓡 3) M ∞) A.scale := by
    intro x v w
    simpa [Diffeomorph.coe_refl, mfderiv_id] using A.ahN 0 x v w
  have hinner (x : M) (v w : Qf (𝓡 3) x) :
      (A.target.flow.metric 0).inner x v w = A.scale * (K.flow.metric b).inner x v w := by
    simpa using A.ahN 0 x v w
  refine ⟨c * A.scale, mul_pos hc A.iO, fun x v w => ?_⟩
  have kq := Homothety.d4j
    (K.flow.metric b) (A.target.flow.metric 0) (Diffeomorph.refl (𝓡 3) M ∞)
    A.scale d7 (K.flow.connection b) (A.target.flow.connection 0) x v w v w
  simp only [Diffeomorph.coe_refl, mfderiv_id] at kq
  apply mul_left_cancel₀ A.iO.ne'
  calc
    A.scale * (K.flow.connection b).jW x v w v w =
        (A.target.flow.connection 0).jW x v w v w := kq.symm
    _ = c * ((A.target.flow.metric 0).inner x v v *
          (A.target.flow.metric 0).inner x w w -
          (A.target.flow.metric 0).inner x v w ^ 2) :=
      (A.target.flow.connection 0).g7y x c
        ((A.target.flow.connection 0).cOk x c (hsec x)) v w
    _ = A.scale * (c * A.scale * ((K.flow.metric b).inner x v v *
          (K.flow.metric b).inner x w w - (K.flow.metric b).inner x v w ^ 2)) := by
      rw [hinner, hinner, hinner]
      ring
theorem aXn.wcg
    (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qd (Qa ℝ (Fin 3)) M]
            [Qg (𝓡 3) ∞ M] [Qi M] [Qn M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
            (K : oz 3 M),
            Qc (univ : Set M) → ¬ aWx K →
            (Nonempty (aDp .bFK (univ : Set M)) ∨
              Nonempty (aDp .boG (univ : Set M))) ∨
            ∃ (p : M) (b : ℝ), b ≤ 0 ∧
              ∃ A : aFS K p b,
                ¬ aC7 (A.target.flow.metric 0)
                  (A.target.flow.connection 0) ∧
                Nonempty (dcm A.target 0 epsilon C) := by
  classical
  obtain ⟨l8, he₀, hcompact⟩ := P.jJJ
  refine ⟨l8, he₀, fun epsilon he eSr => ?_⟩
  obtain ⟨C, hC, csR⟩ := hcompact epsilon he eSr
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K hc aLq
  obtain ⟨b, hb, hbad⟩ : ∃ b : ℝ, b ≤ 0 ∧ ¬ cSt (K.flow.connection b) := by
    by_contra h
    apply aLq
    intro b hb
    by_contra hbad
    exact h ⟨b, hb, hbad⟩
  let p : M := Classical.choice inferInstance
  obtain ⟨A⟩ := P.normalization M K p b hb
  have hn : ¬ aC7 (A.target.flow.metric 0)
      (A.target.flow.connection 0) := fun h =>
    hbad (A.wcf h)
  obtain ⟨H⟩ := csR A.target hc
  obtain ⟨H⟩ := H.jJJ
  cases H with
  | round h _ => exact (hn h).elim
  | o9P S => exact Or.inl S.component
  | eR0 T => exact Or.inr ⟨p, b, hb, A, hn, ⟨T⟩⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wfI
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (q : G.limit.carrier.carrier) {K : Set G.limit.carrier.carrier}
    (hK : Qc K) (aHh : K ⊆ (extChartAt (𝓡 3) q).source)
    {ι : Type*} (f : ι → E → G.limit.carrier.carrier)
    (hf : ∀ i, ∃ U, IsOpen U ∧ (0 : E) ∈ U ∧
      Qh (𝓡 3) (𝓡 3) ∞ (f i) U)
    (hmap : ∀ i, f i 0 ∈ K)
    (m : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hfj : ∀ i j, 1 ≤ j → j ≤ m + 1 →
      ‖iteratedFDeriv ℝ j ((extChartAt (𝓡 3) q) ∘ f i) 0‖ ≤ C)
    {J : Set ℝ} (hJ : Qc J) (cHz : J ⊆ Iic 0)
    (τ : ℕ → ℝ) (hτ : ∀ k, τ k ∈ J)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ (i : ι) (j : ℕ), j ≤ m →
      ‖iteratedFDeriv ℝ j (fun y => ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY
          (fun x => ((e k).toFun (0, f i x)).2) y -
        (G.limit.flow.flow.metric (τ k)).aiY (f i) y) 0‖ ≤ η := by
  let c := extChartAt (𝓡 3) q
  let α := fun i => c ∘ f i
  let L := c '' K
  have hL : Qc L := hK.image_of_continuousOn
    ((continuousOn_extChartAt q).mono aHh)
  have hLc : L ⊆ c.target := image_subset_iff.mpr fun x hx => c.map_source (aHh hx)
  have hα (i : ι) : Qp ℝ ∞ (α i) 0 := by
    obtain ⟨U, hU, h0, hfi⟩ := hf i
    exact contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_extChartAt (n := ∞) (x := q)).contMDiffAt
        (by simpa only [extChartAt_source] using
          (isOpen_extChartAt_source (I := 𝓡 3) q).mem_nhds (aHh (hmap i)))).comp 0
          (hfi.contMDiffAt (hU.mem_nhds h0)))
  let B := fun k y => ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY
      (fun x => ((e k).toFun (0, c.symm x)).2) y -
    (G.limit.flow.flow.metric (τ k)).aiY c.symm y
  obtain ⟨hlocal, nQ⟩ := hconv.lDn
    nT hJ cHz τ hτ (ContinuousLinearEquiv.refl ℝ E) (isOpen_extChartAt_target q)
    (contMDiffOn_extChartAt_symm (n := ∞) q)
  have hb := bmS.peI
    (B := B) (f := α) (fun _ : ι => (0 : E)) hL hLc hα
    (fun i => mem_image_of_mem c (hmap i)) hlocal m hC hfj
    (fun j _ => nQ j L hL hLc) hη
  obtain ⟨k₀, hk₀⟩ := G.aoZ₉₉ hK
  filter_upwards [hb, eventually_ge_atTop k₀] with k hkb hkk i j hj
  obtain ⟨U, hU, h0, hfi⟩ := hf i
  let V := U ∩ (f i) ⁻¹' (c.source ∩ G.exhaustion k)
  have hV : IsOpen V := hfi.continuousOn.isOpen_inter_preimage hU
    ((isOpen_extChartAt_source (I := 𝓡 3) q).inter (G.ae9 k))
  have h0V : (0 : E) ∈ V := ⟨h0, aHh (hmap i),
    G.auQ hkk (hk₀ (hmap i))⟩
  have hαV : Ql ℝ ∞ (α i) V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_extChartAt (n := ∞) (x := q)).comp
      (hfi.mono inter_subset_left)
      (fun y hx => by
        change f i y ∈ (chartAt E q).source
        simpa only [c, extChartAt_source] using hx.2.1)
  have heq : (fun y => (B k (α i y)).bilinearComp
      (fderiv ℝ (α i) y) (fderiv ℝ (α i) y)) =ᶠ[𝓝 (0 : E)]
      (fun y => ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY
          (fun x => ((e k).toFun (0, f i x)).2) y -
        (G.limit.flow.flow.metric (τ k)).aiY (f i) y) := by
    filter_upwards [hV.mem_nhds h0V] with y hy
    have hct : α i y ∈ c.target := c.map_source hy.2.1
    have hc : c.symm (α i y) = f i y := c.left_inv hy.2.1
    have hcs := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hct)
    have hes := ((e k).fj0 (t := 0) le_rfl).contMDiffAt
      ((G.ae9 k).mem_nhds hy.2.2)
    let ψ := fun x => ((e k).toFun (0, c.symm x)).2
    have hψ : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (α i y) := by
      rw [← hc] at hes
      exact (hes.comp _ hcs).mdifferentiableAt (by simp)
    have hcomp : ψ ∘ α i =ᶠ[𝓝 y] (fun x => ((e k).toFun (0, f i x)).2) := by
      filter_upwards [hV.mem_nhds hy] with z hz
      dsimp only [ψ, α, Function.comp_apply]
      rw [c.left_inv hz.2.1]
    have lFk : c.symm ∘ α i =ᶠ[𝓝 y] f i := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact c.left_inv hz.2.1
    have hdiff := (hαV.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
    have hsource := ((S.term (G.subsequence k)).flow.flow.metric (τ k)).d37
      hψ hdiff hcomp
    have abE := (G.limit.flow.flow.metric (τ k)).d37
      (hcs.mdifferentiableAt (by simp)) hdiff lFk
    ext v w
    exact congrArg₂ (fun a b : ℝ => a - b)
      (congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) hsource)
      (congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) abE)
  rw [← (heq.iteratedFDeriv ℝ j).self_of_nhds]
  exact hkb i j hj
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
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wep
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (q : G.limit.carrier.carrier) {p : Qa ℝ (Fin 3)}
    (hp : p ∈ (extChartAt (𝓡 3) q).target) :
    Tendsto (fun z : ℕ × Qa ℝ (Fin 3) ↦
      ((S.term (G.subsequence z.1)).flow.flow.connection 0).aF
        ((e z.1).toFun (0, (extChartAt (𝓡 3) q).symm z.2)).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.flow.connection 0).aF
        ((extChartAt (𝓡 3) q).symm p))) := by
  let c := extChartAt (𝓡 3) q
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.limit.carrier.bDa
    (G.limit.flow.flow.metric 0) q 0 p hp
  have hg := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  let φ := fun (z : ℕ × Qa ℝ (Fin 3)) y ↦ ((e z.1).toFun (0, c.symm y)).2
  have hφ : ∀ᶠ z : ℕ × Qa ℝ (Fin 3) in atTop ×ˢ 𝓝 p,
      ∀ᶠ y in 𝓝 z.2, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (φ z) y ∧
        Function.Injective (mfderiv (𝓡 3) (𝓡 3) (φ z) y) := by
    filter_upwards [lDA (G := G) q hp] with z hz
    let W := c.target ∩ c.symm ⁻¹' G.exhaustion z.1
    have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 z.1)
    filter_upwards [hW.mem_nhds hz] with y hy
    exact (e z.1).jKy (G.ae9 z.1) q hy.1 hy.2
  have hscalar := aO.weq
    (fun z : ℕ × Qa ℝ (Fin 3) ↦ (S.term (G.subsequence z.1)).flow.flow.connection 0)
    φ D (fun z ↦ z.2) p hφ (by
      intro r _ a b
      rw [G.limit.carrier.bXw
        q _ 0 p g hg r a b]
      exact hconv.pb8 nT q hp r a b)
  rw [G.limit.carrier.dpg
    (G.limit.flow.flow.metric 0) (G.limit.flow.flow.connection 0) q 0 p hp g D hg] at hscalar
  exact hscalar
theorem gDj
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (p : G.limit.carrier.carrier) :
    Tendsto (fun z : ℕ × G.limit.carrier.carrier ↦
      ((S.term (G.subsequence z.1)).flow.flow.connection 0).aF
        ((e z.1).toFun (0, z.2)).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.flow.connection 0).aF p)) := by
  let c := extChartAt (𝓡 3) p
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hn := (hconv.wep nT p
    (c.map_source hp)).comp (tendsto_id.prodMap (continuousAt_extChartAt p).tendsto)
  change Tendsto (fun z : ℕ × G.limit.carrier.carrier ↦
      ((S.term (G.subsequence z.1)).flow.flow.connection 0).aF
        ((e z.1).toFun (0, c.symm (c z.2))).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.flow.connection 0).aF (c.symm (c p)))) at hn
  rw [c.left_inv hp] at hn
  apply hn.congr'
  filter_upwards [tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡 3) p)] with z hz
  rw [c.left_inv hz]
theorem eau
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    {A : Set G.limit.carrier.carrier} (hA : Qc A) :
    Qe (fun k x ↦
      ((S.term (G.subsequence k)).flow.flow.connection 0).aF
        ((e k).toFun (0, x)).2)
      (G.limit.flow.flow.connection 0).aF atTop A := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hlocal (p : G.limit.carrier.carrier) :
      ∃ U ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ x ∈ U,
        dist ((G.limit.flow.flow.connection 0).aF x)
          (((S.term (G.subsequence k)).flow.flow.connection 0).aF
            ((e k).toFun (0, x)).2) < ε := by
    have hlim : Tendsto (fun z : ℕ × G.limit.carrier.carrier ↦
        (G.limit.flow.flow.connection 0).aF z.2) (atTop ×ˢ 𝓝 p)
        (𝓝 ((G.limit.flow.flow.connection 0).aF p)) :=
      ((G.limit.flow.flow.connection 0).ayr.continuousAt.tendsto
        (x := p)).comp tendsto_snd
    have hd := hlim.dist (hconv.gDj nT p)
    have zL := hd.eventually (gt_mem_nhds (by simpa only [dist_self] using hε))
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp zL
    exact ⟨{x | Q x}, hQ, hP.mono (fun k hk x hx ↦ hPQ hk hx)⟩
  choose U hU hbound using hlocal
  obtain ⟨s, _, hs⟩ := hA.elim_nhds_subcover U (fun x _ ↦ hU x)
  filter_upwards [s.eventually_all.mpr (fun x _ ↦ hbound x)] with k hk x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
  exact hk p hp x hxp
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 500000
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.Calculus
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae5d (C : d5.{0} 3) :
    Qk C.carrier := connectedSpace_iff_univ.mpr C.connected
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
  (hconv : aqw G e)
  (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
    s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
      ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
  {J : Set ℝ} (hJ : Qc J) (bCu : J ⊆ Iic 0)
  (τ : ℕ → ℝ) (hτ : ∀ k, τ k ∈ J)
include hconv nT hJ bCu hτ
theorem v88
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (lDp : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {f : E → G.limit.carrier.carrier}
    (hf : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ f U)
    {c : ℕ → E → E}
    (ini : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (c k) W)
    (dzW : ∀ K, IsCompact K → K ⊆ V → ∀ m, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (c k) x‖ ≤ C)
    (bW4 : ∀ K, IsCompact K → K ⊆ V → ∃ T,
      IsCompact T ∧ T ⊆ U ∧ ∀ᶠ k in atTop, MapsTo (c k) K T) :
    let A : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ := fun k x =>
      ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY
        (fun y => ((e k).toFun (0, f (c k y))).2) x -
      (G.limit.flow.flow.metric (τ k)).aiY (f ∘ c k) x
    (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) W) ∧
    ∀ m K, IsCompact K → K ⊆ V → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (A k)) (fun _ => 0) atTop K := by
  let F : (k : ℕ) → E → (S.term (G.subsequence k)).carrier.carrier :=
    fun k y => ((e k).toFun (0, f y)).2
  let B := fun k =>
    ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY (F k)
  let B₀ := fun k => (G.limit.flow.flow.metric (τ k)).aiY f
  let D := fun k y => ((B k (c k y)) - B₀ k (c k y)).bilinearComp
    (fderiv ℝ (c k) y) (fderiv ℝ (c k) y)
  let A := fun k x =>
    ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY (F k ∘ c k) x -
      (G.limit.flow.flow.metric (τ k)).aiY (f ∘ c k) x
  obtain ⟨lDq, lDr⟩ := hconv.lDn
    nT hJ bCu τ hτ lDp hU hf
  obtain ⟨bJd, dDp⟩ := lDm hV
    lDq ini lDr dzW bW4
  have iJ (K : Set E) (hK : IsCompact K) (hKV : K ⊆ V) :
      ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ᶠ k in atTop, EqOn (D k) (A k) W := by
    obtain ⟨K', hK', hKK', cuz⟩ := exists_compact_between hK hV hKV
    obtain ⟨T, hT, hTU, hmap⟩ := bW4 K' hK' cuz
    obtain ⟨j, hj⟩ := G.aoZ
      (hT.image_of_continuousOn (hf.continuousOn.mono hTU))
    refine ⟨interior K', isOpen_interior, hKK', ?_⟩
    filter_upwards [hmap, eventually_ge_atTop j,
      b6v hK' cuz ini] with k a29 hkj hkc x hx
    have hxT := a29 (interior_subset hx)
    have hfx := hf.contMDiffAt (hU.mem_nhds (hTU hxT))
    have hF : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) (F k) (c k x) :=
      (((e k).fjX (G.ae9 k) (t := 0) le_rfl
        (G.auQ hkj (hj (mem_image_of_mem f hxT)))).comp
          (c k x) hfx).mdifferentiableAt (by simp)
    have hc := (hkc x (interior_subset hx)).differentiableAt (by simp)
    change ((B k (c k x)) - B₀ k (c k x)).bilinearComp
      (fderiv ℝ (c k) x) (fderiv ℝ (c k) x) = A k x
    have hsub : ((B k (c k x)) - B₀ k (c k x)).bilinearComp
        (fderiv ℝ (c k) x) (fderiv ℝ (c k) x) =
        (B k (c k x)).bilinearComp (fderiv ℝ (c k) x) (fderiv ℝ (c k) x) -
        (B₀ k (c k x)).bilinearComp (fderiv ℝ (c k) x) (fderiv ℝ (c k) x) := by
      ext v w
      rfl
    rw [hsub]
    exact congrArg₂ (fun v w => v - w)
      (((S.term (G.subsequence k)).flow.flow.metric (τ k)).d37
        hF hc Filter.EventuallyEq.rfl)
      ((G.limit.flow.flow.metric (τ k)).d37
        (hfx.mdifferentiableAt (by simp)) hc Filter.EventuallyEq.rfl)
  change (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
    ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) W) ∧ _
  constructor
  · intro x hx
    obtain ⟨W, hW, hxW, _, hs⟩ := bJd x hx
    obtain ⟨W', hW', hxW', heq⟩ := iJ {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    refine ⟨W ∩ W', hW.inter hW', ⟨hxW, hxW' (mem_singleton x)⟩, ?_⟩
    filter_upwards [hs, heq] with k hks hkeq
    exact (hks.mono inter_subset_left).congr (fun y hy => (hkeq hy.2).symm)
  · intro m K hK hKV
    obtain ⟨W, hW, hKW, heq⟩ := iJ K hK hKV
    apply (dDp m K hK hKV).congr
    filter_upwards [heq] with k hk x hx
    exact (baA hW hk m) (hKW hx)
theorem v89
    {δ : ℝ} {Φ : e8 → G.limit.carrier.carrier}
    (hΦ : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹))
    (p : aZ) (q : ℕ → aZ)
    (hpq : ∀ i, ‖(q i : EuclideanSpace ℝ (Fin 3)) - p‖ < 1 / 2) :
    let U : Set n6 :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ Ioo (-δ⁻¹) δ⁻¹
    let F : ℕ → n6 → G.limit.carrier.carrier :=
      fun i x => Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) (q i)).symm x.1, x.2)
    let A := fun i x =>
      ((S.term (G.subsequence i)).flow.flow.metric (τ i)).aiY
        (fun y => ((e i).toFun (0, F i y)).2) x -
      (G.limit.flow.flow.metric (τ i)).aiY (F i) x
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (A i) W) ∧
    ∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i => iteratedFDeriv ℝ m (A i)) (fun _ => 0) atTop K := by
  let U : Set n6 :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 3 ×ˢ Ioo (-δ⁻¹) δ⁻¹
  let V : Set n6 :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ Ioo (-δ⁻¹) δ⁻¹
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioo
  have hV : IsOpen V := Metric.isOpen_ball.prod isOpen_Ioo
  let f := fun x : n6 =>
    Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm x.1, x.2)
  let F := fun i (x : n6) =>
    Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) (q i)).symm x.1, x.2)
  let c := fun i => eu7 p (q i)
  let A := fun i x =>
    ((S.term (G.subsequence i)).flow.flow.metric (τ i)).aiY
      (fun y => ((e i).toFun (0, F i y)).2) x -
    (G.limit.flow.flow.metric (τ i)).aiY (F i) x
  let D := fun i x =>
    ((S.term (G.subsequence i)).flow.flow.metric (τ i)).aiY
      (fun y => ((e i).toFun (0, f (c i y))).2) x -
    (G.limit.flow.flow.metric (τ i)).aiY (f ∘ c i) x
  let lDp : n6 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hf : ContMDiffOn 𝓘(ℝ, n6) (𝓡 3) ∞ f U :=
    hΦ.comp (byl p).contMDiffOn (fun x hx => ⟨mem_univ _, hx.2⟩)
  obtain ⟨bJd, dDp⟩ := hconv.v88
    nT hJ bCu τ hτ lDp hU hV hf
    (fun x hx => ⟨V, hV, hx, Eventually.of_forall fun i =>
      (pbL p (q i) (hpq i)).mono
        (prod_mono subset_rfl (subset_univ _))⟩)
    (fun K hK hKV m => by
      obtain ⟨C, _, hC⟩ := pbM
        p q hpq hK (fun x hx => ⟨(hKV hx).1, mem_univ _⟩) m
      exact ⟨C, Eventually.of_forall hC⟩)
    (fun K hK hKV => by
      refine ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ×ˢ (Prod.snd '' K),
        (isCompact_closedBall _ _).prod (hK.image continuous_snd), ?_, ?_⟩
      · intro x hx
        refine ⟨Metric.mem_ball.mpr
          ((Metric.mem_closedBall.mp hx.1).trans_lt (by norm_num)), ?_⟩
        rcases hx.2 with ⟨y, hy, hyx⟩
        exact hyx ▸ (hKV hy).2
      · apply Eventually.of_forall
        intro i x hx
        constructor
        · simpa only [Metric.mem_closedBall, dist_zero_right] using
            pbN p (q i) (hpq i)
              (show x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ univ
                from ⟨(hKV hx).1, mem_univ _⟩)
        · change x.2 ∈ Prod.snd '' K
          exact mem_image_of_mem Prod.snd hx)
  have heq (i : ℕ) : EqOn (D i) (A i) V := by
    intro x hx
    have hpair := pbO
      p (q i) (hpq i) ⟨hx.1, mem_univ _⟩
    have hf : (f ∘ c i) =ᶠ[𝓝 x] F i := hpair.fun_comp Φ
    have hsource : (fun y => ((e i).toFun (0, f (c i y))).2) =ᶠ[𝓝 x]
        (fun y => ((e i).toFun (0, F i y)).2) :=
      hf.fun_comp (fun z => ((e i).toFun (0, z)).2)
    exact congrArg₂ (fun v w => v - w)
      (((S.term (G.subsequence i)).flow.flow.metric (τ i)).jjq
        hsource)
      ((G.limit.flow.flow.metric (τ i)).jjq hf)
  change (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (A i) W) ∧ _
  constructor
  · intro x hx
    obtain ⟨W, hW, hxW, hs⟩ := bJd x hx
    refine ⟨V ∩ W, hV.inter hW, ⟨hx, hxW⟩, ?_⟩
    exact hs.mono fun i hi => (hi.mono inter_subset_right).congr
      (fun y hy => (heq i hy.1).symm)
  · intro m K hK hKV
    exact (dDp m K hK hKV).congr (Eventually.of_forall fun i x hx =>
      (baA hV (heq i) m) (hKV hx))
theorem v8N
    {δ : ℝ} {Φ : e8 → G.limit.carrier.carrier}
    (hΦ : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹))
    (p : aZ) (q : ℕ → aZ)
    (hpq : ∀ i, ‖(q i : EuclideanSpace ℝ (Fin 3)) - p‖ < 1 / 2)
    (v w : Fin 3) :
    let U : Set n6 :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ Ioo (-δ⁻¹) δ⁻¹
    let B := fun i => oP ((S.term (G.subsequence i)).flow.flow.metric (τ i))
      (fun z => ((e i).toFun (0, Φ z)).2)
    let B₀ := fun i => oP (G.limit.flow.flow.metric (τ i)) Φ
    let A := fun i x =>
      vh (B i) (chartAt (EuclideanSpace ℝ (Fin 2)) (q i)) x v w -
      vh (B₀ i) (chartAt (EuclideanSpace ℝ (Fin 2)) (q i)) x v w
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (A i) W) ∧
    ∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun i => iteratedFDeriv ℝ m (A i)) (fun _ => 0) atTop K := by
  let U : Set n6 :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ Ioo (-δ⁻¹) δ⁻¹
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioo
  have aa9 : IsOpen (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹ : Set e8) :=
    isOpen_univ.prod isOpen_Ioo
  let f := fun i (z : e8) => ((e i).toFun (0, Φ z)).2
  let F := fun i (x : n6) =>
    Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) (q i)).symm x.1, x.2)
  let E := fun i x =>
    ((S.term (G.subsequence i)).flow.flow.metric (τ i)).aiY
      (fun y => ((e i).toFun (0, F i y)).2) x -
    (G.limit.flow.flow.metric (τ i)).aiY (F i) x
  let B := fun i => oP ((S.term (G.subsequence i)).flow.flow.metric (τ i)) (f i)
  let B₀ := fun i => oP (G.limit.flow.flow.metric (τ i)) Φ
  let A := fun i x =>
    vh (B i) (chartAt (EuclideanSpace ℝ (Fin 2)) (q i)) x v w -
    vh (B₀ i) (chartAt (EuclideanSpace ℝ (Fin 2)) (q i)) x v w
  let L := (ContinuousLinearMap.apply ℝ ℝ (oK w)).comp
    (ContinuousLinearMap.apply ℝ (n6 →L[ℝ] ℝ)
      (oK v))
  obtain ⟨v9a, v9b⟩ := hconv.v89
    nT hJ bCu τ hτ hΦ p q hpq
  obtain ⟨bJd, dDp⟩ := eSh L hU
    (contDiffOn_const (c := (0 : n6 →L[ℝ] n6 →L[ℝ] ℝ)))
    v9a (fun m K hK hKU =>
      (v9b m K hK hKU).congr_right (fun _ _ => by simp))
  have iJ (K : Set n6) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ᶠ i in atTop, EqOn (L ∘ E i) (A i) W := by
    obtain ⟨D, hD, hKD, hDU⟩ := exists_compact_between hK hU hKU
    have hcompact : IsCompact (univ ×ˢ (Prod.snd '' D) : Set e8) :=
      isCompact_univ.prod (hD.image continuous_snd)
    have hdomain : univ ×ˢ (Prod.snd '' D) ⊆
        (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹ : Set e8) := by
      rintro z ⟨hz, y, hy, hyz⟩
      exact ⟨hz, hyz ▸ (hDU hy).2⟩
    obtain ⟨j, hj⟩ := G.aoZ
      (hcompact.image_of_continuousOn (hΦ.continuousOn.mono hdomain))
    refine ⟨interior D, isOpen_interior, hKD, ?_⟩
    filter_upwards [eventually_ge_atTop j] with i hji x hx
    have hmem : F i x ∈ G.exhaustion i := G.auQ hji
      (hj (mem_image_of_mem Φ ⟨mem_univ _, mem_image_of_mem Prod.snd (interior_subset hx)⟩))
    have hΦx : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
        ((chartAt (EuclideanSpace ℝ (Fin 2)) (q i)).symm x.1, x.2) :=
      hΦ.contMDiffAt (aa9.mem_nhds ⟨mem_univ _, (hDU (interior_subset hx)).2⟩)
    have hfs : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (f i)
        ((chartAt (EuclideanSpace ℝ (Fin 2)) (q i)).symm x.1, x.2) :=
      (((e i).fjX (G.ae9 i) (t := 0) le_rfl hmem).comp
        ((chartAt (EuclideanSpace ℝ (Fin 2)) (q i)).symm x.1, x.2) hΦx).mdifferentiableAt (by simp)
    have hs := dRk
      ((S.term (G.subsequence i)).flow.flow.metric (τ i)) (q i) (f i) x hfs v w
    have hlim := dRk
      (G.limit.flow.flow.metric (τ i)) (q i) Φ x (hΦx.mdifferentiableAt (by simp)) v w
    exact (congrArg₂ (fun x y => x - y) hs hlim).symm
  change (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (A i) W) ∧ _
  constructor
  · intro x hx
    obtain ⟨V, hV, hxV, hs⟩ := bJd x hx
    obtain ⟨W, hW, hxW, heq⟩ := iJ {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW (mem_singleton x)⟩, ?_⟩
    filter_upwards [hs, heq] with i hi hEq
    exact (hi.mono inter_subset_left).congr (fun y hy => (hEq hy.2).symm)
  · intro m K hK hKU
    obtain ⟨W, hW, hKW, heq⟩ := iJ K hK hKU
    apply ((dDp m K hK hKU).congr ?_).congr_right (fun _ _ => by simp [Function.comp_def])
    filter_upwards [heq] with i hi x hx
    exact (baA hW hi m) (hKW hx)
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
variable {C : Type u} [Qb C]
  [Qd (Qa ℝ (Fin 2)) C] [Qg (𝓡 2) ∞ C]
  [T2Space C] [T3Space C] [Qk C] [SecondCountableTopology C]
  [Qi C] [Qn C]
  {M : Type v} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [Qk M] [SecondCountableTopology M]
  [Qi M] [Qn M]
theorem v9J
    (K : oz 3 M) (A : oz 2 C)
    (H : bC7 A)
    (adH : aRm K)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (d7 : ∀ (z : C × ℝ) (v w : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (K.flow.metric 0).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          (A.flow.metric 0).inner z.1 v.1 w.1 + v.2 * w.2)
    (p : M) :
    0 < (K.flow.connection 0).aF p ∧
      ∃ a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ C,
        ∀ (x : aZ) (v w : Qf (𝓡 2) x),
          (K.flow.connection 0).aF p * (A.flow.metric 0).inner (a x)
            (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
              2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w := by
  let : CompactSpace C := H.compact
  have heq : (K.flow.connection 0).aF p =
      (A.flow.connection 0).aF (e.symm p).1 := by
    simpa only [e.apply_symm_apply] using
      (A.flow.metric 0).d34 (K.flow.metric 0)
        (A.flow.connection 0) (K.flow.connection 0) e d7 (e.symm p)
  obtain ⟨hpos, q, _, hsurj, hlocal, hnorm, hinj | aiS⟩ :=
    gCG (A.flow.metric 0)
      (A.flow.connection 0) (H.cSs 0 le_rfl) (e.symm p).1
  · refine ⟨heq.symm ▸ hpos, hlocal.diffeomorphOfBijective ⟨hinj, hsurj⟩, ?_⟩
    intro x v w
    rw [heq]
    exact hnorm x v w
  · exfalso
    let b : e8 → C × ℝ := Prod.map q id
    let f : e8 → M := e ∘ b
    have hb : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ b :=
      hlocal.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
    have hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f :=
      fun z => (hb z).comp (𝓡 3) M (e.isLocalDiffeomorph (b z))
    have abD (z w : e8) : f z = f w ↔ w = z ∨ w = (-z.1, z.2) := by
      change e (q z.1, z.2) = e (q w.1, w.2) ↔ _
      rw [show e (q z.1, z.2) = e (q w.1, w.2) ↔
        (q z.1, z.2) = (q w.1, w.2) from ⟨fun h => e.injective h, fun h => congrArg e h⟩,
        Prod.mk.injEq, aiS]
      constructor
      · rintro ⟨h | h, hl⟩
        · exact Or.inl (Prod.ext h hl.symm)
        · exact Or.inr (Prod.ext h hl.symm)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr rfl, rfl⟩
    obtain ⟨hopen, d, _⟩ := lDy f
      (s := 1) hf.isLocalHomeomorph.isLocalHomeomorphOn
      (fun z _ w _ => abD z w)
    exact adH ⟨fun z => (d z).val,
      hopen.isOpenEmbedding_subtypeVal.comp d.isOpenEmbedding⟩
theorem v9I
    (K : oz 3 M) (A : oz 2 C)
    (H : bC7 A)
    (adH : aRm K)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (d7 : ∀ t ≤ 0, ∀ (z : C × ℝ)
      (v w : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (K.flow.metric t).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2)
    {epsilon : ℝ} (hε : 0 < epsilon) (aHu : epsilon < 1 / 2) (x : M) :
    ∃ N : amh K 0 epsilon, N.center = x := by
  obtain ⟨hR, a, ha⟩ := v9J
    K A H adH e (d7 0 le_rfl) x
  let R := (K.flow.connection 0).aF x
  let ℓ := eR7 R (e.symm x).2 hR
  let b := a.prodCongr ℓ
  let Φ := jKx a e R hR x
  have hcenter : Φ (a.symm (e.symm x).1, 0) = x := by
    change e (a (a.symm (e.symm x).1), (e.symm x).2 + 0 / Real.sqrt R) = x
    rw [a.apply_symm_apply, zero_div, add_zero, Prod.mk.eta, e.apply_symm_apply]
  have hscalar : R = (A.flow.connection 0).aF (e.symm x).1 := by
    simpa only [e.apply_symm_apply] using
      (A.flow.metric 0).d34 (K.flow.metric 0)
        (A.flow.connection 0) (K.flow.connection 0) e (d7 0 le_rfl) (e.symm x)
  have oq : ∀ u ∈ Ioc (-1 : ℝ) 0,
      (fun z v w => R * oP (K.flow.metric (0 + u / R)) Φ z v w) =
        ada u := by
    intro u hu
    funext z v w
    have hdb (v : aiK z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) b z v =
          (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2 / Real.sqrt R) := by
      change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Prod.map a ℓ) z v = _
      rw [mfderiv_prodMap (a.mdifferentiable (by simp) _)
        (ℓ.mdifferentiable (by simp) _)]
      change (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℓ z.2 v.2) = _
      rw [jJU]
    have hdΦ (v : aiK z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (b z)
            (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2 / Real.sqrt R) := by
      change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (e ∘ b) z v = _
      rw [mfderiv_comp z (e.mdifferentiable (by simp) _)
        (b.mdifferentiable (by simp) _)]
      exact congrArg (fun q => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (b z) q) (hdb v)
    change R * (K.flow.metric (0 + u / R)).inner (Φ z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z w) = _
    rw [hdΦ, hdΦ]
    change R * (K.flow.metric (0 + u / R)).inner (e (b z)) _ _ = _
    rw [d7 _ (by simpa using div_nonpos_of_nonpos_of_nonneg hu.2 hR.le)]
    change R * ((A.flow.metric (0 + u / R)).inner (a z.1)
      (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1) (mfderiv (𝓡 2) (𝓡 2) a z.1 w.1) +
        (v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = _
    have he := bY.Splitting.lDz A.flow
      H.cSs le_rfl (e.symm x).1 hu.2 (a z.1)
      (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1) (mfderiv (𝓡 2) (𝓡 2) a z.1 w.1)
    rw [← hscalar] at he
    rw [he, mul_add]
    have w8 : R * ((v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = v.2 * w.2 := by
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hR.le]
      exact mul_div_cancel₀ _ hR.ne'
    rw [w8, ← mul_assoc, mul_comm R (1 - u), mul_assoc, ha]
    change (1 - u) * (2 * _) + v.2 * w.2 = 2 * (1 - u) * _ + v.2 * w.2
    rw [← mul_assoc, mul_comm (1 - u) 2]
    rfl
  obtain ⟨N, hN, _⟩ := o92 K le_rfl hε aHu
    x hR Φ (a.symm (e.symm x).1) hcenter oq
  exact ⟨N, hN⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qi M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {K : oz 3 M} {p : M} {b epsilon C : ℝ}
theorem aFS.v6e
    (A : aFS K p b) (hb : b ≤ 0)
    (N : c1U A.target 0 p epsilon C) :
    c1U K b p epsilon C := by
  cases N with
  | b9 b9 hcenter => exact .b9 (A.gCB hb b9 hcenter) rfl
  | cap cap => exact .cap (A.v6f hb cap)
  | component component => exact .component (A.v6g hb component)
  | round component => exact .round (A.v6h hb component)
theorem v6i
    (P : aXn.{u})
    (A : aFS K p b) (hb : b ≤ 0)
    (hepsilon : 0 < epsilon) (hC : 0 < C)
    (N : cbz A.target epsilon C)
    (d95 : ¬ Nonempty (bvY A.target)) :
    c1U K b p epsilon (dcp C) := by
  exact A.v6e hb
    (v6j P A.target hepsilon hC N d95 p)
theorem v6k
    (P : aXn.{u})
    (A : aFS K p b) (hb : b ≤ 0)
    (hepsilon : 0 < epsilon) (hC : 0 < C)
    (N : cbz A.target epsilon C)
    (d95 : ¬ Nonempty (bvY K)) :
    c1U K b p epsilon (dcp C) :=
  v6i P A hb hepsilon hC N
    (fun h => d95 (A.v6d P.dDf h))
theorem v6l
    (P : aXn.{u})
    {epsilon C : ℝ} (hepsilon : 0 < epsilon) (hC : 0 < C)
    (fjO : ∀ {N : Type u} [Qb N]
      [Qd (Qa ℝ (Fin 3)) N] [Qg (𝓡 3) ∞ N]
      [Qi N] [Qn N] [T2Space N] [T3Space N]
      [SecondCountableTopology N] [Qk N]
      (L : oz 3 N), cbz L epsilon C)
    (K : oz 3 M)
    (d95 : ¬ Nonempty (bvY K))
    (b : ℝ) (hb : b ≤ 0) (p : M) :
    c1U K b p epsilon (dcp C) := by
  obtain ⟨A⟩ := P.normalization M K p b hb
  exact v6k
    P A hb hepsilon hC (fjO A.target) d95
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem lF8
    {a b : ℝ} {S : auw 3 a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {Φ : e8 → G.f9.carrier}
    (hΦ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    {t : ℝ} (ht : t ∈ Ioo a b)
    (m : ℕ) {K : Set n6} (hK : IsCompact K)
    (hKU : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ univ) :
    let f := fun q : aZ => fun x : n6 =>
      Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm x.1, x.2)
    TendstoUniformlyOn
      (fun i z => iteratedFDeriv ℝ m
        (fun x => ((S.flow (G.subsequence i)).w9 t).aiY
          (fun y => ((G.embedding i).toFun (0, f z.1 y)).2) x -
          (G.m4.w9 t).aiY (f z.1) x) z.2)
      (fun _ => 0) atTop ((univ : Set aZ) ×ˢ K) := by
  dsimp only
  apply Poincare.Topology.pbC
    (Z := ContinuousMultilinearMap ℝ (fun _ : Fin m => n6)
      (n6 →L[ℝ] n6 →L[ℝ] ℝ))
    (g := fun _ : n6 => 0)
    (isCompact_univ : IsCompact (univ : Set aZ))
  intro p _
  refine ⟨Metric.ball p (1 / 2), Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), ?_⟩
  intro q hq
  have hpq (i : ℕ) : ‖(q i : EuclideanSpace ℝ (Fin 3)) - p‖ < 1 / 2 := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using (hq i).2
  exact (G.wjz
    hzero hΦ p q hpq ht).2 m K hK hKU
end PoincareMT.adL
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.d9
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def bmV (N : d9 g) (q : aZ)
    (s : ℝ) (x : Qa ℝ (Fin 3)) : M :=
  N.bym q ((0, s) + (RiemannianMetric.alu 2).symm x)
@[simp] theorem jLe (N : d9 g)
    (q : aZ) (s : ℝ) :
    N.bmV q s 0 = N.cO (q, s) := by
  simp only [bmV, map_zero, add_zero,
    bym, a9O]
theorem pe3 (N : d9 g)
    (q : aZ) (s : ℝ) {x : Qa ℝ (Fin 3)}
    (hx : ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (N.bmV q s) x := by
  have jU : Qm ℝ ∞
      (fun y => (0, s) + (RiemannianMetric.alu 2).symm y) :=
    contDiff_const.add (RiemannianMetric.alu 2).symm.contDiff
  exact (N.dBM q hx).comp x jU.contMDiff.contMDiffAt
theorem lFw (N : d9 g)
    (q : aZ) (s : ℝ) {x : Qa ℝ (Fin 3)}
    (hx : ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : Qa ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) x v =
      mfderiv 𝓘(ℝ, n6) (𝓡 3) (N.bym q)
        ((0, s) + (RiemannianMetric.alu 2).symm x)
          ((RiemannianMetric.alu 2).symm v) := by
  let T := (RiemannianMetric.alu 2).symm.toContinuousLinearMap
  have h : Qw (fun y => (0, s) + T y) T x := by
    simpa only [Pi.add_def, zero_add] using (hasFDerivAt_const (0, s) x).add T.hasFDerivAt
  have hm : mfderiv (𝓡 3) 𝓘(ℝ, n6)
      (fun y => (0, s) + T y) x = T := by
    rw [mfderiv_eq_fderiv]
    exact h.fderiv
  change mfderiv (𝓡 3) (𝓡 3)
    (N.bym q ∘ (fun y => (0, s) + T y)) x v = _
  rw [mfderiv_comp x ((N.dBM q hx).mdifferentiableAt
    (by simp)) h.differentiableAt.mdifferentiableAt, hm]
  rfl
theorem pe4 (N : d9 g)
    (q : aZ) (s : ℝ) {x : Qa ℝ (Fin 3)}
    (hx : ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v w : Qa ℝ (Fin 3)) :
    N.bv2 q s x v w =
      N.scale⁻¹ ^ 2 * g.inner (N.bmV q s x)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) x v)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) x w) := by
  rw [N.lFw q s hx,
    N.lFw q s hx]
  rfl
theorem iob
    (N : d9 g) (D' : aO g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {h : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO h)
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s) :
    D.aF 0 = N.scale ^ 2 * D'.aF (N.cO (q, s)) ∧
      ∀ v w : Qa ℝ (Fin 3),
        D.e4 0 v w = D'.e4 (N.bmV q s 0)
          (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 v)
          (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 w) := by
  let F := N.bmV q s
  let U : Set (Qa ℝ (Fin 3)) :=
    {x | ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp (continuous_const.add (RiemannianMetric.alu 2).symm.continuous))
  have h0U : 0 ∈ U := by simpa only [U, mem_ofPred_eq, map_zero, add_zero] using hs
  obtain ⟨V, hV, hVo, h0V⟩ := mem_nhds_iff.mp (heq.and (hU.mem_nhds h0U))
  have hF : Qh (𝓡 3) (𝓡 3) ∞ F V := fun x hx =>
    (N.pe3 q s (hV hx).2).contMDiffWithinAt
  have hc : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  let DN := asA g D' (N.scale⁻¹ ^ 2) hc
  have d7 : ∀ x ∈ V, ∀ v w : Qf (𝓡 3) x,
      h.inner x v w = (ac3 g (N.scale⁻¹ ^ 2) hc).inner (F x)
        (mfderiv (𝓡 3) (𝓡 3) F x v) (mfderiv (𝓡 3) (𝓡 3) F x w) := by
    intro x hx v w
    change h.jd x v w = _
    rw [(hV hx).1, N.pe4 q s (hV hx).2,
      a0l]
  constructor
  · have hscalar := D.av9 DN hVo hF d7 h0V
    simpa only [DN, bnW, inv_pow, inv_inv, F,
      jLe] using hscalar
  · intro v w
    have asQ := D.bgB DN hVo hF d7 h0V v w
    simpa only [DN, dj1, F] using asQ
end PoincareMT.d9
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
namespace PoincareMT
theorem wg5 :
    fderiv ℝ aYb 0 = 0 := by
  let q : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩
  have h := lFz
    ioe.contDiffAt 1 (C := 0)
    (fun i j => by
      rw [norm_iteratedFDeriv_one,
        wgW q i j, norm_zero])
  simpa only [norm_iteratedFDeriv_one, mul_zero, norm_le_zero_iff] using h
theorem wg6 :
    ‖fderiv ℝ (fderiv ℝ aYb) 0‖ ≤ 162 := by
  let q : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩
  have h := lFz
    ioe.contDiffAt 2 (C := 18)
    (wgX q)
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
  norm_num at h ⊢
  exact h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem lF5
    {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k))
    {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k) :
    Tendsto (fun k : ℕ => ((F (G.subsequence k)).connection 0).aF
      (p (G.subsequence k))) atTop
      (𝓝 ((G.m4.connection 0).aF G.base)) := by
  obtain ⟨a, b, ha, hb, hbT, _⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr hT)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  apply (tendsto_add_atTop_iff_nat N).mp
  exact W.lF5 ⟨ha, hb⟩
end PoincareMT.al3
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
theorem vaN {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qi M] [Qn M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N : d9 g), N.epsilon ≤ oB →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      |N.scale ^ 2 * N.connection.aF (N.cO (q, s)) - 1| < α := by
  obtain ⟨oB, hpos, hcap, adh⟩ := oQe.{u} hα
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N hepsilon q s hs
  obtain ⟨h, D, V, hV, h0, aa9, heq⟩ :=
    N.lmh q hs
  have iJ : h.jd =ᶠ[𝓝 0] N.b51 q s :=
    Filter.mem_of_superset (hV.mem_nhds h0) heq
  have hscalar := (adh N hepsilon q hs h D iJ).1
  rw [N.vaO q s h D hV h0 aa9 heq,
    vaP] at hscalar
  exact hscalar
theorem jBG {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qi M] [Qn M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N : d9 g), N.epsilon ≤ oB →
      ∀ x ∈ N.carrier, |N.scale ^ 2 * N.connection.aF x - 1| < α := by
  obtain ⟨oB, hpos, hcap, adh⟩ := vaN.{u} hα
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N hepsilon x hx
  have h := adh N hepsilon (N.dD x).1
    (N.aa3 x hx).2
  rw [Prod.mk.eta, N.aif hx] at h
  exact h
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
theorem vaS {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qi M] [Qn M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N : d9 g), N.epsilon ≤ oB →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO h),
      h.jd =ᶠ[𝓝 0] N.b51 q s →
      ∀ v : Qa ℝ (Fin 3),
      |D.e4 0 v v - dRm.e4 0 v v| ≤ α * ‖v‖ ^ 2 := by
  obtain ⟨oB, hpos, hcap, adh⟩ :=
    oQe.{u} (show 0 < α / 9 by positivity)
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N hepsilon q s hs h D heq v
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finRotate 3).symm
  have hb (i : Fin 3) : b i = baC i := by
    have hbb : b.toBasis = baC := by
      simp only [b, OrthonormalBasis.reindex_toBasis, baC]
    exact congrArg (fun c : Module.Basis (Fin 3) ℝ (Qa ℝ (Fin 3)) => c i) hbb
  let A : Qa ℝ (Fin 3) →ₗ[ℝ] Qa ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    bY.Splitting.cgk D 0 -
      bY.Splitting.cgk dRm 0
  let B : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp A).toContinuousLinearMap
  have hB (a c : Qa ℝ (Fin 3)) :
      B a c = D.e4 0 a c - dRm.e4 0 a c := by
    change (bY.Splitting.cgk D 0 -
      bY.Splitting.cgk dRm 0) a c = _
    simp only [LinearMap.sub_apply, bY.Splitting.bS8]
  have hcomp (i j : Fin 3) :
      ‖iteratedFDeriv ℝ 0 (fun _ : ℝ => B (b i) (b j)) 0‖ ≤ α / 9 := by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hB, hb, hb]
    exact ((adh N hepsilon q hs h D heq).2 i j).le
  have hnorm : ‖B‖ ≤ α := by
    have hbound := aaI.es5
      b (F := fun _ : ℝ => B) (x := 0) contDiffAt_const 0 hcomp
    rw [norm_iteratedFDeriv_zero] at hbound
    norm_num at hbound
    linarith
  calc
    _ = ‖B v v‖ := by rw [Real.norm_eq_abs, hB]
    _ ≤ ‖B‖ * ‖v‖ ^ 2 := by simpa only [pow_two, mul_assoc] using B.le_opNorm₂ v v
    _ ≤ α * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
noncomputable section
variable {F : uO.{u}}
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
  (hI : (Proofs.M12.ap5 a q e.iO J).domain ⊆ F.interval)
theorem vhC :
    ∃ G : Proofs.M12.boH F,
      ∃ K : aPa
          (Proofs.M12.clZ G.realization e hI),
        Nonempty (aZN G.wC
          (Proofs.M12.clZ G.realization e hI) K) := by
  let loQ : dQ5.{u} 3 :=
    fOK 3
  let j5 : aaM.{u} 3 :=
    etr 3
  obtain ⟨G⟩ := Proofs.M12.eO2 F loQ j5
  let R := G.realization
  let eR := Proofs.M12.clZ R e hI
  let H := j5.gauges F.point Sigma.fst (Proofs.M12.dBz F)
    R.e9 R.slices R.oZ R.jN G.wC
  have hOn : esN G.wC
      (Set.range eR.tol9) := by
    intro p hp u v
    exact G.equation p u v
  let K : aPa eR :=
    Proofs.M12.eO3 R e hI
  obtain ⟨W⟩ := H.gxi U
    (Proofs.M12.ap5 a q e.iO J) eR K hOn
  exact ⟨G, K, ⟨W⟩⟩
end
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
theorem vrG
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qi M] [Qn M] [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    {x y : M} (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hy : y ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :
    g.edist x y ≤ ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  exact closure_minimal (fun z hz => N.vrH hε hz hy)
    (isClosed_le (continuous_id.edist continuous_const) continuous_const) hx
theorem lqH :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qi M] [Qn M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon = N.epsilon →
        (closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ∩ N'.lK).Nonempty →
          closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆ N'.carrier := by
  obtain ⟨ε₁, hε₁, _, jg⟩ := lqX.{u}
  refine ⟨min ε₁ (1 / 1000), lt_min hε₁ (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hε heq ⟨x, hx, hx'⟩ y hy
  have cQ : N.epsilon ≤ 1 / 1000 := hε.trans (min_le_right _ _)
  have hN : N.epsilon ≤ ε₁ := hε.trans (min_le_left _ _)
  have hs := (jg N N' hN (heq ▸ hN)
    ⟨x, closure_mono (N.bW9 _ _) hx,
      subset_closure (N'.abQ hx')⟩).1
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have j4 : g.edist N'.center y ≤
      ENNReal.ofReal ((2 * Real.pi) * N'.scale) +
        ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
    have hcomm : g.edist x y = g.edist y x := Manifold.riemannianEDist_comm
    calc
      _ ≤ g.edist N'.center x + g.edist x y := Manifold.riemannianEDist_triangle
      _ ≤ _ := add_le_add
        (N'.bR1 N'.aay hx')
        (hcomm ▸ vrG N cQ hy hx)
  by_contra hout
  have jG := N'.dbv (heq ▸ cQ) hout
  rw [heq] at jG
  have dlq := N.iO
  have igE := N'.iO
  have hepsilon := N.epsilon_pos
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hepsilon).mpr
    linarith
  have hnum : (2 * Real.pi) * N'.scale + (0.51 : ℝ) * N.scale * N.epsilon⁻¹ <
      (0.99 : ℝ) * N'.scale * N.epsilon⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hs (inv_pos.mpr hepsilon).le
    have h2 := mul_le_mul_of_nonneg_right Real.pi_le_four igE.le
    have h3 := mul_le_mul_of_nonneg_left hinv igE.le
    nlinarith [mul_pos dlq (inv_pos.mpr hepsilon)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at j4
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnum
  exact (not_lt_of_ge (jG.trans j4)) hlt
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem gAo
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) {Z : G.Horizontal x} {s : ℝ}
    (hs : 0 < s) (akt : (Z, s) ∈ aXj G T x) :
    ∃ U : Set (G.Horizontal x), IsOpen U ∧ Z ∈ U ∧
      U ×ˢ Icc 0 s ⊆ aXj G T x ∧
      et6 G (aNV G T x) (U ×ˢ Icc 0 s) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qj (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have aeH : ∃ a ∈ I.domain, a < T :=
    ⟨T - s ^ 2, (fQB hbase akt).2,
      sub_lt_self T (sq_pos_of_pos hs)⟩
  obtain ⟨d, hd, U, hU, hZU, ajU, hsm⟩ :=
    o0D jo j5 hbase aeH Z
  obtain ⟨V, hV, hZV, lwU, vGZ⟩ := vG0
    jo j5 hbase (fun V : G.Horizontal x => V) Z hs akt
    ⟨d, hd, U, hU, hZU, fun W hW => ajU ⟨hW, hd.le, le_rfl⟩, hsm⟩
  exact ⟨V, hV, hZV, fun z hz => fiy
    (lwU z.1 hz.1) hz.2.1 hz.2.2, vGZ⟩
theorem lwV
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) {Z : G.Horizontal x} {s : ℝ}
    (hs : 0 < s) (akt : (Z, s) ∈ aXj G T x) :
    ∃ r : ℝ, s ≤ r ∧ ∃ U : Set (G.Horizontal x), IsOpen U ∧ Z ∈ U ∧
      U ×ˢ Icc 0 r ∈ 𝓝[b1B G T x] (Z, s) ∧
      U ×ˢ Icc 0 r ⊆ aXj G T x ∧
      et6 G (aNV G T x) (U ×ˢ Icc 0 r) := by
  obtain ⟨y, ⟨P⟩⟩ := (doE hs).mp akt
  obtain ⟨r, hsr, iJ, z, Q, _⟩ :=
    lwM jo j5 P
  rw [Real.sqrt_sq hs.le] at hsr iJ
  have hr : 0 < r := hs.trans_le hsr
  obtain ⟨U, hU, hZU, ajU, hsm⟩ :=
    gAo jo j5 hbase hr (Or.inr ⟨hr, z, ⟨Q⟩⟩)
  refine ⟨r, hsr, U, hU, hZU, ?_, ajU, hsm⟩
  have hprod : b1B G T x =
      (univ : Set (G.Horizontal x)) ×ˢ {r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain} := by
    ext w
    simp only [b1B, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [hprod, nhdsWithin_prod_eq, nhdsWithin_univ]
  exact prod_mem_prod (hU.mem_nhds hZU) iJ
theorem vG1
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) :
    ∀ z ∈ aXj G T x, ∃ U : Set (G.Horizontal x × ℝ),
      IsOpen U ∧ z ∈ U ∧ U ∩ b1B G T x ⊆ aXj G T x := by
  rintro ⟨Z, s⟩ hz
  rcases eq_or_lt_of_le (euk hz) with hs | hs
  · subst s
    exact vGa jo j5 hbase Z
  · obtain ⟨_, _, _, _, _, iJ, hsub, _⟩ :=
      lwV jo j5 hbase hs hz
    obtain ⟨U, hU, hzU, hUsub⟩ := mem_nhdsWithin.mp iJ
    exact ⟨U, hU, hzU, hUsub.trans hsub⟩
theorem o0X
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) :
    et6 G (aNV G T x) (aXj G T x) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qj (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  rintro ⟨Z, s⟩ hz
  rcases eq_or_lt_of_le (euk hz) with hs | hs
  · subst s
    exact vGj jo j5 hbase Z
  · obtain ⟨r, hsr, U, _, hZU, iJ, _, hsm⟩ :=
      lwV jo j5 hbase hs hz
    exact (hsm (Z, s) ⟨hZU, hs.le, hsr⟩).mono_of_mem_nhdsWithin
      (nhdsWithin_mono (Z, s) (fQB hbase) iJ)
theorem vG2
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) :
    Qq (fun z : G.Horizontal x × ℝ => aNV G T x z.1 z.2)
      (aXj G T x) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  exact (o0X jo j5 hbase).continuousOn
end PoincareMT.k6
end
section
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qk M]
private theorem wrr
    (g : ℕ → RiemannianMetric n M)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (q : ℕ → M)
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S R : ℝ} (hRS : R < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (g k).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (g k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {W : Set (Qa ℝ (Fin n))}
    (hRW : Metric.closedBall 0 R ⊆ W)
    (hdist : Qe
      (fun k (z : Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
        ((g k).edist (Φ k z.1) (Φ k z.2)).toReal)
      (fun z => (h.edist z.1 z.2).toReal) atTop (W ×ˢ W))
    (z : ℕ → M)
    (hz : ∀ᶠ k in atTop, ((g k).edist (q k) (z k)).toReal < R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) R,
      ∀ x ∈ W, Tendsto (fun k => ((g (σ k)).edist (Φ (σ k) x) (z (σ k))).toReal)
        atTop (𝓝 ((h.edist x w).toReal)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hz
  let v : ℕ → Qa ℝ (Fin n) := fun k => (Φ (k + N)).symm (z (k + N))
  have gDN (k : ℕ) : z (k + N) ∈ (Φ (k + N)).target := by
    rw [htarget]
    exact (ENNReal.lt_ofReal_iff_toReal_lt ((g (k + N)).edist_ne_top _ _)).mpr
      ((hN (k + N) (Nat.le_add_left _ _)).trans hRS)
  have hv (k : ℕ) : v k ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) R := by
    have h := ads (k + N) (v k) (by
      rw [← hsource]
      exact (Φ (k + N)).map_target (gDN k))
    have hright : Φ (k + N) (v k) = z (k + N) :=
      (Φ (k + N)).right_inv (gDN k)
    rw [hright] at h
    have hreal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
    have hb := hN (k + N) (Nat.le_add_left _ _)
    rw [hreal] at hb
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb.le
  obtain ⟨w, hw, τ, hτ, hlim⟩ := (isCompact_closedBall (0 : Qa ℝ (Fin n)) R).tendsto_subseq hv
  let σ : ℕ → ℕ := fun k => τ k + N
  have hσ : StrictMono σ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  refine ⟨σ, hσ, w, hw, ?_⟩
  intro x hx
  have nT : Qe
      (fun k y => ((g (σ k)).edist (Φ (σ k) x) (Φ (σ k) y)).toReal)
      (fun y => (h.edist x y).toReal) atTop W := by
    have hh := (hdist.comp (fun y : Qa ℝ (Fin n) => (x, y))).mono
      (show W ⊆ (fun y => (x, y)) ⁻¹' (W ×ˢ W) from fun y hy => ⟨hx, hy⟩)
    intro V hV
    exact hσ.tendsto_atTop.eventually (hh V hV)
  have gpW : Tendsto (v ∘ τ) atTop (𝓝[W] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun k => hRW (hv (τ k)))⟩
  have hh := nT.tendsto_comp (h.aSv x).continuousAt.continuousWithinAt gpW
  apply hh.congr
  intro k
  have hright : Φ (σ k) (v (τ k)) = z (σ k) := (Φ (σ k)).right_inv (gDN (τ k))
  change ((g (σ k)).edist (Φ (σ k) x) (Φ (σ k) (v (τ k)))).toReal = _
  rw [hright]
private theorem wrs
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    (mK : ∀ a b : ℝ, 0 < a → 0 < b → ∀ α β : ℝ → M,
      α 0 = p → β 0 = p →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (α s) (α t) = ENNReal.ofReal |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) b,
        g.edist (β s) (β t) = ENNReal.ofReal |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
        s ^ 2 + t ^ 2 - 2 * s * t *
          ((a ^ 2 + b ^ 2 - (g.edist (α a) (β b)).toReal ^ 2) / (2 * a * b)) ≤
            (g.edist (α s) (β t)).toReal ^ 2)
    (gs : ℕ → RiemannianMetric n M)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (q : ℕ → M)
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (scale : ℕ → ℝ) (jg : ∀ i, 0 < scale i)
    (eSN : Tendsto scale atTop (𝓝 0))
    (io5 : ∀ k x y, ((gs k).edist x y).toReal = scale k * (g.edist x y).toReal)
    {S R : ℝ} (hR : 0 < R) (hRS : R < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (gs k).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (gs k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {W : Set (Qa ℝ (Fin n))}
    (hRW : Metric.closedBall 0 R ⊆ W)
    (hdist : Qe
      (fun k (z : Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
        ((gs k).edist (Φ k z.1) (Φ k z.2)).toReal)
      (fun z => (h.edist z.1 z.2).toReal) atTop (W ×ˢ W))
    (f : Qa ℝ (Fin n) → ℝ)
    (aoS : ∀ x ∈ W, Tendsto
      (fun k => ((gs k).edist p (Φ k x)).toReal ^ 2 / 2) atTop (𝓝 (f x)))
    (m : ℕ) (a : Fin (m + 1) → Qa ℝ (Fin n))
    (ha : ∀ j, a j ∈ Metric.ball 0 (R / 4)) (hfpos : ∀ j, 0 < f (a j)) :
    ∀ᶠ c : ℝ in 𝓝 1, ∃ w ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) R,
      ∀ j : Fin m, (h.edist (a j.succ) w).toReal ^ 2 =
        2 * c ^ 2 * f (a 0) + 2 * f (a j.succ) -
          c * (2 * f (a 0) + 2 * f (a j.succ) - (h.edist (a j.succ) (a 0)).toReal ^ 2) := by
  have haW (j : Fin (m + 1)) : a j ∈ W :=
    hRW (ball_subset_closedBall ((Metric.ball_subset_ball (by linarith : R / 4 ≤ R)) (ha j)))
  let radius : Fin (m + 1) → ℝ := fun j => Real.sqrt (2 * f (a j))
  have gDO (j : Fin (m + 1)) : 0 < radius j :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (hfpos j))
  have pjk (j : Fin (m + 1)) :
      Tendsto (fun i => scale i * (g.edist p (Φ i (a j))).toReal) atTop (𝓝 (radius j)) := by
    have aek : Tendsto (fun k => ((gs k).edist p (Φ k (a j))).toReal ^ 2)
        atTop (𝓝 (2 * f (a j))) := by
      convert! (aoS (a j) (haW j)).const_mul 2 using 1
      funext k
      ring
    apply aek.sqrt.congr
    intro i
    rw [Real.sqrt_sq ENNReal.toReal_nonneg, io5]
  have hD (j : Fin m) : Tendsto
      (fun k => scale k * (g.edist (Φ k (a j.succ)) (Φ k (a 0))).toReal)
      atTop (𝓝 ((h.edist (a j.succ) (a 0)).toReal)) := by
    apply (hdist.tendsto_at (show (a j.succ, a 0) ∈ W ×ˢ W from ⟨haW _, haW _⟩)).congr
    intro k
    exact io5 k _ _
  obtain ⟨σ, hσ, ray, hzero, hunit, zL, be4⟩ :=
    g.wrm hc p mK
      m (fun j k => Φ k (a j)) scale jg eSN radius gDO pjk
      (fun j => (h.edist (a j.succ) (a 0)).toReal) hD
  have iJ : ∀ᶠ c : ℝ in 𝓝 1, 0 < c ∧ |c - 1| * radius 0 < R / 4 := by
    have hh : ContinuousAt (fun c : ℝ => |c - 1| * radius 0) 1 := by fun_prop
    have cQ := hh.eventually_lt_const (show |(1 : ℝ) - 1| * radius 0 < R / 4 by
      simp only [sub_self, abs_zero, zero_mul]
      positivity)
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num), cQ] with c hc hc'
    exact ⟨hc, hc'⟩
  filter_upwards [iJ] with c hc'
  let z : ℕ → M := fun i => ray (c * (g.edist p (Φ (σ i) (a 0))).toReal)
  have hbound : ∀ i, ((gs (σ i)).edist (q (σ i)) (z i)).toReal ≤
      ‖a 0‖ + scale (σ i) * (g.edist (Φ (σ i) (a 0))
        (ray ((g.edist p (Φ (σ i) (a 0))).toReal))).toReal +
        |c - 1| * (scale (σ i) * (g.edist p (Φ (σ i) (a 0))).toReal) := by
    intro i
    let := g.toMetricSpace
    let d := (g.edist p (Φ (σ i) (a 0))).toReal
    have wru : dist (ray d) (ray (c * d)) = |c - 1| * d := by
      change (g.edist (ray d) (ray (c * d))).toReal = _
      rw [hunit d ENNReal.toReal_nonneg (c * d) (mul_nonneg hc'.1.le ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal (abs_nonneg _)]
      rw [show d - c * d = (1 - c) * d by ring, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_sub_comm 1 c]
    have hq : scale (σ i) * dist (q (σ i)) (Φ (σ i) (a 0)) = ‖a 0‖ := by
      change scale (σ i) * (g.edist (q (σ i)) (Φ (σ i) (a 0))).toReal = _
      rw [← io5, ads _ _
        ((Metric.ball_subset_ball (by linarith : R / 4 ≤ S)) (ha 0)),
        ENNReal.toReal_ofReal (norm_nonneg _)]
    have ht := (dist_triangle (q (σ i)) (Φ (σ i) (a 0)) (z i)).trans
      (add_le_add le_rfl (dist_triangle (Φ (σ i) (a 0)) (ray d) (z i)))
    have hm := mul_le_mul_of_nonneg_left ht (jg (σ i)).le
    change scale (σ i) * dist (q (σ i)) (z i) ≤
      scale (σ i) * (dist (q (σ i)) (Φ (σ i) (a 0)) +
        (dist (Φ (σ i) (a 0)) (ray d) + dist (ray d) (ray (c * d)))) at hm
    rw [mul_add, hq, mul_add, wru] at hm
    rw [io5]
    change scale (σ i) * (g.edist (q (σ i)) (z i)).toReal ≤
      ‖a 0‖ + (scale (σ i) * (g.edist (Φ (σ i) (a 0))
        (ray ((g.edist p (Φ (σ i) (a 0))).toReal))).toReal +
        scale (σ i) * (|c - 1| * (g.edist p (Φ (σ i) (a 0))).toReal)) at hm
    nlinarith [hm]
  have j4 : Tendsto (fun i => ‖a 0‖ + scale (σ i) *
      (g.edist (Φ (σ i) (a 0)) (ray ((g.edist p (Φ (σ i) (a 0))).toReal))).toReal +
      |c - 1| * (scale (σ i) * (g.edist p (Φ (σ i) (a 0))).toReal))
      atTop (𝓝 (‖a 0‖ + |c - 1| * radius 0)) := by
    simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds.add zL).add
      ((pjk 0).comp hσ.tendsto_atTop |>.const_mul |c - 1|)
  have bXe : ∀ᶠ i in atTop, ((gs (σ i)).edist (q (σ i)) (z i)).toReal < R := by
    have hn : ‖a 0‖ < R / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using ha 0
    filter_upwards [j4.eventually_lt_const (show ‖a 0‖ + |c - 1| * radius 0 < R by
      linarith [hc'.2])] with i hi
    exact (hbound i).trans_lt hi
  have lHR : Qe
      (fun i (u : Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
        ((gs (σ i)).edist (Φ (σ i) u.1) (Φ (σ i) u.2)).toReal)
      (fun u => (h.edist u.1 u.2).toReal) atTop (W ×ˢ W) := by
    intro U hU
    exact hσ.tendsto_atTop.eventually (hdist U hU)
  obtain ⟨τ, hτ, w, hw, fae⟩ := wrr
    (fun i => gs (σ i)) h (fun i => q (σ i)) (fun i => Φ (σ i)) hRS
    (fun i => hsource (σ i)) (fun i => htarget (σ i)) (fun i => ads (σ i))
    hRW lHR z bXe
  refine ⟨w, hw, ?_⟩
  intro j
  have wrv := (be4 j c hc'.1).comp hτ.tendsto_atTop
  have adD : Tendsto (fun i => ((gs (σ (τ i))).edist (Φ (σ (τ i)) (a j.succ))
      (z (τ i))).toReal ^ 2) atTop
      (𝓝 (c ^ 2 * radius 0 ^ 2 + radius j.succ ^ 2 -
        c * (radius 0 ^ 2 + radius j.succ ^ 2 - (h.edist (a j.succ) (a 0)).toReal ^ 2))) := by
    apply wrv.congr
    intro i
    rw [io5]
    rfl
  have heq := tendsto_nhds_unique ((fae (a j.succ) (haW _)).pow 2) adD
  have pjl (k : Fin (m + 1)) : radius k ^ 2 = 2 * f (a k) :=
    Real.sq_sqrt (mul_nonneg zero_le_two (hfpos k).le)
  rw [pjl 0, pjl j.succ] at heq
  convert heq using 1; ring
theorem piM
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    (mK : ∀ a b : ℝ, 0 < a → 0 < b → ∀ α β : ℝ → M,
      α 0 = p → β 0 = p →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        g.edist (α s) (α t) = ENNReal.ofReal |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) b,
        g.edist (β s) (β t) = ENNReal.ofReal |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
        s ^ 2 + t ^ 2 - 2 * s * t *
          ((a ^ 2 + b ^ 2 - (g.edist (α a) (β b)).toReal ^ 2) / (2 * a * b)) ≤
            (g.edist (α s) (β t)).toReal ^ 2)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (q : ℕ → M)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (hQzero : Tendsto (fun k => Real.sqrt (Q k)) atTop (𝓝 0))
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S : ℝ} (hS : 0 < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (ac3 g (Q k) (hQ k)).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (ac3 g (Q k) (hQ k)).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V) (aNU : 0 ∈ V)
    (hconv : ∀ K : Set (Qa ℝ (Fin n)), Qc K → K ⊆ V →
      Qe (fun k => (ac3 g (Q k) (hQ k)).c7 (Φ k))
        h.jd atTop K)
    (f : Qa ℝ (Fin n) → ℝ) (hfzero : 0 < f 0)
    (aoS : Qe
      (fun k x => ((ac3 g (Q k) (hQ k)).edist p (Φ k x)).toReal ^ 2 / 2)
      f atTop V) :
    ∃ U : Set (Qa ℝ (Fin n)), IsOpen U ∧ 0 ∈ U ∧ U ⊆ V ∧
      (∀ x ∈ U, 0 < f x) ∧
      ∀ x ∈ U, ∀ z ∈ U, ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (h.edist x z).toReal = t * (h.edist x y).toReal →
        (h.edist z y).toReal = (1 - t) * (h.edist x y).toReal →
        f z = (1 - t) * f x + t * f y - t * (1 - t) * (h.edist x y).toReal ^ 2 / 2 := by
  let gs : ℕ → RiemannianMetric n M := fun k => ac3 g (Q k) (hQ k)
  obtain ⟨W, hWo, hW0, hWV, hWS, hdist⟩ :=
    lHN gs h q Φ hS
      hsource htarget ads hV aNU hconv
  have hcont : Qq f W := by
    apply (aoS.mono hWV).continuousOn
    apply Frequently.of_forall
    intro k
    exact (((gs k).aSv p).comp_continuousOn
      ((Φ k).contMDiffOn.continuousOn.mono (by simpa only [hsource k] using hWS))).pow 2 |>.div_const 2
  have lHO : {x : Qa ℝ (Fin n) | 0 < f x} ∈ 𝓝 0 := by
    have hh : Tendsto f (𝓝 0) (𝓝 (f 0)) := hcont.continuousAt (hWo.mem_nhds hW0)
    exact hh.eventually (eventually_gt_nhds hfzero)
  obtain ⟨ρ, hρ, czd⟩ := Metric.mem_nhds_iff.mp (inter_mem (hWo.mem_nhds hW0) lHO)
  let R := min ρ S / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRρ : R < ρ := by
    have := min_le_left ρ S
    dsimp [R]
    linarith
  have hRS : R < S := by
    have := min_le_right ρ S
    dsimp [R]
    linarith
  have hRW : Metric.closedBall (0 : Qa ℝ (Fin n)) R ⊆ W :=
    fun x hx => (czd (closedBall_subset_ball hRρ hx)).1
  have hpos (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (R / 4)) : 0 < f x :=
    (czd ((Metric.ball_subset_ball (by linarith : R / 4 ≤ ρ)) hx)).2
  have hUW : Metric.ball (0 : Qa ℝ (Fin n)) (R / 4) ⊆ W :=
    (fun x hx => hRW (ball_subset_closedBall
      ((Metric.ball_subset_ball (by linarith : R / 4 ≤ R)) hx)))
  refine ⟨Metric.ball 0 (R / 4), isOpen_ball, Metric.mem_ball_self (by positivity),
    hUW.trans hWV, hpos, ?_⟩
  intro x hx z hz y hy t ht hxz hzy
  apply @Poincare.air.alU.oPY
    _ h.toMetricSpace f x z y t ht hxz hzy
  intro _ _
  let a : Fin 3 → Qa ℝ (Fin n) := ![z, x, y]
  have ha : ∀ j, a j ∈ Metric.ball 0 (R / 4) := by
    intro j
    fin_cases j
    · exact hz
    · exact hx
    · exact hy
  have hv := wrs g hc p mK gs h q Φ
    (fun k => Real.sqrt (Q k)) (fun k => Real.sqrt_pos.mpr (hQ k)) hQzero
    (fun k u v => by
      change ((ac3 g (Q k) (hQ k)).edist u v).toReal = _
      rw [beT, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)])
    hR hRS hsource htarget ads hRW hdist f
    (fun u hu => aoS.tendsto_at (hWV hu)) 2 a ha (fun j => hpos _ (ha j))
  filter_upwards [hv] with c hc'
  obtain ⟨w, _, hw⟩ := hc'
  refine ⟨w, ?_, ?_⟩
  · simpa [a] using hw 0
  · simpa [a] using hw 1
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
theorem wu3
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [PreconnectedSpace M]
    (g : ℕ → RiemannianMetric n M)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (q : ℕ → M)
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S r : ℝ} (hr : 0 < r) (hrS : r < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (g k).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (g k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ h.cV x v ∧ h.cV x v ≤ 3 * ‖v‖ / 2)
    (hconv : Qe (fun k => (g k).c7 (Φ k))
      h.jd atTop (Metric.closedBall 0 r)) :
    Qe
      (fun k (z : Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
        ((g k).edist (Φ k z.1) (Φ k z.2)).toReal)
      (fun z => (h.edist z.1 z.2).toReal) atTop
      (Metric.closedBall 0 (r / 20) ×ˢ Metric.closedBall 0 (r / 20)) := by
  let s := r / 10
  have hs : 0 < s := by dsimp [s]; positivity
  have h3s : 3 * s < r := by dsimp [s]; linarith
  have fkG : h.ball 0 (3 * s) ⊆ Metric.closedBall 0 r := by
    intro x hx
    have nW := (h.eKC hbound 0 x).1.trans_lt hx
    have hnorm : ‖x‖ / 2 < 3 * s := by
      simpa only [sub_zero] using
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp nW
    simp only [Metric.mem_closedBall, dist_zero_right]
    dsimp [s] at hnorm
    linarith
  have cQ : Metric.closedBall (0 : Qa ℝ (Fin n)) (r / 20) ⊆
      Metric.ball 0 s ∩ h.ball 0 s := by
    intro x hx
    have hnorm : ‖x‖ ≤ r / 20 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      dsimp [s]
      linarith
    · have j4 := (h.eKC hbound 0 x).2
      simp only [sub_zero] at j4
      apply j4.trans_lt
      apply (ENNReal.ofReal_lt_ofReal_iff hs).mpr
      dsimp [s]
      linarith
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let C := 1 + min (1 / 2) (ε / (4 * s))
  have hC : 1 < C := by
    have hh : 0 < min (1 / 2 : ℝ) (ε / (4 * s)) := lt_min (by norm_num) (by positivity)
    dsimp [C]
    linarith
  have yJ : (C - 1) * (2 * s) < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * s)).mp
      (min_le_right (1 / 2 : ℝ) (ε / (4 * s)))
    dsimp [C]
    nlinarith
  filter_upwards [pje g h Φ
    (isCompact_closedBall _ _) hconv hC] with k hk z hz
  have hx := cQ hz.1
  have hy := cQ hz.2
  obtain ⟨yI, wL⟩ := pjf (g k) h (q k) (Φ k)
    hs (zero_lt_one.trans hC) hrS.le h3s (hsource k) (htarget k)
    (ads k) fkG hk hrS hx hy
  have fE2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.edist_ne_top z.1 z.2)) yI
  have lHY := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((g k).edist_ne_top (Φ k z.1) (Φ k z.2))) wL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_lt_one.trans hC).le] at fE2 lHY
  have abE : (h.edist z.1 z.2).toReal < 2 * s := by
    have hx' : (h.edist 0 z.1).toReal < s :=
      (ENNReal.lt_ofReal_iff_toReal_lt (h.edist_ne_top 0 z.1)).mp hx.2
    have hy' : (h.edist 0 z.2).toReal < s :=
      (ENNReal.lt_ofReal_iff_toReal_lt (h.edist_ne_top 0 z.2)).mp hy.2
    have ht := @dist_triangle _ h.toMetricSpace.toPseudoMetricSpace z.1 0 z.2
    rw [@dist_comm _ h.toMetricSpace.toPseudoMetricSpace z.1 0] at ht
    change (h.edist z.1 z.2).toReal ≤ (h.edist 0 z.1).toReal + (h.edist 0 z.2).toReal at ht
    linarith
  change |(h.edist z.1 z.2).toReal - ((g k).edist (Φ k z.1) (Φ k z.2)).toReal| < ε
  have hprod := mul_le_mul_of_nonneg_left abE.le (sub_pos.mpr hC).le
  apply abs_lt.mpr
  constructor
  · nlinarith
  · by_cases hh : ((g k).edist (Φ k z.1) (Φ k z.2)).toReal ≤ (h.edist z.1 z.2).toReal
    · have hm := mul_le_mul_of_nonneg_left hh (sub_pos.mpr hC).le
      nlinarith
    · linarith
end PoincareMT.RiemannianMetric
universe u
namespace PoincareMT.bY
theorem wuR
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
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q atTop (𝓝 0))
    (q : ℕ → ℕ → M)
    (hcenter : ∀ j k, 3 / 4 ≤
      (((F.aCg (Q k) (hQ k) t₀ ht₀).metric 0).edist p (q j k)).toReal) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
      (∀ k j s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q j (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ 5) ∧
      (∀ k j, (Φ k j).source = Metric.ball 0 S ∧
        (Φ k j).target = ((G k).metric 0).ball (q j (σ k)) S ∧
        Φ k j 0 = q j (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q j (σ k))).symm
          (extChartAt (𝓡 n) (q j (σ k)) (q j (σ k)))
            (L₀ k j v) (L₀ k j w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q j (σ k)) (Φ k j w))
          (L₀ k j).toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S, ((G k).metric 0).og
          (fun t => Φ k j (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q j (σ k)) (Φ k j w) = ENNReal.ofReal ‖w‖) ∧
      ∃ (g : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : ∀ j, aO (g j)) (r : ℝ),
        0 < r ∧ 2 * r < S / 4 ∧
        (∀ k j, ∀ x ∈ Metric.closedBall 0 (2 * r), ∀ v,
          (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ((G k).metric 0).c7 (Φ k j) x v v ∧
          ((G k).metric 0).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
        (∀ j v w, (g j).inner 0 v w = inner ℝ v w) ∧
        (∀ j (x v : EuclideanSpace ℝ (Fin n)), ‖v‖ / 2 ≤ (g j).cV x v ∧
          (g j).cV x v ≤ 3 * ‖v‖ / 2) ∧
        (∀ j x v, (g j).inner x x v = inner ℝ x v) ∧
        (∀ j x, 2 * r ≤ ‖x‖ → (g j).jd x = innerSL ℝ) ∧
        (∀ j m C, IsCompact C → C ⊆ Metric.closedBall 0 r → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k j)))
          (iteratedFDeriv ℝ m (g j).jd) atTop C) ∧
        (∀ j x, x ∈ Metric.closedBall 0 r → (D j).iQ x = 0) ∧
        ∀ j, TendstoUniformlyOn
          (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
            (((G k).metric 0).edist (Φ k j z.1) (Φ k j z.2)).toReal)
          (fun z => ((g j).edist z.1 z.2).toReal) atTop
          (Metric.closedBall 0 (r / 20) ×ˢ Metric.closedBall 0 (r / 20)) := by
  obtain ⟨S, hS, cAS, σ, hσ, L₀, Φ, kq, abp, g, D, r, hr, hrS,
    fEJ, lIJ, d7U, afr, abY, qO, hflat⟩ :=
      F.wul hC hcomplete yZ
        hK hbound hκ ark hn t₀ ht₀ p hzero Q hQ hQzero q hcenter
  let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
  refine ⟨S, hS, cAS, σ, hσ, L₀, Φ, kq, abp, g, D, r, hr, hrS,
    fEJ, lIJ, d7U, afr, abY, qO, hflat, ?_⟩
  intro j
  have hconv : TendstoUniformlyOn
      (fun k => ((G k).metric 0).c7 (Φ k j))
      (g j).jd atTop (Metric.closedBall 0 r) := by
    have nQ := qO j 0 (Metric.closedBall 0 r) (isCompact_closedBall _ _) Subset.rfl
    have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn nQ
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using hvalue
  exact RiemannianMetric.wu3
    (fun k => (G k).metric 0) (g j) (fun k => q j (σ k)) (fun k => Φ k j)
    hr (by linarith) (fun k => (abp k j).1) (fun k => (abp k j).2.1)
    (fun k => (abp k j).2.2.2.2.2.2) (d7U j) hconv
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
set_option maxHeartbeats 600000 in
theorem wxc
    {m : ℕ} (hm : 0 < m) {M : Type u}
    [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [NoncompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    (hC : ai0.{u}) (F : bY (m + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ (m + 1)) ≤
        (F.metric t).e6 ((F.metric t).ball x r))
    (t₀ : ℝ) (ht₀ : t₀ < 0) (p : M)
    (aFo : ¬ BddAbove (range (fun x =>
      ((F.metric t₀).edist p x).toReal ^ 2 * (F.connection t₀).aF x))) :
    ∃ (q : ℕ → M) (r : ℕ → ℝ)
      (hQ : ∀ i, 0 < (F.connection t₀).aF (q i)),
      let Q := fun i => (F.connection t₀).aF (q i)
      let L := fun i => r i * Real.sqrt (Q i)
      let H := fun i => F.eaL (Q i) (hQ i) t₀
      (∀ i, 0 < r i ∧
        (∀ x ∈ (F.metric t₀).ball (q i) (r i),
          (F.connection t₀).aF x ≤ 4 * Q i) ∧
        ∀ s ≤ t₀, ∀ x ∈ (F.metric t₀).ball (q i) (r i),
          (F.connection s).iQ x ≤
            4 * (((m + 1 : ℕ) : ℝ)) ^ 2 * Q i) ∧
      Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop ∧
      Tendsto r atTop atTop ∧ Tendsto L atTop atTop ∧
      Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal * Real.sqrt (Q i))
        atTop atTop ∧
      Tendsto (fun i => r i / ((F.metric t₀).edist p (q i)).toReal) atTop (𝓝 0) ∧
      BddAbove (range Q) ∧
      (∀ i s, s ∈ Iio (-t₀ * Q i) → t₀ + s / Q i < 0) ∧
      (∀ i a, Icc a 0 ⊆ interior (Iio (-t₀ * Q i))) ∧
      (∀ i s, s ∈ Iio (-t₀ * Q i) → mC ((H i).metric s)) ∧
      (∀ i s, s ∈ Iio (-t₀ * Q i) → ∀ x,
        ((H i).connection s).aaO x) ∧
      (∀ i s, s ≤ 0 → ∀ x ∈ ((H i).metric 0).ball (q i) (L i),
        ((H i).connection s).aF x ≤ 4) ∧
      (∀ i, ((H i).connection 0).aF (q i) = 1) ∧
      ∃ ν : ℝ, 0 < ν ∧
        (∀ᶠ i in atTop, ENNReal.ofReal ν ≤
          ((H i).metric 0).e6 (((H i).metric 0).ball (q i) 1)) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
          ∃ G : al3
            (fun _ => (d5.btL (m + 1) M).shrink)
            (fun i t => (H i).shrink.metric (t - δ))
            (fun i => equivShrink M (q i)) δ,
            (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
            (0 < (G.m4.connection 0).iQ G.base ∧
             (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
               (G.m4.connection t).iQ x ≤
                 4 * (((m + 1 : ℕ) : ℝ)) ^ 2) ∧
             (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
               (G.m4.connection t).aaO x)) := by
  obtain ⟨q, r, adh, hd, hr, hL, hdQ, hratio, bsX⟩ :=
    F.wpC hC hcomplete yZ
      hK hbound ht₀.le p aFo
  have hQ (i : ℕ) : 0 < (F.connection t₀).aF (q i) := (adh i).1
  let Q := fun i => (F.connection t₀).aF (q i)
  let L := fun i => r i * Real.sqrt (Q i)
  let H := fun i => F.eaL (Q i) (hQ i) t₀
  have htime (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i)) : t₀ + s / Q i < 0 := by
    have h := (div_lt_iff₀ (hQ i)).mpr hs
    linarith
  have ko (i : ℕ) (a : ℝ) : Icc a 0 ⊆ interior (Iio (-t₀ * Q i)) := by
    rw [isOpen_Iio.interior_eq]
    intro s hs
    exact hs.2.trans_lt (mul_pos (neg_pos.mpr ht₀) (hQ i))
  have cBz (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i)) :
      mC ((H i).metric s) := by
    apply F.dDO
    exact hcomplete _ (htime i s hs).le
  have cuG (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i)) (x : M) :
      ((H i).connection s).aaO x := by
    apply F.cJk
    exact yZ _ (htime i s hs).le x
  have hball (i : ℕ) : ((H i).metric 0).ball (q i) (L i) =
      (F.metric t₀).ball (q i) (r i) := by
    change (ac3 (F.metric (t₀ + 0 / Q i)) (Q i) (hQ i)).ball (q i) (L i) = _
    rw [cJj, zero_div, add_zero]
    dsimp only [L]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hQ i)).ne']
  have dpr (i : ℕ) (s : ℝ) (hs : s ≤ 0) (x : M)
      (hx : x ∈ ((H i).metric 0).ball (q i) (L i)) :
      ((H i).connection s).aF x ≤ 4 := by
    have hst : t₀ + s / Q i ≤ t₀ :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
    have hscalar := ((F.ioP hC hcomplete
      yZ hK hbound x) (hst.trans ht₀.le) ht₀.le hst).trans
        ((adh i).2.2.1 x ((hball i) ▸ hx))
    dsimp only [H, eaL]
    rw [dDK]
    have h := mul_le_mul_of_nonneg_left hscalar (inv_nonneg.mpr (hQ i).le)
    calc
      _ ≤ (Q i)⁻¹ * (4 * Q i) := h
      _ = 4 * ((Q i)⁻¹ * Q i) := by ring
      _ = 4 := by rw [inv_mul_cancel₀ (hQ i).ne', mul_one]
  have aC5 (i : ℕ) : ((H i).connection 0).aF (q i) = 1 := by
    dsimp only [H, eaL]
    rw [dDK, zero_div, add_zero]
    exact inv_mul_cancel₀ (hQ i).ne'
  let η : ℝ := (2 * (((m + 1 : ℕ) : ℝ)))⁻¹
  have hn : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hη : 0 < η := by dsimp [η]; positivity
  have bbM : η ≤ 1 := by
    dsimp [η]
    exact (inv_le_one₀ (by positivity)).mpr (by linarith)
  have jg : 4 * (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ η⁻¹ ^ 2 := by
    dsimp [η]
    rw [inv_inv]
    nlinarith
  let ν := κ * η ^ (m + 1)
  have hν : 0 < ν := mul_pos hκ (pow_pos hη _)
  have z9 : ∀ᶠ i in atTop, ENNReal.ofReal ν ≤
      ((H i).metric 0).e6 (((H i).metric 0).ball (q i) 1) := by
    filter_upwards [hL.eventually_ge_atTop η] with i hi
    have cQ := wxE
      F ark (Q i) (hQ i) t₀ ht₀.le (q i) hη hi jg (adh i).2.2.2
    exact cQ.trans (MeasureTheory.measure_mono
      (fun _ hx => lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal bbM)))
  let A : ℕ → ℝ := fun i => (i : ℝ) + 1
  have hA : Tendsto A atTop atTop := tendsto_atTop_mono
    (fun i => show (i : ℝ) ≤ A i by dsimp [A]; linarith) tendsto_natCast_atTop_atTop
  obtain ⟨δ, hδ, aBe, G, azO, aBm, buS, dTv⟩ :=
    piE hC hm
      (fun _ => d5.btL (m + 1) M)
      (fun i => Iio (-t₀ * Q i)) H q A L hA hL (fun i => ko i (-A i))
      (fun i s hs => cBz i s (interior_subset (ko i (-A i) hs)))
      (fun i s hs => cuG i s (interior_subset (ko i (-A i) hs)))
      (fun i s hs => dpr i s hs.2) aC5 hν z9
  refine ⟨q, r, hQ, (fun i => (adh i).2), hd, hr, hL, hdQ, hratio, bsX,
    htime, ko, cBz, cuG, dpr, aC5,
    ν, hν, z9, δ, hδ, aBe, G, azO, aBm, ?_, dTv⟩
  intro t ht x
  exact (buS t ht x).trans_eq (mul_comm _ _)
end PoincareMT.bY
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
theorem wo4
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
    (F : ∀ k, bY (m + 1) (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (A L : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    (aC5 : ∀ k, ((F k).connection 0).aF (p k) = 1)
    {ν : ℝ} (hν : 0 < ν)
    (z9 : ∀ᶠ k in atTop, ENNReal.ofReal ν ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < η ∧
      ∃ G : al3 (fun k => (C k).shrink)
        (fun k t => (F k).shrink.metric (t - δ))
        (fun k => equivShrink (C k).carrier (p k)) δ,
        (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
        (1 / 2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 *
          (G.m4.connection 0).iQ G.base ∧
        (0 < (G.m4.connection 0).iQ G.base ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).iQ x ≤
             ((m + 1 : ℕ) : ℝ) ^ 2 * 4) ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).aaO x)) := by
  obtain ⟨ε, hε, a1J, adr⟩ := pis hC hm
  let δ := min ε η / 2
  have hδ : 0 < δ := div_pos (lt_min hε hη) (by norm_num)
  have hδε : δ < ε := by
    have := min_le_left ε η
    dsimp [δ]
    linarith
  have hδη : δ < η := by
    have := min_le_right ε η
    dsimp [δ]
    linarith
  have aBe : δ < 1 := hδε.trans a1J
  have hsource : ∀ᶠ k in atTop,
      (1 : ℝ) / 2 ≤ ((F k).connection (-δ)).aF (p k) := by
    filter_upwards [hA.eventually_ge_atTop 2,
      hL.eventually_ge_atTop (64 * (((m + 1 : ℕ) : ℝ) + 8))] with k hkA hkL
    have hsub : Icc (-2 : ℝ) 0 ⊆ Icc (-A k) 0 :=
      Icc_subset_Icc (by linarith) le_rfl
    exact adr (C k).carrier (J k) (F k) (fun _ ht => hJ k (hsub ht))
      (fun t ht => hcomplete k t (hsub ht)) (fun t ht => yZ k t (hsub ht)) (p k)
      (fun t ht x hx => hscalar k t (hsub ht) x
        (hx.trans_le (ENNReal.ofReal_le_ofReal hkL))) (aC5 k)
      (-δ) ⟨by linarith, by linarith⟩
  obtain ⟨G, hzero⟩ := piC
    hC hm C J F p A L hA hL hJ hcomplete yZ hscalar hν z9 hδ aBe
  obtain ⟨azO, buS, dTv⟩ :=
    piD
      hC C J F p A L hA hL hJ yZ hscalar hδ G hzero
  have lHp : ∀ᶠ k in atTop,
      (1 : ℝ) / 2 ≤ (((F k).shrink.bd3 δ).connection 0).aF
        (equivShrink (C k).carrier (p k)) := by
    filter_upwards [hsource] with k hk
    change (1 : ℝ) / 2 ≤ ((F k).shrink.connection (0 - δ)).aF _
    rw [dw6, Equiv.symm_apply_apply, zero_sub]
    exact hk
  have bBU := al3.jLX
    (C := fun k => (C k).shrink)
    (fun k => (F k).shrink.bd3 δ) G hδ
    (fTp J A hA hJ δ) lHp
  refine ⟨δ, hδ, aBe, hδη, G, azO, bBU, ?_, buS, dTv⟩
  by_contra h
  have atw := mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg (((m + 1 : ℕ) : ℝ))) (le_of_not_gt h)
  linarith
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem wpa
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
    (F : ∀ k, bY (m + 1) (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (A L : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    {ν δ : ℝ} (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (aBe : δ ≤ 1)
    (z9 : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, ENNReal.ofReal (ν * r ^ (m + 1)) ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) r)) :
    ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ENNReal.ofReal ((ν / 2 ^ (m + 1)) * r ^ (m + 1)) ≤
        ((F k).metric (-δ)).e6 (((F k).metric (-δ)).ball (p k) r) := by
  intro r hr
  let D : ℝ := 4 * ((m + 1 : ℕ) : ℝ) + 32
  let R : ℝ := max r (D + 1)
  have hrR : r ≤ R := le_max_left _ _
  have hR : 0 < R := hr.trans_le hrR
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDR : D < R := lt_of_lt_of_le (lt_add_one D) (le_max_right _ _)
  filter_upwards [hA.eventually_ge_atTop 1, hL.eventually_ge_atTop (2 * R),
    z9 R hR] with k hkA hkL fTB
  have hsub : Icc (-δ) 0 ⊆ Icc (-A k) 0 :=
    Icc_subset_Icc (by linarith) le_rfl
  have ht : -δ ∈ Icc (-A k) 0 := hsub ⟨le_rfl, neg_nonpos.mpr hδ⟩
  have aE3 := (F k).piA hC hm
    (neg_nonpos.mpr hδ) (fun _ hs => hJ k (hsub hs))
    (fun t hs => hcomplete k t (hsub hs)) (fun t hs => yZ k t (hsub hs))
    (by norm_num : (0 : ℝ) ≤ 4) (p k)
    (fun t hs => hscalar k t (hsub hs)) hR
    (show R + (4 * ((m + 1 : ℕ) : ℝ) + 8 * 4) * (0 - -δ) < 2 * R by
      have hprod : D * δ ≤ D := mul_le_of_le_one_right hD aBe
      dsimp only [D] at hprod hDR
      nlinarith) hkL
  have aPA : ν * R ^ (m + 1) ≤
      (((F k).metric (-δ)).e6
        (((F k).metric (-δ)).ball (p k) (2 * R))).toReal := by
    have h := ENNReal.toReal_mono
      (((F k).metric (-δ)).b44 (hcomplete k _ ht) _ _)
      (fTB.trans aE3)
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hν (pow_nonneg hR.le _))] using h
  have m5 (x : (C k).carrier) (v : Qf (𝓡 (m + 1)) x) :
      0 ≤ ((F k).connection (-δ)).e4 x v v :=
    (((F k).connection (-δ)).aH9
      (hC.acO (m + 1) _ _ _) x (yZ k _ ht x) v).1
  have hratio := ((F k).metric (-δ)).fHe
    ((F k).connection (-δ)) (by omega) (hcomplete k _ ht) m5 (p k)
    hr (by positivity : 0 < 2 * R) (by linarith : r ≤ 2 * R)
  have heq : ν * R ^ (m + 1) / (2 * R) ^ (m + 1) = ν / 2 ^ (m + 1) := by
    rw [mul_pow]
    field_simp
  have cQ : (ν / 2 ^ (m + 1)) * r ^ (m + 1) ≤
      (((F k).metric (-δ)).e6 (((F k).metric (-δ)).ball (p k) r)).toReal := by
    apply (le_div_iff₀ (pow_pos hr _)).mp
    rw [← heq]
    exact (div_le_div_of_nonneg_right aPA (by positivity)).trans hratio
  exact (ENNReal.ofReal_le_ofReal cQ).trans_eq
    (ENNReal.ofReal_toReal
      (((F k).metric (-δ)).b44 (hcomplete k _ ht) _ _))
end PoincareMT.bY
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t3Space
theorem ioO
    {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (v : ℝ)
    (z9 : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, ENNReal.ofReal (v * r ^ n) ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) r)) :
    ∀ r : ℝ, 0 < r → ENNReal.ofReal (v * r ^ n) ≤
      (G.m4.metric 0).e6 ((G.m4.metric 0).ball G.base r) := by
  obtain ⟨a, b, ha, hb, hbT, _⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr hT)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  apply W.ioO ⟨ha, hb⟩ hcomplete
  intro r hr
  exact (G.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat N)).eventually
    (z9 r hr)
end PoincareMT.al3
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
  PoincareMT.bZx PoincareMT.bZy PoincareMT.bsl
theorem wpb
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
    (F : ∀ k, bY (m + 1) (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (A L : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    {ν δ : ℝ} (hν : 0 ≤ ν) (hδ : 0 < δ) (aBe : δ ≤ 1)
    (z9 : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, ENNReal.ofReal (ν * r ^ (m + 1)) ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) r))
    (G : al3 (fun k => (C k).shrink)
      (fun k t => (F k).shrink.metric (t - δ))
      (fun k => equivShrink (C k).carrier (p k)) δ)
    (azO : G.f9.aio (G.m4.metric 0)) :
    ∀ r : ℝ, 0 < r → ENNReal.ofReal ((ν / 2 ^ (m + 1)) * r ^ (m + 1)) ≤
      (G.m4.metric 0).e6 ((G.m4.metric 0).ball G.base r) := by
  apply al3.ioO
    (C := fun k => (C k).shrink)
    (fun k => (F k).shrink.bd3 δ) G hδ
    (fTp J A hA hJ δ) azO
  intro r hr
  have hbound := wpa
    hC hm C J F p A L hA hL hJ hcomplete yZ hscalar hν hδ.le aBe z9 r hr
  filter_upwards [hbound] with k hk
  dsimp only [d5.shrink, gDG]
  rw [zero_sub, eOf, Equiv.symm_apply_apply]
  exact hk
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  bY.aK7 bY.aK8 bY.aK9
  cbE ezf
local instance aftv {n : ℕ} (C : d5 n) :
    Qk C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qi M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {K : oz 3 M} {S : afq K}
theorem zgR
    (P : byO.{u})
    (L : awI S) {t₀ : ℝ} (ht₀ : t₀ < 0) :
    ∀ (q : ℕ → L.convergence.limit.carrier.carrier) (Q : ℕ → ℝ)
      (hQ : ∀ i, 0 < Q i) {δ : ℝ}, 0 < δ →
      let F := L.convergence.limit.flow
      let H := fun i =>
        (F.ulift : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).cCS
          (Q i) (hQ i) t₀
      ∀ G : al3
        (fun _ => (d5.btL 3
          (ULift.{u} L.convergence.limit.carrier.carrier)).shrink)
        (fun i t => (H i).shrink.metric (t - δ))
        (fun i => equivShrink (ULift.{u} L.convergence.limit.carrier.carrier)
          (ULift.up (q i))) δ,
        (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) →
        0 < (G.m4.connection 0).iQ G.base →
        (∀ t ∈ Iio δ, ∀ x, (G.m4.connection t).iQ x ≤ 36) →
        (∀ t ∈ Iio δ, ∀ x, (G.m4.connection t).aaO x) →
        (letI := G.f9.aTE (G.m4.metric 0)
          ∃ γ : ℝ → G.f9.carrier, Isometry γ ∧ γ 0 = G.base) →
        let V := (G.m4.ulift : bY 3 (ULift.{u} G.f9.carrier) (Iio δ))
        ∃ C : d5.{u} 2,
          letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
          ∃ A : oz 2 C.carrier,
            A.kappa = K.kappa / 1458 ∧ Nonempty (bC7 A) ∧
            ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
                ULift.{u} G.f9.carrier,
              (∀ (t : ℝ), t ≤ 0 → ∀ (z : C.carrier × ℝ)
                (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
                (V.metric t).inner (e z)
                  (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
                  (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                    (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
              (∀ (t : ℝ), t ≤ 0 → ∀ x,
                (A.flow.connection t).iQ (e.symm x).1 =
                  (V.connection t).iQ x) := by
  intro q Q hQ δ hδ
  dsimp only
  intro G hc hn hb hop w8
  let V : bY 3 (ULift.{u} G.f9.carrier) (Iio δ) := G.m4.ulift
  let W := Poincare.Geometry.bY.ad8.asr V
    (show Iic (0 : ℝ) ⊆ Iio δ from fun _ ht => ht.trans_lt hδ)
    ordConnected_Iic (show (Iic (0 : ℝ)).Nontrivial from
      ⟨-1, by norm_num, 0, by simp, by norm_num⟩)
  have hcomplete : ∀ t ≤ 0, mC (W.metric t) := by
    intro t ht
    exact (G.m4.daL t).mpr (hc t (ht.trans_lt hδ))
  have yZ : ∀ t ≤ 0, ∀ x, (W.connection t).aaO x := by
    intro t ht x
    exact (G.m4.cAl t x).mpr
      (hop t (ht.trans_lt hδ) x.down)
  have hbound : ∀ t ≤ 0, ∀ x, (W.connection t).iQ x ≤ 36 := by
    intro t ht x
    simpa only [W, V, Poincare.Geometry.bY.ad8.asr,
      G.m4.b0V] using hb t (ht.trans_lt hδ) x.down
  have b6x := L.zgS
    P.curvature ht₀ q Q hQ hδ G hc
  have zgT : ∀ t ∈ Iio δ,
      a9p (V.metric t) (V.connection t) (K.kappa / 729) := by
    intro t ht
    exact G.m4.iFX t (b6x t ht)
  have ark : aBl W (K.kappa / 729) :=
    V.yyd hδ zgT
  have hscalar : ∃ p, 0 < (W.connection 0).aF p := by
    refine ⟨ULift.up G.base, ?_⟩
    have mo : 0 < (W.connection 0).iQ (ULift.up G.base) := by
      simpa only [W, V, Poincare.Geometry.bY.ad8.asr,
        G.m4.b0V] using hn
    have acM := (W.connection 0).b1X
      (P.curvature.acO 3 (ULift.{u} G.f9.carrier)
        (W.metric 0) (W.connection 0)) (ULift.up G.base) (yZ 0 le_rfl _)
    norm_num at acM
    nlinarith
  let := G.f9.aTE (G.m4.metric 0)
  obtain ⟨γ, hγ, _⟩ := w8
  let dDW : ℝ → ULift.{u} G.f9.carrier := fun s => ULift.up (γ s)
  have evN : ∀ s t : ℝ, (W.metric 0).edist (dDW s) (dDW t) =
      ENNReal.ofReal |s - t| := by
    intro s t
    rw [show (W.metric 0).edist (dDW s) (dDW t) =
      (G.m4.metric 0).edist (γ s) (γ t) from G.m4.cHT 0 _ _]
    change edist (γ s) (γ t) = ENNReal.ofReal |s - t|
    rw [hγ.edist_eq, edist_dist, Real.dist_eq]
  obtain ⟨C, A, hconstant, aeV, e, d7, hnorm⟩ :=
    W.iyQ P hcomplete yZ
      (by norm_num : (0 : ℝ) ≤ 36) hbound (div_pos K.aqS (by norm_num))
      ark hscalar dDW evN
  refine ⟨C, A, ?_, aeV, e, d7, hnorm⟩
  calc
    A.kappa = (K.kappa / 729) / 2 := hconstant
    _ = K.kappa / 1458 := by ring
end PoincareMT.awI
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qg (𝓡 2) ∞ M]
  [Qi M] [Qn M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {K : oz 2 M} {S : afq K}
theorem zjV
    (G : ahf S) (hcompact : CompactSpace G.limit.carrier.carrier)
    {c : ℝ} (hc : 0 < c)
    (aeV : ∀ x, (G.limit.flow.connection (-1)).aF x = c) :
    Tendsto (fun k => a9f.bJM
      ((S.rescaling (G.subsequence k)).flow.connection (-1))) atTop (𝓝 0) := by
  let : CompactSpace M := G.jK3 hcompact
  have hR := G.zko hcompact aeV
  exact a9f.zkp
    (fun k => (S.rescaling (G.subsequence k)).flow.connection (-1)) hc hR
    (a9f.zkq _ hc hR)
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "V" => EuclideanSpace ℝ I
local notation "Idx" => Fin 4 → I
theorem pIS
    {g0 g1 : RiemannianMetric 3 V} (D0 : aO g0) (D1 : aO g1)
    (e : V ≃L[ℝ] V) (x : V)
    (he : ∀ v w, g0.inner x (e v) (e w) = inner ℝ v w)
    (hzero : ∀ u v : V, D0.aeZ u v x = 0) :
    let b := EuclideanSpace.basisFun I ℝ
    let H : r6 3 V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    let X := g0.acp H x
    let Y := g0.acp (D0.j7 H) x
    let Z := g0.acp (D0.j7 (D0.j7 H)) x
    let a := ‖(M04.aSO g1 x e.toContinuousLinearMap).inverse‖
    let r := ‖(WithLp.toLp 2 (fun p : I × I => D0.e4 x (e (b p.1)) (e (b p.2))) :
      EuclideanSpace ℝ (I × I))‖
    |D1.aF x - D0.aF x| ≤ a * X * r +
      (3 + 2 * a * X * (Real.sqrt 3 * a + Real.sqrt 3)) * Z + 18 * a ^ 3 * Y ^ 2 := by
  let b := EuclideanSpace.basisFun I ℝ
  let H : r6 3 V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  let T := D0.j7 H
  let W := D0.j7 T
  let X := g0.acp H x
  let Y := g0.acp T x
  let Z := g0.acp W x
  let Ai := (M04.aSO g1 x e.toContinuousLinearMap).inverse
  let a := ‖Ai‖
  let A0 := M04.aXd g0 x e.toContinuousLinearMap
  let A := M04.aXd g1 x e.toContinuousLinearMap
  let r := ‖(WithLp.toLp 2 (fun p : I × I => D0.e4 x (e (b p.1)) (e (b p.2))) :
    EuclideanSpace ℝ (I × I))‖
  let P := fun i j k => T x ![e (b i), e (b j), e (b k)]
  let K := fun i j k l => W x ![e (b i), e (b j), e (b k), e (b l)]
  have hH : vX H := cCk g0 g1
  have hT : vX T := M04.aBA D0 hH
  have hW : vX W := M04.aBA D0 hT
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have d7A : ‖aSV P‖ = Y :=
    xzS g0 T x (hT.1 x) e he
  have fX3 : ‖(WithLp.toLp 2 (fun v : Idx => K (v 0) (v 1) (v 2) (v 3)) :
      EuclideanSpace ℝ Idx)‖ = Z := by
    have hv : (fun v : Idx => K (v 0) (v 1) (v 2) (v 3)) =
        fun v : Idx => W x (fun j => e (b (v j))) := by
      funext v
      apply congrArg (W x)
      funext j
      fin_cases j <;> rfl
    rw [hv]
    exact lYt g0 W x (hW.1 x) e he
  have yJ : ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2 - A0 p.1 p.2) :
      EuclideanSpace ℝ (I × I))‖ ≤ a * X := by
    rw [xFE g0 g1 x e he]
    exact pKV g0 g1 x e he
  have hc : a1X (Ai - ContinuousLinearMap.id ℝ V) =
      a1X Ai - a1X (ContinuousLinearMap.id ℝ V) := by
    ext p
    simp only [a1X, WithLp.ofLp_toLp, sub_apply,
      inner_sub_right, PiLp.sub_apply]
  have hdiff : ‖a1X Ai - a1X (ContinuousLinearMap.id ℝ V)‖ ≤
      a * X := by
    rw [← hc]
    exact pKV g0 g1 x e he
  have hAi : ‖a1X Ai‖ ≤ Real.sqrt 3 * a := pIy Ai
  have dxC : ‖cnH (WithLp.toLp 2 (fun p : I × I => A p.1 p.2))‖ ≤
      3 + 2 * a * X * (Real.sqrt 3 * a + Real.sqrt 3) := by
    have hb := xEk (a1X Ai)
    change ‖cnH (a1X Ai)‖ ≤ _
    refine hb.trans ?_
    calc
      _ ≤ 3 + (2 * (a * X)) * (Real.sqrt 3 * a + Real.sqrt 3) :=
        add_le_add le_rfl (mul_le_mul
          (mul_le_mul_of_nonneg_left hdiff (by norm_num)) (add_le_add hAi le_rfl)
          (by positivity) (by positivity))
      _ = _ := by ring
  have h := xBl D0 D1 e x hzero
  change |D1.aF x - D0.aF x| ≤
    ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2 - A0 p.1 p.2) :
      EuclideanSpace ℝ (I × I))‖ * r +
    ‖cnH (WithLp.toLp 2 (fun p : I × I => A p.1 p.2))‖ *
      ‖(WithLp.toLp 2 (fun v : Idx => K (v 0) (v 1) (v 2) (v 3)) :
        EuclideanSpace ℝ Idx)‖ + 18 * a ^ 3 * ‖aSV P‖ ^ 2 at h
  rw [fX3, d7A] at h
  refine h.trans ?_
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right yJ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right dxC hZ)) le_rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xEF
    {epsilon u : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 2)
    (hu : u < 1) (B : abl)
    (lZ : acF epsilon u B)
    (g1 : RiemannianMetric 3 E) (D1 : aO g1)
    (D0 : aO (lN.ayN u hu))
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E2 q) (lN.wP x) i j)
    (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hx : lN.wP.symm (0, s) ∈ U) :
    let x := lN.wP.symm (0, s)
    let v := EuclideanSpace.basisFun (Fin 3) ℝ 2
    |D1.e4 x v v| ≤ 54 * epsilon + 2430 * epsilon ^ 2 ∧
      1 / 2 ≤ g1.inner x v v := by
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    change (2 : ℝ) ≤ epsilon⁻¹
    rw [← one_div, le_div_iff₀ hepsilon]
    linarith only [cQ]
  have hbound := jT4 hepsilon hu B lZ g1 D0 q hU hcoeff s hs hx
  have asQ := Proofs.je.pIj D0 D1 _
    (exl u hu) (pKH u hu s)
    (iu3 u hu D0 q s) hepsilon.le cQ
    (hbound 0 (by omega)) (hbound 1 (by omega)) (hbound 2 horder) 2
  have oq := pKH u hu s
    (EuclideanSpace.basisFun (Fin 3) ℝ 2) (EuclideanSpace.basisFun (Fin 3) ℝ 2)
  rw [lZB] at oq
  simp only [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
    one_pow] at oq
  have d7 := lYD (lN.ayN u hu) g1
    (lN.wP.symm (0, s)) (EuclideanSpace.basisFun (Fin 3) ℝ 2)
  rw [oq, mul_one] at d7
  have yJ := d7.trans (hbound 0 (by omega))
  rw [xEG u hu D0 q s,
    lZB, sub_zero] at asQ
  exact ⟨asQ, by linarith only [(abs_le.mp yJ).1, cQ]⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem ivR
    (P : alX.{u}) {F : kW.{u}}
    {C : l5.{u}} {origin a b : ℝ} (hab : a < b)
    (U : TopologicalSpace.Opens C.carrier) (hne : (U : Set C.carrier).Nonempty)
    (e : rJ F C origin 1 (Icc a b) U) :
    ∃ G : bY 3 U (Icc (origin + a) (origin + b)),
      ∀ (s : ℝ) (hs : s ∈ Icc a b) (x : U),
        (∀ v w : Qf (𝓡 3) x,
          (F.metric (origin + s / 1)).inner (e.forward s hs x.val)
            (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x v)
            (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x w) =
              (G.metric (origin + s / 1)).inner x v w) ∧
        (G.connection (origin + s / 1)).aF x =
          (F.connection (origin + s / 1)).aF (e.forward s hs x.val) ∧
        (G.connection (origin + s / 1)).iQ x =
          (F.connection (origin + s / 1)).iQ (e.forward s hs x.val) := by
  have hmem : MapsTo (fun u : ℝ => b + u) (Icc (a - b) 0) (Icc a b) := by
    intro s hs
    constructor <;> linarith only [hs.1, hs.2]
  have hmono : StrictMonoOn (fun u : ℝ => b + u) (Icc (a - b) 0) :=
    fun _ _ _ _ hst => by simpa only [add_comm] using add_lt_add_left hst b
  have lB : ∀ s ∈ Icc (a - b) 0,
      (origin + b) + s / 1 = origin + (b + s) / 1 := by
    intro s _hs
    simp only [div_one]
    ring
  let E := bm9 e (by norm_num : (0 : ℝ) < 1) ordConnected_Icc
    (fun u : ℝ => b + u) hmem hmono lB
  obtain ⟨G0, yA⟩ := aKp.jSM P
    (sub_neg.mpr hab) U hne E
  have hI : Icc (origin + a) (origin + b) ⊆
      Icc ((origin + b) + (a - b)) (origin + b) := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2]
  let G : bY 3 U (Icc (origin + a) (origin + b)) := {
    metric := G0.metric
    connection := G0.connection
    interval := ordConnected_Icc
    nontrivial := ⟨origin + a, ⟨le_rfl, by linarith only [hab]⟩,
      origin + b, ⟨by linarith only [hab], le_rfl⟩, by linarith only [hab]⟩
    smooth := G0.smooth.mono (prod_mono hI Subset.rfl)
    equation := fun t ht y v w => (G0.equation t (hI ht) y v w).mono hI }
  refine ⟨G, ?_⟩
  intro s hs x
  have hsm : s - b ∈ Icc (a - b) 0 := by
    constructor <;> linarith only [hs.1, hs.2]
  have u7 : b + (s - b) = s := by ring
  have htime : (origin + b) + (s - b) / 1 = origin + s / 1 := by
    simp only [div_one]
    ring
  have bDo :
      (⟨(origin + b) + (s - b) / 1,
        fun y : U => E.forward (s - b) hsm y.val⟩ :
          (t : ℝ) × (U → (F.slice t).carrier)) =
        ⟨origin + s / 1, fun y : U => e.forward s hs y.val⟩ := by
    apply Sigma.ext htime
    apply Function.hfunext rfl
    intro y y' hyy
    cases hyy
    have hf := bo7 e (by norm_num : (0 : ℝ) < 1)
      ordConnected_Icc (fun u : ℝ => b + u) hmem hmono lB (s - b) hsm y.val
    have heq : ∀ t (ht : t ∈ Icc a b), t = s →
        HEq (e.forward t ht y.val) (e.forward s hs y.val) := by
      intro t ht hts
      subst t
      rfl
    exact hf.trans (heq _ _ u7)
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    have hm := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
      (F.metric p.1).inner (p.2 x)
        (mfderiv (𝓡 3) (𝓡 3) p.2 x v) (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) bDo
    exact hm.symm.trans (((yA (s - b) hsm x).1 v w).trans
      (congrArg (fun t => (G0.metric t).inner x v w) htime))
  · have hscalar := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
      (F.connection p.1).aF (p.2 x)) bDo
    exact (congrArg (fun t => (G0.connection t).aF x) htime).symm.trans
      ((yA (s - b) hsm x).2.1.trans hscalar)
  · have kq := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
      (F.connection p.1).iQ (p.2 x)) bDo
    exact (congrArg (fun t => (G0.connection t).iQ x) htime).symm.trans
      ((yA (s - b) hsm x).2.2.trans kq)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Proofs.je
open PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xwA {g0 g1 : RiemannianMetric 3 E}
    (D0 : aO g0) (D1 : aO g1) (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    (hzero : ∀ u v : E, D0.aeZ u v x = 0)
    (aTm : D0.e4 x (e (EuclideanSpace.basisFun (Fin 3) ℝ 0))
      (e (EuclideanSpace.basisFun (Fin 3) ℝ 0)) = 1 / 2)
    (aIm : D0.e4 x (e (EuclideanSpace.basisFun (Fin 3) ℝ 2))
      (e (EuclideanSpace.basisFun (Fin 3) ℝ 2)) = 0)
    {gamma : ℝ} (kN : 0 ≤ gamma) (cQ : gamma ≤ 1 / 1200)
    (aYE : g0.acp (fun y (v : Fin 2 → Qf (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma)
    (bIo : g0.acp (D0.j7
      (fun y (v : Fin 2 → Qf (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ gamma)
    (dUG : g0.acp (D0.j7 (D0.j7
      (fun y (v : Fin 2 → Qf (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)))) x ≤ gamma) :
    ¬ (∀ u v : E,
      D1.e4 x u u * g1.inner x v v = D1.e4 x v v * g1.inner x u u) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let H : r6 3 E 2 :=
    fun y v => g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  have hH : vX H := cCk g0 g1
  have d7 (i : Fin 3) :
      1 / 2 ≤ g1.inner x (e (b i)) (e (b i)) ∧
        g1.inner x (e (b i)) (e (b i)) ≤ 3 / 2 := by
    have h := gHo g0 x e he H hH aYE ![i, i]
    change |g1.inner x (e (b i)) (e (b i)) - g0.inner x (e (b i)) (e (b i))| ≤ gamma at h
    rw [he] at h
    have hunit : inner ℝ (b i) (b i) = 1 := by simp [b]
    rw [hunit] at h
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have hang := pHS D0 D1 x e he hzero kN cQ
    aYE bIo dUG 0
  have mJ := pHS D0 D1 x e he hzero kN cQ
    aYE bIo dUG 2
  rw [aTm] at hang
  rw [aIm, sub_zero] at mJ
  have pHT : 9 / 20 ≤ D1.e4 x (e (b 0)) (e (b 0)) := by
    linarith [(abs_le.mp hang).1]
  have fm3 : D1.e4 x (e (b 2)) (e (b 2)) ≤ 1 / 20 := (abs_le.mp mJ).2
  have jG : (9 / 40 : ℝ) ≤
      D1.e4 x (e (b 0)) (e (b 0)) * g1.inner x (e (b 2)) (e (b 2)) := by
    have h := mul_le_mul pHT (d7 2).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by linarith only [pHT] : 0 ≤ D1.e4 x (e (b 0)) (e (b 0)))
    norm_num at h ⊢
    exact h
  have j4 : D1.e4 x (e (b 2)) (e (b 2)) *
      g1.inner x (e (b 0)) (e (b 0)) ≤ (3 / 40 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right fm3
      (show 0 ≤ g1.inner x (e (b 0)) (e (b 0)) by linarith [(d7 0).1])
    have h2 := mul_le_mul_of_nonneg_left (d7 0).2 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    linarith only [h1, h2]
  intro it6
  have heq := it6 (e (b 0)) (e (b 2))
  linarith only [jG, j4, heq]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
private theorem xPB {F : kW.{u}}
    {C : l5.{u}} {origin Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin Q I U) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hst : s = t) (x : C.carrier) : HEq (e.forward s hs x) (e.forward t ht x) := by
  cases hst
  rfl
private theorem xPC {F : kW.{u}} {s t : ℝ}
    {x : (F.slice s).carrier} {y : (F.slice t).carrier} (hst : s = t) (hxy : HEq x y) :
    (F.connection s).aF x = (F.connection t).aF y ∧
      (F.connection s).iQ x = (F.connection t).iQ y ∧
      (F.connection s).agn x = (F.connection t).agn y := by
  cases hst
  cases hxy
  exact ⟨rfl, rfl, rfl⟩
theorem xOx
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants)
    {F : kW.{u}} (O : adG F)
    (awR : F.n5 = S.setup.n5)
    (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
    {base Q window r shift c d L Bold eta : ℝ}
    (hBase : base ∈ Ico (wO p.i) O.H)
    (ko : 0 ≤ window) (aN1 : 64 * (window + 1) ≤ Q)
    (aAE : B.bo6 ≤ Q) (aCi : r⁻¹ ^ 2 ≤ Q)
    (awX : ai7 F)
    (auz : apl F (abg O ∩ Iio base) r)
    (aGp : ∀ t ∈ abg O ∩
        Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    (P : aBn.{u}) {C : l5.{u}} {U : Set C.carrier}
    (e0 : rJ F C (base + shift / Q) Q (Icc c 0) U)
    (hshift : shift ≤ 0) (hd : 0 < d) (hc : c + 2 * d ≤ 0)
    (adr : -window ≤ shift + c - 4 * d) (hL : 1 ≤ L)
    (bCI : 64 * aTJ S B * L * (4 * d) ≤ 1)
    (hU : IsOpen U) (hne : U.Nonempty)
    (dAX : ∀ x ∈ U,
      (F.connection ((base + shift / Q) + c / Q)).aF
        (e0.forward c ⟨le_rfl, by linarith only [hc, hd]⟩ x) ≤ L * Q)
    (jh : 0 < eta) (bT5 : bP8 (4 * L) eta ≤ Q)
    (aFd : ∀ s (hs : s ∈ Icc (c + d) 0), ∀ x ∈ U,
      |(F.connection ((base + shift / Q) + s / Q)).iQ
        (e0.forward s ⟨by linarith only [hs.1, hd], hs.2⟩ x)| ≤ Bold * Q ∧
      (F.connection ((base + shift / Q) + s / Q)).agn
        (e0.forward s ⟨by linarith only [hs.1, hd], hs.2⟩ x) ≤ eta * Q) :
    ∃ (b : ℝ) (hb : b ∈ Icc (c - 4 * d) c),
      ∃ E : rJ F C (base + shift / Q) Q (Icc b 0) U,
        (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0) x,
          E.forward s hs' x = e0.forward s hs x) ∧
        (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
          |(F.connection ((base + shift / Q) + s / Q)).iQ
            (E.forward s hs x)| ≤ max (13 * max (4 * L) 1) Bold * Q ∧
          (F.connection ((base + shift / Q) + s / Q)).agn
            (E.forward s hs x) ≤ eta * Q) ∧
        (b < c - 2 * d ∨ b ∈ Icc (c - 2 * d) c ∧
          ∃ aAm : (base + shift / Q) + b / Q ∈ F.lG,
            ∀ [Nonempty (F.slice ((base + shift / Q) + b / Q)).carrier],
              ∃ i : Fin (F.event ((base + shift / Q) + b / Q) aAm).w6,
                (E.forward b ⟨le_rfl, by linarith only [hb.2, hc, hd]⟩ '' U ∩
                  ((F.event ((base + shift / Q) + b / Q) aAm).caps i).carrier).Nonempty) := by
  have hQ := e0.iO
  have hc0 : c ≤ 0 := by linarith only [hc, hd]
  have c7m : -window ≤ shift + c - 2 * (2 * d) := by
    nlinarith only [adr]
  have eKE : 64 * aTJ S B * L * (2 * (2 * d)) ≤ 1 := by
    nlinarith only [bCI]
  obtain ⟨b, hb, E, aMu, aya, hstop⟩ := lY9
    S B p O awR aPY hC hBase ko aN1 aAE aCi
    awX auz aGp P e0 hshift hc0 (mul_pos two_pos hd)
    c7m hL eKE hU hne dAX jh bT5
  have hb' : b ∈ Icc (c - 4 * d) c := by
    constructor <;> linarith only [hb.1, hb.2]
  have hmem : ∀ u ∈ Icc (-2 * d) 0, c + 2 * d + u ∈ Icc b 0 := by
    intro u hu
    constructor <;> linarith only [hb.2, hc, hu.1, hu.2]
  have hmono : StrictMonoOn (fun u : ℝ => c + 2 * d + u) (Icc (-2 * d) 0) := by
    intro u _ v _ huv
    simpa only [add_comm] using add_lt_add_left huv (c + 2 * d)
  have lB (u : ℝ) (_hu : u ∈ Icc (-2 * d) 0) :
      (base + (shift + c + 2 * d) / Q) + u / Q =
        (base + shift / Q) + (c + 2 * d + u) / Q := by ring
  let f : rJ F C (base + (shift + c + 2 * d) / Q) Q
      (Icc (-2 * d) 0) U :=
    Proofs.je.bm9 E hQ ordConnected_Icc
      (fun u => c + 2 * d + u) hmem hmono lB
  have yA (u : ℝ) (hu : u ∈ Icc (-2 * d) 0)
      (s : ℝ) (hs : s ∈ Icc b 0) (heq : c + 2 * d + u = s) (x : C.carrier) :=
    xPC
      ((lB u hu).trans (congrArg (fun z => (base + shift / Q) + z / Q) heq))
      ((Proofs.je.bo7 E hQ ordConnected_Icc
        (fun u => c + 2 * d + u) hmem hmono lB u hu x).trans
        (xPB E _ hs heq x))
  have ha : -2 * d ≤ 0 := by linarith only [hd]
  have acR (x : C.carrier) (hx : x ∈ U) :
      (F.connection ((base + (shift + c + 2 * d) / Q) + (-2 * d) / Q)).aF
        (f.forward (-2 * d) ⟨le_rfl, ha⟩ x) ≤ L * Q := by
    rw [(yA (-2 * d) ⟨le_rfl, ha⟩ c ⟨hb.2, hc0⟩ (by ring) x).1]
    rw [aMu c ⟨le_rfl, hc0⟩ _ x]
    exact dAX x hx
  have cZy : shift + c + 2 * d ≤ 0 := by linarith only [hshift, hc]
  have xPD : -window ≤ (shift + c + 2 * d) + (-2 * d) := by
    linarith only [adr, hd]
  have dlK : 64 * aTJ S B * L * (-(-2 * d)) ≤ 1 := by
    apply le_trans _ bCI
    apply mul_le_mul_of_nonneg_left (by linarith only [hd])
    have hA := dqy S B
    have hLp : 0 ≤ L := zero_le_one.trans hL
    positivity
  have yI (s : ℝ) (hs : s ∈ Icc c (c + 2 * d)) (x : C.carrier) (hx : x ∈ U) :
      |(F.connection ((base + shift / Q) + s / Q)).iQ
        (E.forward s ⟨hb.2.trans hs.1, hs.2.trans hc⟩ x)| ≤ (13 * max (4 * L) 1) * Q ∧
      (F.connection ((base + shift / Q) + s / Q)).agn
        (E.forward s ⟨hb.2.trans hs.1, hs.2.trans hc⟩ x) ≤ eta * Q := by
    have hu : s - (c + 2 * d) ∈ Icc (-2 * d) 0 := by
      constructor <;> linarith only [hs.1, hs.2]
    have h := xPh S B p O
      awR aPY hC hBase ko aN1 aAE aCi awX auz
      aGp P f cZy ha xPD hx hL (acR x hx) dlK jh bT5
      (s - (c + 2 * d)) hu
    have gII := yA _ hu s ⟨hb.2.trans hs.1, hs.2.trans hc⟩ (by ring) x
    rw [gII.2.1, gII.2.2] at h
    exact h
  refine ⟨b, hb', E, aMu, ?_, hstop⟩
  intro s hs x hx
  by_cases hsc : s ≤ c
  · obtain ⟨_hscalar, hnorm, hneg⟩ := aya s ⟨hs.1, hsc⟩ x hx
    exact ⟨hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le), hneg⟩
  · by_cases hsf : s ≤ c + 2 * d
    · obtain ⟨hnorm, hneg⟩ := yI s ⟨le_of_not_ge hsc, hsf⟩ x hx
      exact ⟨hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ.le), hneg⟩
    · have cva : s ∈ Icc (c + d) 0 :=
        ⟨by linarith only [le_of_not_ge hsf, hd], hs.2⟩
      rw [aMu s ⟨by linarith only [cva.1, hd], hs.2⟩ hs x]
      obtain ⟨hnorm, hneg⟩ := aFd s cva x hx
      exact ⟨hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le), hneg⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem pEd
    (P : alX.{u}) {F : kW.{u}} {T a K : ℝ}
    (ha : a < 0) (hK : 0 ≤ K)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hne : (U : Set (F.slice T).carrier).Nonempty)
    (e : rJ F (F.slice T) T 1 (Icc a 0) U)
    (agZ : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x)
    (kq : ∀ s hs x, x ∈ U →
      (F.connection (T + s / 1)).iQ (e.forward s hs x) ≤ K)
    {s C : ℝ} (hs : s ∈ Icc a 0)
    (xg : Real.exp (6 * K * (-s)) ≤ C ^ 2) :
    ∀ x ∈ U, ∀ v : Qf (𝓡 3) x,
      (F.metric T).inner x v v ≤ C ^ 2 * e.abL s hs x v v ∧
        e.abL s hs x v v ≤ C ^ 2 * (F.metric T).inner x v v := by
  obtain ⟨G, yA⟩ := aKp.jSM P ha U hne e
  have yP (z : U) (v w : Qf (𝓡 3) z) :
      (G.metric T).inner z v w = (F.metric T).inner z.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) z v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) z w) := by
    have bDo :
        (⟨T + 0 / 1, fun y : U => e.forward 0 ⟨ha.le, le_rfl⟩ y.val⟩ :
          (t : ℝ) × (U → (F.slice t).carrier)) =
            ⟨T, (Subtype.val : U → (F.slice T).carrier)⟩ := by
      apply Sigma.ext (by simp)
      apply Function.hfunext rfl
      intro y y' hyy
      cases hyy
      exact agZ _ y.val y.property
    have hpull := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
      (F.metric p.1).inner (p.2 z)
        (mfderiv (𝓡 3) (𝓡 3) p.2 z v) (mfderiv (𝓡 3) (𝓡 3) p.2 z w)) bDo
    exact (congrArg (fun t => (G.metric t).inner z v w)
      (show T + 0 / 1 = T by simp)).symm.trans
        (((yA 0 ⟨ha.le, le_rfl⟩ z).1 v w).symm.trans hpull)
  have hsG : T + s / 1 ∈ Icc (T + a) T := by
    simp only [div_one]
    constructor <;> linarith only [hs.1, hs.2]
  have hTG : T ∈ Icc (T + a) T := ⟨by linarith only [ha], le_rfl⟩
  have hbound : ∀ t ∈ Icc (T + s / 1) T, ∀ z : U,
      (G.connection t).iQ z ≤ K := by
    intro t ht z
    have u7 : t - T ∈ Icc a 0 := by
      simp only [div_one] at ht
      constructor <;> linarith only [ht.1, ht.2, hs.1]
    have hc : T + (t - T) / 1 = t := by simp only [div_one, add_sub_cancel]
    have hnorm : (G.connection t).iQ z =
        (F.connection (T + (t - T) / 1)).iQ
          (e.forward (t - T) u7 z.val) :=
      (congrArg (fun t => (G.connection t).iQ z) hc).symm.trans
        (yA (t - T) u7 z).2.2
    exact hnorm.trans_le (kq (t - T) u7 z.val z.property)
  intro x hx v
  let z : U := ⟨x, hx⟩
  obtain ⟨w, hw⟩ := ((G.metric T).aXJ
    (F.metric T) z (fun v w => (yP z v w).symm)).2 v
  have mK := P.m04.aj0 3 U (Icc (T + a) T) G
    (T + s / 1) T K hsG hTG hsG.2 hK hbound z w
  norm_num only [Nat.cast_ofNat] at mK
  have xlp : Real.exp (6 * K * (T - (T + s / 1))) =
      Real.exp (6 * K * (-s)) := by
    congr 1
    simp only [div_one]
    ring
  rw [xlp] at mK
  have hcancel : Real.exp (6 * K * (-s)) *
      Real.exp (-6 * K * (T - (T + s / 1))) = 1 := by
    rw [← Real.exp_add]
    rw [show 6 * K * (-s) + -6 * K * (T - (T + s / 1)) = 0 by
      simp only [div_one]; ring, Real.exp_zero]
  have hnonneg (t : ℝ) : 0 ≤ (G.metric t).inner z w w := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact ((G.metric t).pos z w hw0).le
  have wL := mul_le_mul_of_nonneg_left mK.1
    (Real.exp_pos (6 * K * (-s))).le
  rw [← mul_assoc, hcancel, one_mul] at wL
  have jG := mK.2.trans
    (mul_le_mul_of_nonneg_right xg (hnonneg (T + s / 1)))
  have j4 := wL.trans (mul_le_mul_of_nonneg_right xg (hnonneg T))
  have hf := ((e.aa6 s hs x hx).contMDiffAt
    (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z hf
    ((contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) z = _ at hd
  have hpull := (yA s hs z).1 w w
  rw [hd] at hpull
  simp only [ContinuousLinearMap.comp_apply] at hpull
  rw [hw] at hpull
  have lVn : (G.metric T).inner z w w = (F.metric T).inner x v v := by
    rw [yP, hw]
  have lVo : e.abL s hs x v v =
      (G.metric (T + s / 1)).inner z w w := by
    simpa only [rJ.abL, one_mul] using hpull
  rw [lVo, ← lVn]
  exact ⟨jG, j4⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
theorem xod
    (hC : kD.{u}) (F : kW.{u})
    {J : Set ℝ} (a5O : aIo F J)
    {T : ℝ} (hTJ : T ∈ J) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (v : Ico (F.event T hT).kQ T)
    (x : (F.slice (F.event T hT).kQ).carrier)
    (hpos : auT F v.1 ((F.event T hT).abr v x))
    {q : (F.slice (F.event T hT).kQ).carrier}
    (hq : q ∈ connectedComponent x) (ana : q ∈ (F.event T hT).acu) :
    connectedComponent x ⊆ interior (F.event T hT).acu ∧
      (F.event T hT).abT.map '' connectedComponent x =
        connectedComponent ((F.event T hT).abT.map x) ∧
      ∀ i, Disjoint ((F.event T hT).abT.map '' connectedComponent x)
        ((F.event T hT).caps i).carrier := by
  let E := F.event T hT
  have htm : E.kQ ∈ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
      ⟨E.ayz, E.ag9.le⟩
  let : CompactSpace (F.slice E.kQ).carrier :=
    isCompact_univ_iff.mp (F.aLV E.kQ htm)
  have hstart : ∀ y ∈ connectedComponent x, ∀ u w : Qf (𝓡 3) y,
      aO.afl (E.aiO.metric v.1) y u w →
        0 < (E.aiO.connection v.1).oH y u w :=
    (Proofs.wI.jSY (E.aiO.connection v.1)
      (F.connection v.1) (E.abr v)
      (fun y u w => (E.bhk v y u w).symm) x).mpr hpos
  obtain ⟨policy⟩ := a5O.nonempty T hTJ hT
  exact xn4 hC E policy v x hstart hq ana
theorem xoe
    (hC : kD.{u}) (F : kW.{u})
    {J : Set ℝ} (a5O : aIo F J)
    {T : ℝ} (hTJ : T ∈ J) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (v : Ico (F.event T hT).kQ T)
    (q : (F.slice (F.event T hT).kQ).carrier)
    (ana : q ∈ (F.event T hT).acu)
    (hpos : auT F v.1 ((F.event T hT).abr v q)) :
    ∀ i, Disjoint (connectedComponent ((F.event T hT).abT.map q))
      ((F.event T hT).caps i).carrier := by
  obtain ⟨_, himage, hfree⟩ := xod hC F
    a5O hTJ hT v q hpos mem_connectedComponent ana
  intro i
  simpa only [himage] using hfree i
theorem pEN
    (hC : kD.{u}) (F : kW.{u})
    {J : Set ℝ} (a5O : aIo F J)
    {T : ℝ} (hTJ : T ∈ J) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (v : Ico (F.event T hT).kQ T)
    (q : (F.slice (F.event T hT).kQ).carrier)
    (ana : q ∈ (F.event T hT).acu)
    {i : Fin (F.event T hT).w6}
    (kS : (connectedComponent ((F.event T hT).abT.map q) ∩
      ((F.event T hT).caps i).carrier).Nonempty) :
    ¬ auT F v.1 ((F.event T hT).abr v q) := by
  intro hpos
  obtain ⟨z, hz, bCD⟩ := kS
  exact Set.disjoint_left.mp (xoe hC F
    a5O hTJ hT v q ana hpos i) hz bCD
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
theorem xob
    (P : alX.{u}) {F : kW.{u}} {origin b : ℝ}
    (hb : b < 0) (U : TopologicalSpace.Opens (F.slice origin).carrier)
    (hcompact : Qc (U : Set (F.slice origin).carrier))
    (hconnected : IsConnected (U : Set (F.slice origin).carrier)) (x0 : U)
    (e : rJ F (F.slice origin) origin 1 (Icc b 0) U)
    (agZ : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (mo : auT F origin x0.val) :
    ∃ (a : ℝ) (ha : a ∈ Ico (origin + b) origin),
      ∃ G : bY 3 U (Icc a origin),
        ∃ d : rJ F (F.slice origin) origin 1 (Icc (a - origin) 0) U,
          (∀ s hs hse x, d.forward s hs x = e.forward s hse x) ∧
          (∀ h x, x ∈ U → HEq (d.forward 0 h x) x) ∧
          (∀ (s : ℝ) (hs : s ∈ Icc (a - origin) 0) (x : U),
            (∀ v w : Qf (𝓡 3) x,
              (F.metric (origin + s / 1)).inner (d.forward s hs x.val)
                (mfderiv (𝓡 3) (𝓡 3) (fun y : U => d.forward s hs y.val) x v)
                (mfderiv (𝓡 3) (𝓡 3) (fun y : U => d.forward s hs y.val) x w) =
                  (G.metric (origin + s / 1)).inner x v w) ∧
            (G.connection (origin + s / 1)).aF x =
              (F.connection (origin + s / 1)).aF (d.forward s hs x.val) ∧
            (G.connection (origin + s / 1)).iQ x =
              (F.connection (origin + s / 1)).iQ (d.forward s hs x.val)) ∧
          (∀ x : U, ∀ v w : Qf (𝓡 3) x,
            0 ≤ (G.connection a).jW x v w v w) ∧
          (∀ t ∈ Ioc a origin, ∀ x : U, ∀ v w : Qf (𝓡 3) x,
            aO.afl (G.metric t) x v w →
              0 < (G.connection t).oH x v w) ∧
          (∀ s ∈ Ico b (a - origin), ∀ (hse : s ∈ Icc b 0) (x : U),
            ¬ auT F (origin + s / 1) (e.forward s hse x.val)) ∧
          (a = origin + b ∨ ∀ x : U,
            ¬ auT F (origin + (a - origin) / 1)
              (d.forward (a - origin) ⟨le_rfl, sub_nonpos.mpr ha.2.le⟩ x.val)) := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨G0, yA⟩ := jSM P hb U hconnected.nonempty e
  have h0 : 0 ∈ Icc b 0 := ⟨hb.le, le_rfl⟩
  have aar : auT F (origin + 0 / 1) (e.forward 0 h0 x0.val) := by
    have aE3 (r : ℝ) (hr : r = origin) (y : (F.slice r).carrier)
        (hy : HEq y x0.val) : auT F r y := by
      cases hr
      rw [eq_of_heq hy]
      exact mo
    exact aE3 _ (by simp) _ (agZ h0 x0.val x0.property)
  have yP := (lVZ U e hcompact hconnected 0 h0
    (G0.metric (origin + 0 / 1)) (G0.connection (origin + 0 / 1))
    (fun x v w => ((yA 0 h0 x).1 v w).symm) x0).mpr aar
  have evD : ∀ x : U, ∀ v w : Qf (𝓡 3) x,
      aO.afl (G0.metric origin) x v w →
        0 < (G0.connection origin).oH x v w := by
    exact (congrArg (fun t => ∀ x : U, ∀ v w : Qf (𝓡 3) x,
      aO.afl (G0.metric t) x v w →
        0 < (G0.connection t).oH x v w)
      (show origin + 0 / 1 = origin by simp)).mp yP
  obtain ⟨a, ha, aKe, aw7, aeP, ece⟩ :=
    xoc (by linarith : origin + b < origin) G0 evD
  have hI : Icc a origin ⊆ Icc (origin + b) origin := Icc_subset_Icc ha.1 le_rfl
  let G : bY 3 U (Icc a origin) := {
    metric := G0.metric
    connection := G0.connection
    interval := ordConnected_Icc
    nontrivial := ⟨a, ⟨le_rfl, ha.2.le⟩, origin, ⟨ha.2.le, le_rfl⟩, ha.2.ne⟩
    smooth := G0.smooth.mono (prod_mono hI Subset.rfl)
    equation := fun t ht x v w => (G0.equation t (hI ht) x v w).mono hI }
  have u7 : Icc (a - origin) 0 ⊆ Icc b 0 :=
    Icc_subset_Icc (by linarith [ha.1]) le_rfl
  let d := e.restrict u7 ordConnected_Icc (Subset.refl (U : Set (F.slice origin).carrier))
  refine ⟨a, ha, G, d, ?_, ?_, ?_, aKe, aw7, ?_, ?_⟩
  · intro s hs hse x
    rfl
  · intro h x hx
    exact agZ (u7 h) x hx
  · intro s hs x
    exact yA s (u7 hs) x
  · intro s hs hse x hpos
    have ht : origin + s / 1 ∈ Ico (origin + b) a := by
      simp only [div_one]
      constructor <;> linarith [hs.1, hs.2]
    apply aeP _ ht
    exact (lVZ U e hcompact hconnected s hse
      (G0.metric (origin + s / 1)) (G0.connection (origin + s / 1))
      (fun y v w => ((yA s hse y).1 v w).symm) x).mpr hpos
  · rcases ece with heq | hnot
    · exact Or.inl heq
    · right
      intro x hpos
      have hs : a - origin ∈ Icc (a - origin) 0 := ⟨le_rfl, sub_nonpos.mpr ha.2.le⟩
      have hp := (lVZ U e hcompact hconnected (a - origin)
        (u7 hs) (G0.metric (origin + (a - origin) / 1))
        (G0.connection (origin + (a - origin) / 1))
        (fun y v w => ((yA (a - origin) (u7 hs) y).1 v w).symm) x).mpr hpos
      apply hnot
      exact (congrArg (fun t => ∀ y : U, ∀ v w : Qf (𝓡 3) y,
        aO.afl (G0.metric t) y v w →
          0 < (G0.connection t).oH y v w)
        (show origin + (a - origin) / 1 = a by simp)).mp hp
end PoincareMT.aKp
end
