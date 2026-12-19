/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PoincareCore.Part371
import PoincareCore.Part372
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContDiffOn
local notation:max "Qg" => ContDiffAt
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => OpenPartialHomeomorph
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => ContDiff
local notation:max "Qm" => DifferentiableAt
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => IsCompact
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => TangentBundle
local notation:max "Qr" => Continuous
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => ConnectedSpace
local notation:max "Qu" => NormedSpace
local notation:max "Qv" => TendstoUniformlyOn
local notation:max "Qw" => BorelSpace
local notation:max "Qx" => HasFDerivAt
local notation:max "Qy" => LipschitzOnWith
local notation:max "Qz" => PartialDiffeomorph
local notation:max "Ja" => ContMDiffAt
local notation:max "Jb" => HasCompactSupport
local notation:max "Jc" => HasDerivWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
open amO atB
theorem laF {n : ℕ} {H : ℂ → Qa ℝ (Fin n)}
    {R d : ℝ} (hd : 0 < d) (hdR : d ≤ R)
    (hH : Qf ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) :
    aEQ H d z = aEQ H R z := by
  have hsub := inter_subset_inter (closedBall_subset_closedBall (x := (0 : ℂ)) hdR)
    (Subset.rfl (s := {z : ℂ | 0 ≤ z.im}))
  have hder := fderivWithin_subset hsub ((bsY hd).2.2.1 _ hz)
    ((hH _ (hsub hz)).differentiableWithinAt one_ne_zero)
  simp only [aEQ, hder]
theorem uvy {n : ℕ}
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))} (D : aO g)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {R d : ℝ} (hd : 0 < d) (hdR : d < R)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (abP : ∀ z ∈ closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0)
    (hzero : ∀ z ∈ closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im},
      fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im}) z ≠ 0)
    (hgi : ContDiffOn ℝ 1 (amD H) (ball (0 : ℂ) d ∩ {z | 0 < z.im}))
    (hg1 : MemLp (fun z => fderiv ℝ (amD H) z 1)
      2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})))
    (hgI : MemLp (fun z => fderiv ℝ (amD H) z I)
      2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})))
    {C : ℝ} (hC : 0 ≤ C)
    (aru : ∀ z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
      ∀ w ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
        ‖aEQ H R z - aEQ H R w‖ ≤ C * Real.sqrt ‖z - w‖) :
    let K := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
    let W := ball (0 : ℂ) d ∩ {z | 0 < z.im}
    let F := fun z => bdK (g.jd (H z))
      (aEQ H R z)
    ContinuousOn F K ∧ ContDiffOn ℝ 1 F W ∧
      (∀ z ∈ K, g.inner (H z) (F z).1 (F z).1 = 1 ∧
        g.inner (H z) (F z).1 (F z).2 = 0 ∧ g.inner (H z) (F z).2 (F z).2 = 1) ∧
      MemLp (fun z => fderiv ℝ F z 1) 2 (volume.restrict W) ∧
      MemLp (fun z => fderiv ℝ F z I) 2 (volume.restrict W) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ w ∈ K,
        ‖F z - F w‖ ≤ B * Real.sqrt ‖z - w‖ := by
  let KR := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  let K := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) d ∩ {z | 0 < z.im}
  let Q := aEQ H R
  have hsub : K ⊆ KR := inter_subset_inter (closedBall_subset_closedBall hdR.le) Subset.rfl
  have hW : IsOpen W := (bsY hd).1
  have hUD : UniqueDiffOn ℝ K := (bsY hd).2.2.1
  have hder (z : ℂ) (hz : z ∈ K) : fderivWithin ℝ H K z = fderivWithin ℝ H KR z :=
    fderivWithin_subset hsub (hUD z hz) ((hH z (hsub hz)).differentiableWithinAt one_ne_zero)
  have xg (z : ℂ) (hz : z ∈ K) : aEQ H d z = z ^ (0 : ℕ) • Q z := by
    simpa only [pow_zero, one_smul] using laF hd hdR.le hH hz
  have aoW (z : ℂ) (hz : z ∈ W) : Q z = amD H z :=
    (fdD D H ⟨ball_subset_ball hdR.le hz.1, hz.2⟩).1
  have fH9 (z : ℂ) (hz : z ∈ W) : fderiv ℝ Q z = fderiv ℝ (amD H) z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hW.mem_nhds hz] with w hw
    exact aoW w hw
  have hmem (v : ℂ)
      (hv : MemLp (fun z => fderiv ℝ (amD H) z v) 2 (volume.restrict W)) :
      MemLp (fun z => fderiv ℝ Q z v) 2 (volume.restrict W) := by
    apply (memLp_congr_ae ?_).mp hv
    filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
    rw [fH9 z hz]
  apply omt g hd 0 (hH.mono hsub)
    ((olw D (hd.trans hdR) hH).1.mono hsub)
    (hgi.congr aoW) (fun z hz hq => hzero z (hsub hz)
      ((jrY H R z).mp hq)) xg
  · intro z hz
    dsimp only
    rw [hder z hz]
    exact abP z (hsub hz)
  · exact hmem 1 hg1
  · exact hmem I hgI
  · exact hC
  · exact aru
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open scoped Topology ContDiff
namespace PoincareMT
private theorem utl
    {E : Type*} [Qj E] [Qu ℝ E] [CompleteSpace E]
    {f : E → E} {s : Set E} (hs : IsOpen s) (hf : Qf ℝ ∞ f s)
    {x : E} (hx : x ∈ s) (B : E ≃L[ℝ] E)
    (hd : Qx f (B : E →L[ℝ] E) x) :
    ∃ H : Qi E E, H.source ⊆ s ∧ x ∈ H.source ∧
      (H : E → E) = f ∧ Qf ℝ ∞ H H.source ∧
      Qf ℝ ∞ H.symm H.target := by
  have hfx := hf.contDiffAt (hs.mem_nhds hx)
  let H0 := hfx.toOpenPartialHomeomorph f hd (by simp)
  have hxH : x ∈ H0.source := hfx.mem_toOpenPartialHomeomorph_source hd (by simp)
  let t : Set E := (s ∩ H0.source) ∩ (fderiv ℝ f) ⁻¹' {L : E →L[ℝ] E | IsUnit L}
  have ht : IsOpen t := by
    apply ContinuousOn.isOpen_inter_preimage
    · exact (hf.continuousOn_fderiv_of_isOpen hs (by exact_mod_cast le_top)).mono
        inter_subset_left
    · exact hs.inter H0.open_source
    · exact Units.isOpen
  have hxt : x ∈ t := by
    refine ⟨⟨hx, hxH⟩, ?_⟩
    change IsUnit (fderiv ℝ f x)
    rw [hd.fderiv]
    exact ⟨B.toUnit, rfl⟩
  let H := H0.restrOpen t ht
  refine ⟨H, fun y hy => hy.2.1.1, ⟨hxH, hxt⟩, rfl,
    hf.mono (fun y hy => hy.2.1.1), ?_⟩
  intro y hy
  have hys := H.map_target hy
  have hyf : H.symm y ∈ s := hys.2.1.1
  have hyu : IsUnit (fderiv ℝ f (H.symm y)) := hys.2.2
  have hd' : Qx f
      (ContinuousLinearEquiv.ofUnit hyu.unit : E →L[ℝ] E) (H.symm y) := by
    convert ((hf.contDiffAt (hs.mem_nhds hyf)).differentiableAt (by simp)).hasFDerivAt
      using 1
    exact ContinuousLinearMap.ext fun z => by
      simp [ContinuousLinearEquiv.ofUnit, IsUnit.unit_spec]
  exact (H.contDiffAt_symm hy hd' (hf.contDiffAt (hs.mem_nhds hyf))).contDiffWithinAt
theorem utn {n : ℕ}
    {c : ℝ → Qa ℝ (Fin (n + 1))} {I : Set ℝ}
    (hI : IsOpen I) (h0 : 0 ∈ I) (hc : Qf ℝ ∞ c I)
    {U : Set (Qa ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (G : Qa ℝ (Fin (n + 1)) →
      Qa ℝ (Fin (n + 1)) →L[ℝ]
        Qa ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (hG : Qf ℝ ∞ G U) (hcU : MapsTo c I U)
    (hpos : ∀ t ∈ I, 0 < G (c t) (deriv c t) (deriv c t)) :
    ∃ H : Qi (Qa ℝ (Fin (n + 1)))
        (Qa ℝ (Fin (n + 1))),
      0 ∈ H.source ∧ H.target ⊆ U ∧ H 0 = c 0 ∧
      Qf ℝ ∞ H H.source ∧ Qf ℝ ∞ H.symm H.target ∧
      (∀ t : ℝ, H (EuclideanSpace.single 0 t) = c t) ∧
      (∀ t ∈ I, fderiv ℝ H (EuclideanSpace.single 0 t)
        (EuclideanSpace.single 0 1) = deriv c t) ∧
      (∀ t ∈ I, ∀ z : Qa ℝ (Fin (n + 1)), z 0 = 0 →
        G (c t) (deriv c t) (fderiv ℝ H (EuclideanSpace.single 0 t) z) = 0) ∧
      ∀ t : ℝ, EuclideanSpace.single 0 t ∈ H.source →
        H.symm (c t) = EuclideanSpace.single 0 t := by
  let E := Qa ℝ (Fin (n + 1))
  obtain ⟨F, B, hF, hd, mJ, azZ, hnormal⟩ :=
    usg hI h0 hc G hG hcU hpos
  let V : Set E := {z : E | z 0 ∈ I}
  have hV : IsOpen V := hI.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
  let S := V ∩ F ⁻¹' U
  have hS : IsOpen S := hF.continuousOn.isOpen_inter_preimage hV hU
  have hF0 : F 0 = c 0 := by
    have hz : (EuclideanSpace.single 0 0 : E) = 0 := by ext i; simp
    simpa only [hz] using mJ 0
  have h0S : (0 : E) ∈ S := ⟨h0, by simpa only [mem_preimage, hF0] using hcU h0⟩
  obtain ⟨H, hHS, hH0, hHF, hHs, uto⟩ :=
    utl hS (hF.mono inter_subset_left) h0S B hd
  refine ⟨H, hH0, ?_, ?_, hHs, uto, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hh := (hHS (H.map_target hy)).2
    change F (H.symm y) ∈ U at hh
    rwa [← hHF, H.right_inv hy] at hh
  · rw [hHF, hF0]
  · simpa only [hHF] using mJ
  · simpa only [hHF] using azZ
  · simpa only [hHF] using hnormal
  · intro t ht
    rw [← mJ t, ← hHF]
    exact H.left_inv ht
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology
namespace PoincareMT
local notation "P" => c9
local notation "aP" => g8 c9 0
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
def cfQ (R : ℝ) (N : ℕ) (p : aW) : ℝ :=
  bWA 0 R N p + bWA aP R N p
theorem ozC (R : ℝ) (N : ℕ) :
    Ql ℝ ∞ (cfQ R N) :=
  (feE 0 R N).add
    (feE aP R N)
private theorem fKx (t x : ℝ) :
    ‖g8 t 0 - g8 x 0‖ = |t - x| := by
  have heq : g8 t 0 - g8 x 0 =
      EuclideanSpace.single (0 : Fin 2) (t - x) := by
    ext i
    fin_cases i <;> simp [g8]
  rw [heq]
  simpa only [Real.norm_eq_abs] using PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) 0 (t - x)
private theorem k9J : g8 0 0 = (0 : aW) := by
  ext i
  fin_cases i <;> simp [g8]
private theorem guJ {a p : aW} {R : ℝ}
    (hR : 0 < R) (N : ℕ) (i : Fin 2) (hp : R ≤ |p i - a i|) :
    bWA a R N p = 0 := by
  apply fKy hR N
  exact hp.trans (by simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (p - a) i)
theorem urX (R : ℝ) (N : ℕ) (p : aW) :
    0 ≤ cfQ R N p := add_nonneg
  (k9K 0 R N p) (k9K aP R N p)
theorem urY {R : ℝ} (hR : 0 < R) (hRP : 2 * R < P)
    {N : ℕ} (hN : 0 < N) (p : aW) : cfQ R N p ≤ 1 := by
  have hP : 0 < P := by unfold c9; positivity
  have hnorm : ‖aP‖ = P := by
    simpa only [k9J, sub_zero, sub_zero, abs_of_pos hP] using
      fKx P 0
  have hd : R ≤ ‖p - 0‖ ∨ R ≤ ‖p - aP‖ := by
    by_contra h
    push Not at h
    have hh : ‖aP‖ ≤ ‖p - 0‖ + ‖p - aP‖ := by
      simpa only [add_sub_cancel, sub_zero, norm_sub_rev] using norm_add_le p (aP - p)
    linarith
  rcases hd with hd | hd
  · simp only [cfQ, fKy hR N hd, zero_add]
    exact k9L aP R hN p
  · simp only [cfQ, fKy hR N hd, add_zero]
    exact k9L 0 R hN p
theorem urZ {R : ℝ} (hR : 0 < R) (hRP : 2 * R < P)
    {N : ℕ} (hN : 0 < N) :
    let q := fun t => cfQ R N (g8 t 0)
    let d := bAg R N / 2
    q 0 = 1 ∧ q P = 1 ∧ q (P / 2) = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) d, q t = 1) ∧
      (∀ t ∈ Icc (P - d) P, q t = 1) ∧
      AntitoneOn q (Icc (0 : ℝ) (P / 2)) ∧ MonotoneOn q (Icc (P / 2) P) := by
  let U := bWA 0 R N
  let W := bWA aP R N
  have jvH : bAg R N ≤ R := by
    simpa only [bAg, pow_zero, div_one] using
      jvI hR (Nat.zero_le N)
  have aTp (t : ℝ) (ht : t ≤ P / 2) : W (g8 t 0) = 0 := by
    apply guJ hR N 0
    simp only [g8, Matrix.cons_val_zero]
    rw [abs_of_nonpos (by linarith : t - P ≤ 0)]
    linarith
  have aO7 (t : ℝ) (ht : P / 2 ≤ t) : U (g8 t 0) = 0 := by
    apply guJ hR N 0
    simp only [g8, Matrix.cons_val_zero, PiLp.zero_apply, sub_zero]
    rw [abs_of_nonneg (by linarith : 0 ≤ t)]
    linarith
  have dlH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (bAg R N / 2)) :
      cfQ R N (g8 t 0) = 1 := by
    have hU : U (g8 t 0) = 1 := by
      apply k9M hR hN
      rw [← k9J, fKx, sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    change U _ + W _ = 1
    rw [hU, aTp t (by linarith [ht.2])]
    norm_num
  have ozD (t : ℝ) (ht : t ∈ Icc (P - bAg R N / 2) P) :
      cfQ R N (g8 t 0) = 1 := by
    have hW : W (g8 t 0) = 1 := by
      apply k9M hR hN
      rw [fKx, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1]
    change U _ + W _ = 1
    rw [hW, aO7 t (by linarith [ht.1])]
    norm_num
  refine ⟨dlH 0 ⟨le_rfl, (half_pos (dmF hR N)).le⟩,
    ozD P ⟨by linarith [dmF hR N], le_rfl⟩,
    ?_, dlH, ozD, ?_, ?_⟩
  · change U _ + W _ = 0
    rw [aO7 _ le_rfl, aTp _ le_rfl, add_zero]
  · intro s hs t ht hst
    change U _ + W _ ≤ U _ + W _
    rw [aTp s hs.2, aTp t ht.2, add_zero, add_zero]
    apply jvJ hR N
    rw [← k9J, fKx, fKx,
      sub_zero, sub_zero, abs_of_nonneg hs.1, abs_of_nonneg ht.1]
    exact hst
  · intro s hs t ht hst
    change U _ + W _ ≤ U _ + W _
    rw [aO7 s hs.1, aO7 t ht.1, zero_add, zero_add]
    apply jvJ hR N
    rw [fKx, fKx,
      abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith
theorem ozE {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (N : ℕ) (t : ℝ) : cfQ R N (g8 t 1) = 0 := by
  have h0 := guJ (a := (0 : aW)) (p := g8 t 1)
    hR N 1 (by simpa [g8] using hR1.le)
  have h1 := guJ (a := aP) (p := g8 t 1)
    hR N 1 (by simpa [g8] using hR1.le)
  simp only [cfQ, h0, h1, add_zero]
theorem ur0 {R : ℝ} (hR : 0 < R) (hR1 : R < 1)
    (N : ℕ) (t : ℝ) : fderiv ℝ (cfQ R N) (g8 t 1) = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Filter.Eventually.of_forall (fun p => by
    rw [ozE hR hR1]
    exact urX R N p)
theorem ur1 {R : ℝ} (hR : 0 < R) (hRP : R < P)
    (N : ℕ) (s : ℝ) :
    fderiv ℝ (cfQ R N) (g8 P s) e1 =
      fderiv ℝ (cfQ R N) (g8 0 s) e1 := by
  have heq : (fun t => cfQ R N (g8 P t)) =
      (fun t => cfQ R N (g8 0 t)) := by
    funext t
    have h0 := guJ (a := (0 : aW)) (p := g8 P t)
      hR N 0 (by simpa [g8, abs_of_pos (hR.trans hRP)] using hRP.le)
    have h1 := guJ (a := aP) (p := g8 0 t)
      hR N 0 (by simpa [g8, abs_of_pos (hR.trans hRP)] using hRP.le)
    simp only [cfQ, h0, h1, zero_add, add_zero]
    have he : g8 P t - aP = g8 0 t := by
      ext i
      fin_cases i <;> simp [g8]
    simp only [bWA, bg6, he, sub_zero]
  have hd (x t : ℝ) : Qs (fun t => cfQ R N (g8 x t))
      (fderiv ℝ (cfQ R N) (g8 x t) e1) t := by
    have hp : (fun t : ℝ => g8 x t) = (fun t : ℝ => x • e0 + t • e1) := by
      ext t i
      fin_cases i <;> simp [g8]
    have hpd : Qs (fun t : ℝ => g8 x t) e1 t := by
      rw [hp]
      simpa using ((hasDerivAt_id t).smul_const e1).const_add (x • e0)
    exact ((ozC R N).differentiable
      (by simp) _).hasFDerivAt.comp_hasDerivAt t hpd
  exact (hd P s).deriv.symm.trans ((congrArg (fun f : ℝ → ℝ => deriv f s) heq).trans (hd 0 s).deriv)
theorem ur2 {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 0 < N) (i : Fin 2) :
    (∫ p in interior pJ, (fderiv ℝ (cfQ R N) p
      (EuclideanSpace.single i 1)) ^ 2) ≤
      4 * (∫ p, (fderiv ℝ (bg6 0 1) p
        (EuclideanSpace.single i 1)) ^ 2) / N := by
  let U := bWA 0 R N
  let W := bWA aP R N
  let dU := fun p => fderiv ℝ U p (EuclideanSpace.single i 1)
  let dW := fun p => fderiv ℝ W p (EuclideanSpace.single i 1)
  have hi (a : aW) : Integrable (fun p =>
      (fderiv ℝ (bWA a R N) p (EuclideanSpace.single i 1)) ^ 2) := by
    have hc : Qr (fun p => fderiv ℝ (bWA a R N) p
        (EuclideanSpace.single i 1)) :=
      ((feE a R N).continuous_fderiv
        (by simp)).clm_apply continuous_const
    have hs : Jb (bWA a R N) := by
      apply HasCompactSupport.intro (isCompact_closedBall a R)
      intro p hp
      apply fKy hR N
      exact le_of_lt (by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hp)
    apply (hc.pow 2).integrable_of_hasCompactSupport
    simpa only [pow_two] using (hs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_right
      (f' := fun p => fderiv ℝ (bWA a R N) p (EuclideanSpace.single i 1))
  have hd (p : aW) : fderiv ℝ (cfQ R N) p (EuclideanSpace.single i 1) =
      dU p + dW p := by
    rw [show cfQ R N = U + W from rfl,
      fderiv_add ((feE 0 R N).differentiable (by simp) p)
        ((feE aP R N).differentiable (by simp) p)]
    rfl
  have hpair : Integrable (fun p => (dU p + dW p) ^ 2) :=
    ((memLp_two_iff_integrable_sq
      (((feE 0 R N).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).mpr (hi 0) |>.add
      ((memLp_two_iff_integrable_sq
      (((feE aP R N).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).mpr (hi aP))).integrable_sq
  simp_rw [hd]
  calc
    _ ≤ ∫ p, (dU p + dW p) ^ 2 :=
      setIntegral_le_integral hpair (Eventually.of_forall (fun _ => sq_nonneg _))
    _ ≤ ∫ p, 2 * (dU p ^ 2 + dW p ^ 2) := by
      apply integral_mono hpair (((hi 0).add (hi aP)).const_mul 2)
      intro p
      change (dU p + dW p) ^ 2 ≤ 2 * (dU p ^ 2 + dW p ^ 2)
      nlinarith [sq_nonneg (dU p - dW p)]
    _ = _ := by
      rw [integral_const_mul, integral_add (hi 0) (hi aP)]
      rw [k9N 0 hR hN i,
        k9N aP hR hN i]
      ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem uqt {n m : ℕ} {M : Type*}
    [Qb M] [Qc (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M]
    (e : M → Qa ℝ (Fin m))
    (he : Qn (𝓡 (n + 1)) (𝓡 m) ∞ e) (hemb : Topology.IsEmbedding e)
    (yA : q6.aKE (n := n + 1) e)
    (C : ℝ → M) (hC : Qn (𝓘(ℝ, ℝ)) (𝓡 (n + 1)) 1 C)
    (l7 : jV (n := n + 1) C 0 ≠ 0)
    {O : Set M} (hO : IsOpen O) (hCO : C 0 ∈ O) :
    ∃ (H : Qa ℝ (Fin m) → Qa ℝ (Fin (n + 1)))
      (A : EuclideanSpace ℝ (Fin (n + 1)) → M) (L : NNReal) (rho delta eta K : ℝ),
      0 < rho ∧ 0 < delta ∧ 0 < eta ∧ eta ≤ rho / 4 ∧ 0 < K ∧
      H (e (C 0)) = 0 ∧ A 0 = C 0 ∧
      Ql ℝ 1 H ∧ LipschitzWith L H ∧ (∀ y, ‖fderiv ℝ H y‖ ≤ K) ∧
      Qd (𝓡 (n + 1)) (𝓡 (n + 1)) 1 A (ball 0 (2 * rho)) ∧
      MapsTo A (ball 0 (2 * rho)) O ∧
      (∀ y ∈ closedBall 0 rho, ‖fderiv ℝ (e ∘ A) y‖ ≤ K) ∧
      (∀ q : M, dist (e q) (e (C 0)) < delta →
        ‖H (e q)‖ < rho / 4 ∧ A (H (e q)) = q) ∧
      ∀ t ∈ Ioo (-eta) eta,
        H (e (C t)) = EuclideanSpace.single 0 t ∧
        A (EuclideanSpace.single 0 t) = C t := by
  let E := Qa ℝ (Fin (n + 1))
  obtain ⟨T, P, hP0, hP, czK⟩ := umU yA (C 0)
  let c := fun t : ℝ => T (e (C t) - e (C 0))
  have hc : Ql ℝ 1 c :=
    T.contDiff.comp (((he.of_le (by simp)).comp hC).contDiff.sub contDiff_const)
  have hc0 : c 0 = 0 := by simp [c]
  have hPC : (P ∘ c) =ᶠ[𝓝 0] C := hC.continuous.continuousAt.eventually czK
  have hcne : deriv c 0 ≠ 0 := by
    intro hz
    apply l7
    have hPc : Ja (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ P (c 0) := hc0.symm ▸ hP
    have h := congrArg (fun D : ℝ →L[ℝ] E => D 1)
      (mfderiv_comp 0 (hPc.mdifferentiableAt (by simp))
        (hc.contMDiff.contMDiffAt.mdifferentiableAt (by simp)))
    rw [hPC.mfderiv_eq, mfderiv_eq_fderiv] at h
    change jV C 0 = mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) P (c 0)
      (fderiv ℝ c 0 1) at h
    rwa [fderiv_apply_one_eq_deriv, hz, map_zero] at h
  obtain ⟨J, hJ0, -, bCu, hJ, hJi, mJ⟩ :=
    ur3 hc hcne isOpen_univ (mem_univ _)
  have hJz : J 0 = 0 := bCu.trans hc0
  have hJt : (0 : E) ∈ J.target := hJz ▸ J.map_source hJ0
  have k7l : J.symm 0 = 0 := by simpa only [hJz] using J.left_inv hJ0
  let coordinate := fun y => J.symm (T (y - e (C 0)))
  have jU : Qg ℝ 1 coordinate (e (C 0)) := by
    have k7m : Qg ℝ 1 J.symm (T (e (C 0) - e (C 0))) := by
      simpa only [sub_self, map_zero] using hJi.contDiffAt (J.open_target.mem_nhds hJt)
    have hshift : Qg ℝ 1 (fun y => T (y - e (C 0))) (e (C 0)) :=
      T.contDiff.contDiffAt.comp (e (C 0)) (contDiffAt_id.sub contDiffAt_const)
    exact k7m.comp (e (C 0)) hshift
  obtain ⟨H, L, hH, hHD, aYL⟩ := aLT.h5r jU
  have zO : LipschitzWith L H := lipschitzWith_of_nnnorm_fderiv_le
    (hH.differentiable one_ne_zero) (fun y => by exact_mod_cast hHD y)
  have hH0 : H (e (C 0)) = 0 := by
    rw [aYL.self_of_nhds]
    simpa only [coordinate, sub_self, map_zero] using k7l
  let A := P ∘ J
  have hA0 : A 0 = C 0 := by simp only [A, Function.comp_apply, hJz, hP0]
  have hA : Ja (𝓡 (n + 1)) (𝓡 (n + 1)) 1 A 0 := by
    have hPJ : Ja (𝓡 (n + 1)) (𝓡 (n + 1)) 1 P (J 0) :=
      hJz.symm ▸ hP.of_le (by simp)
    exact hPJ.comp 0 (hJ.contDiffAt (J.open_source.mem_nhds hJ0)).contMDiffAt
  obtain ⟨W, hW, hAW⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hA
  have heA : Qg ℝ 1 (e ∘ A) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((he.of_le (by simp)).contMDiffAt.comp 0 hA)
  let K0 := ‖fderiv ℝ (e ∘ A) 0‖ + 1
  have hK0 : 0 < K0 := by dsimp only [K0]; positivity
  have hKn : ∀ᶠ y in 𝓝 (0 : E), ‖fderiv ℝ (e ∘ A) y‖ < K0 :=
    (heA.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
      (Iio_mem_nhds (by dsimp only [K0]; linarith))
  have hAO : A ⁻¹' O ∈ 𝓝 (0 : E) :=
    hA.continuousAt.preimage_mem_nhds (hO.mem_nhds (hA0.symm ▸ hCO))
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hW hKn) hAO)
  let rho := r / 3
  have jD : 0 < rho := by dsimp only [rho]; positivity
  have hball : ball (0 : E) (2 * rho) ⊆ ball 0 r :=
    ball_subset_ball (by dsimp only [rho]; linarith)
  have hclosed : closedBall (0 : E) rho ⊆ ball 0 r :=
    closedBall_subset_ball (by dsimp only [rho]; linarith)
  have h6d : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) 1 A (ball 0 (2 * rho)) :=
    hAW.mono (fun y hy => (hrW (hball hy)).1.1)
  have dyK : Qr (fun q : M => T (e q - e (C 0))) :=
    T.continuous.comp (he.continuous.sub continuous_const)
  have d6o : ∀ᶠ q in 𝓝 (C 0), T (e q - e (C 0)) ∈ J.target := by
    apply dyK.continuousAt.preimage_mem_nhds
    simpa only [sub_self, map_zero] using J.open_target.mem_nhds hJt
  have yQ : ∀ᶠ q in 𝓝 (C 0), A (H (e q)) = q := by
    filter_upwards [he.continuous.continuousAt.eventually aYL, czK, d6o]
      with q hh hq hqJ
    rw [hh]
    change P (J (J.symm (T (e q - e (C 0))))) = q
    rw [J.right_inv hqJ, hq]
  have dx4 : ∀ᶠ y in 𝓝 (e (C 0)), ∀ q : M, e q = y → A (H (e q)) = q := by
    rw [hemb.isInducing.nhds_eq_comap (C 0), Filter.eventually_comap] at yQ
    exact yQ
  have cQ : ∀ᶠ y in 𝓝 (e (C 0)), ‖H y‖ < rho / 4 := by
    have hzero : ‖H (e (C 0))‖ < rho / 4 := by rw [hH0, norm_zero]; positivity
    exact hH.continuous.continuousAt.norm.eventually (Iio_mem_nhds hzero)
  obtain ⟨delta, hdelta, hcap⟩ := Metric.mem_nhds_iff.mp (dx4.and cQ)
  have h6P : ∀ᶠ t in 𝓝 (0 : ℝ), (EuclideanSpace.single 0 t : E) ∈ J.source := by
    have w8 : Qr (fun t : ℝ => (EuclideanSpace.single 0 t : E)) := by
      have af9 (t : ℝ) : (EuclideanSpace.single 0 t : E) =
          t • EuclideanSpace.single 0 1 := by
        ext j
        by_cases hj : j = 0 <;> simp [hj]
      exact (continuous_id.smul continuous_const).congr fun t => (af9 t).symm
    apply w8.continuousAt.preimage_mem_nhds
    have hzero : (EuclideanSpace.single 0 0 : E) = 0 := by ext j; simp
    simpa only [hzero] using J.open_source.mem_nhds hJ0
  have htarget : ∀ᶠ t in 𝓝 (0 : ℝ),
      H (e (C t)) = EuclideanSpace.single 0 t ∧ A (EuclideanSpace.single 0 t) = C t := by
    filter_upwards [h6P, (he.continuous.comp hC.continuous).continuousAt.eventually
      aYL, hPC] with t ht hHt hPt
    dsimp only [Function.comp_apply] at hHt
    refine ⟨?_, ?_⟩
    · rw [hHt]
      change J.symm (c t) = EuclideanSpace.single 0 t
      rw [← mJ t, J.left_inv ht]
    · change P (J (EuclideanSpace.single 0 t)) = C t
      rw [mJ t]
      exact hPt
  obtain ⟨adu, aqQ, jh⟩ := Metric.mem_nhds_iff.mp htarget
  let eta := min adu (rho / 4)
  let K := (L : ℝ) + K0 + 1
  refine ⟨H, A, L, rho, delta, eta, K, jD, hdelta,
    lt_min aqQ (by positivity), min_le_right _ _, by dsimp only [K]; positivity,
    hH0, hA0, hH, zO, ?_, h6d, ?_, ?_, ?_, ?_⟩
  · intro y
    exact (hHD y).trans (by dsimp only [K]; linarith)
  · intro y hy
    exact (hrW (hball hy)).2
  · intro y hy
    exact (hrW (hclosed hy)).1.2.le.trans (by dsimp only [K]; linarith [L.coe_nonneg])
  · intro q hq
    have hh := hcap (show e q ∈ ball (e (C 0)) delta from hq)
    exact ⟨hh.2, hh.1 q rfl⟩
  · intro t ht
    apply jh
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans_le (min_le_left _ _)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem ueE {n m : ℕ} {M : Type*}
    [Qb M] [Qc (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M]
    (e : M → Qa ℝ (Fin m))
    (he : Qn (𝓡 (n + 1)) (𝓡 m) ∞ e) (hemb : Topology.IsEmbedding e)
    (yA : q6.aKE (n := n + 1) e)
    (C : ℝ → M) (hC : Qn (𝓘(ℝ, ℝ)) (𝓡 (n + 1)) 2 C)
    (l7 : jV (n := n + 1) C 0 ≠ 0)
    {O : Set M} (hO : IsOpen O) (hCO : C 0 ∈ O) :
    ∃ (H : Qa ℝ (Fin m) → Qa ℝ (Fin (n + 1)))
      (A : EuclideanSpace ℝ (Fin (n + 1)) → M) (L : NNReal) (rho delta eta K : ℝ),
      0 < rho ∧ 0 < delta ∧ 0 < eta ∧ eta ≤ rho / 4 ∧ 0 < K ∧
      H (e (C 0)) = 0 ∧ A 0 = C 0 ∧
      Ql ℝ 2 H ∧ LipschitzWith L H ∧
      (∀ y, ‖fderiv ℝ H y‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ H) y‖ ≤ K) ∧
      Qd (𝓡 (n + 1)) (𝓡 (n + 1)) 2 A (ball 0 (2 * rho)) ∧
      MapsTo A (ball 0 (2 * rho)) O ∧
      (∀ y ∈ ball 0 (2 * rho), H (e (A y)) = y) ∧
      (∀ y ∈ closedBall 0 rho, ‖fderiv ℝ (e ∘ A) y‖ ≤ K) ∧
      (∀ q : M, dist (e q) (e (C 0)) < delta →
        ‖H (e q)‖ < rho / 4 ∧ A (H (e q)) = q) ∧
      ∀ t ∈ Ioo (-eta) eta,
        H (e (C t)) = EuclideanSpace.single 0 t ∧
        A (EuclideanSpace.single 0 t) = C t := by
  let E := Qa ℝ (Fin (n + 1))
  obtain ⟨T, P, hP0, hP, czK, ueW⟩ :=
    ueX yA (C 0)
  let c := fun t : ℝ => T (e (C t) - e (C 0))
  have hc : Ql ℝ 2 c :=
    T.contDiff.comp (((he.of_le (WithTop.coe_le_coe.mpr le_top)).comp hC).contDiff.sub
      contDiff_const)
  have hc0 : c 0 = 0 := by simp [c]
  have hPC : (P ∘ c) =ᶠ[𝓝 0] C := hC.continuous.continuousAt.eventually czK
  have hcne : deriv c 0 ≠ 0 := by
    intro hz
    apply l7
    have hPc : Ja (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ P (c 0) := hc0.symm ▸ hP
    have h := congrArg (fun D : ℝ →L[ℝ] E => D 1)
      (mfderiv_comp 0 (hPc.mdifferentiableAt (by simp))
        (hc.contMDiff.contMDiffAt.mdifferentiableAt (by norm_num)))
    rw [hPC.mfderiv_eq, mfderiv_eq_fderiv] at h
    change jV C 0 = mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) P (c 0)
      (fderiv ℝ c 0 1) at h
    rwa [fderiv_apply_one_eq_deriv, hz, map_zero] at h
  obtain ⟨J, hJ0, -, bCu, hJ, hJi, mJ⟩ :=
    ueQ hc hcne isOpen_univ (mem_univ _)
  have hJz : J 0 = 0 := bCu.trans hc0
  have hJt : (0 : E) ∈ J.target := hJz ▸ J.map_source hJ0
  have k7l : J.symm 0 = 0 := by simpa only [hJz] using J.left_inv hJ0
  let coordinate := fun y => J.symm (T (y - e (C 0)))
  have jU : Qg ℝ 2 coordinate (e (C 0)) := by
    have k7m : Qg ℝ 2 J.symm (T (e (C 0) - e (C 0))) := by
      simpa only [sub_self, map_zero] using hJi.contDiffAt (J.open_target.mem_nhds hJt)
    exact k7m.comp (e (C 0))
      (T.contDiff.contDiffAt.comp (e (C 0)) (contDiffAt_id.sub contDiffAt_const))
  obtain ⟨H, B, hB, hH, -, hHD, aYL⟩ := ueY jU
  let L : NNReal := ⟨B, hB.le⟩
  have zO : LipschitzWith L H := lipschitzWith_of_nnnorm_fderiv_le
    (hH.differentiable (by norm_num)) (fun y => by exact_mod_cast (hHD y).1)
  have hH0 : H (e (C 0)) = 0 := by
    rw [aYL.self_of_nhds]
    simpa only [coordinate, sub_self, map_zero] using k7l
  let A := P ∘ J
  have hA0 : A 0 = C 0 := by simp only [A, Function.comp_apply, hJz, hP0]
  have hA : Ja (𝓡 (n + 1)) (𝓡 (n + 1)) 2 A 0 := by
    have hPJ : Ja (𝓡 (n + 1)) (𝓡 (n + 1)) 2 P (J 0) :=
      hJz.symm ▸ hP.of_le (WithTop.coe_le_coe.mpr le_top)
    exact hPJ.comp 0 (hJ.contDiffAt (J.open_source.mem_nhds hJ0)).contMDiffAt
  obtain ⟨W, hW, hAW⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hA
  have heA : Qg ℝ 2 (e ∘ A) 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((he.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp 0 hA)
  have dli : Tendsto J (𝓝 (0 : E)) (𝓝 0) := by
    simpa only [ContinuousAt, hJz] using
      (hJ.contDiffAt (J.open_source.mem_nhds hJ0)).continuousAt
  have ueZ : Tendsto (e ∘ A) (𝓝 (0 : E)) (𝓝 (e (C 0))) := by
    simpa only [ContinuousAt, Function.comp_apply, hA0] using heA.continuousAt
  have kY8 : ∀ᶠ y in 𝓝 (0 : E), H (e (A y)) = y := by
    filter_upwards [ueZ.eventually aYL, dli.eventually ueW,
      J.open_source.mem_nhds hJ0] with y hy hPy hyJ
    dsimp only [Function.comp_apply] at hy
    rw [hy]
    change J.symm (T (e (P (J y)) - e (C 0))) = y
    rw [hPy, J.left_inv hyJ]
  let K0 := ‖fderiv ℝ (e ∘ A) 0‖ + 1
  have hK0 : 0 < K0 := by dsimp only [K0]; positivity
  have hKn : ∀ᶠ y in 𝓝 (0 : E), ‖fderiv ℝ (e ∘ A) y‖ < K0 :=
    (heA.fderiv_right (m := 1) (by norm_num)).continuousAt.norm.eventually
      (Iio_mem_nhds (by dsimp only [K0]; linarith))
  have hAO : A ⁻¹' O ∈ 𝓝 (0 : E) :=
    hA.continuousAt.preimage_mem_nhds (hO.mem_nhds (hA0.symm ▸ hCO))
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hW hKn) (inter_mem hAO kY8))
  let rho := r / 3
  have jD : 0 < rho := by dsimp only [rho]; positivity
  have hball : ball (0 : E) (2 * rho) ⊆ ball 0 r :=
    ball_subset_ball (by dsimp only [rho]; linarith)
  have hclosed : closedBall (0 : E) rho ⊆ ball 0 r :=
    closedBall_subset_ball (by dsimp only [rho]; linarith)
  have h6d : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) 2 A (ball 0 (2 * rho)) :=
    hAW.mono (fun y hy => (hrW (hball hy)).1.1)
  have dyK : Qr (fun q : M => T (e q - e (C 0))) :=
    T.continuous.comp (he.continuous.sub continuous_const)
  have d6o : ∀ᶠ q in 𝓝 (C 0), T (e q - e (C 0)) ∈ J.target := by
    apply dyK.continuousAt.preimage_mem_nhds
    simpa only [sub_self, map_zero] using J.open_target.mem_nhds hJt
  have yQ : ∀ᶠ q in 𝓝 (C 0), A (H (e q)) = q := by
    filter_upwards [he.continuous.continuousAt.eventually aYL, czK, d6o]
      with q hh hq hqJ
    rw [hh]
    change P (J (J.symm (T (e q - e (C 0))))) = q
    rw [J.right_inv hqJ, hq]
  have dx4 : ∀ᶠ y in 𝓝 (e (C 0)), ∀ q : M, e q = y → A (H (e q)) = q := by
    rw [hemb.isInducing.nhds_eq_comap (C 0), Filter.eventually_comap] at yQ
    exact yQ
  have cQ : ∀ᶠ y in 𝓝 (e (C 0)), ‖H y‖ < rho / 4 := by
    have hzero : ‖H (e (C 0))‖ < rho / 4 := by rw [hH0, norm_zero]; positivity
    exact hH.continuous.continuousAt.norm.eventually (Iio_mem_nhds hzero)
  obtain ⟨delta, hdelta, hcap⟩ := Metric.mem_nhds_iff.mp (dx4.and cQ)
  have h6P : ∀ᶠ t in 𝓝 (0 : ℝ), (EuclideanSpace.single 0 t : E) ∈ J.source := by
    have w8 : Qr (fun t : ℝ => (EuclideanSpace.single 0 t : E)) := by
      have af9 (t : ℝ) : (EuclideanSpace.single 0 t : E) =
          t • EuclideanSpace.single 0 1 := by
        ext j
        by_cases hj : j = 0 <;> simp [hj]
      exact (continuous_id.smul continuous_const).congr fun t => (af9 t).symm
    apply w8.continuousAt.preimage_mem_nhds
    have hzero : (EuclideanSpace.single 0 0 : E) = 0 := by ext j; simp
    simpa only [hzero] using J.open_source.mem_nhds hJ0
  have htarget : ∀ᶠ t in 𝓝 (0 : ℝ),
      H (e (C t)) = EuclideanSpace.single 0 t ∧ A (EuclideanSpace.single 0 t) = C t := by
    filter_upwards [h6P, (he.continuous.comp hC.continuous).continuousAt.eventually
      aYL, hPC] with t ht hHt hPt
    dsimp only [Function.comp_apply] at hHt
    refine ⟨?_, ?_⟩
    · rw [hHt]
      change J.symm (c t) = EuclideanSpace.single 0 t
      rw [← mJ t, J.left_inv ht]
    · change P (J (EuclideanSpace.single 0 t)) = C t
      rw [mJ t]
      exact hPt
  obtain ⟨adu, aqQ, jh⟩ := Metric.mem_nhds_iff.mp htarget
  let eta := min adu (rho / 4)
  let K := B + K0 + 1
  refine ⟨H, A, L, rho, delta, eta, K, jD, hdelta,
    lt_min aqQ (by positivity), min_le_right _ _, by dsimp only [K]; positivity,
    hH0, hA0, hH, zO, ?_, h6d, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have hBK : B ≤ K := by dsimp only [K]; linarith
    exact ⟨(hHD y).1.trans hBK, (hHD y).2.trans hBK⟩
  · intro y hy
    exact (hrW (hball hy)).2.1
  · intro y hy
    exact (hrW (hball hy)).2.2
  · intro y hy
    exact (hrW (hclosed hy)).1.2.le.trans (by dsimp only [K]; linarith)
  · intro q hq
    have hh := hcap (show e q ∈ ball (e (C 0)) delta from hq)
    exact ⟨hh.2, hh.1 q rfl⟩
  · intro t ht
    apply jh
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans_le (min_le_left _ _)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.M64
open Proofs.lT
local notation "S" => interior pJ
def d6C (x rho : ℝ) : Set aW :=
  Metric.closedBall (g8 x 0) rho ∩ {p | 0 < p 1}
theorem urT (x rho : ℝ) : MeasurableSet (d6C x rho) :=
  measurableSet_closedBall.inter (measurableSet_lt measurable_const (by fun_prop))
theorem urU (x : ℝ) {r R : ℝ} (h : r ≤ R) :
    d6C x r ⊆ d6C x R :=
  inter_subset_inter_left _ (Metric.closedBall_subset_closedBall h)
theorem urV (x rho : ℝ) :
    cQC x rho =
      d6C x rho \ d6C x (rho * Real.exp (-1)) := by
  ext p
  simp only [cQC, d6C, mem_inter_iff, Set.mem_sdiff]
  tauto
theorem urW
    (x : ℝ) {rho : ℝ} (jD : 0 ≤ rho) {F : aW → ℝ}
    (hF : IntegrableOn F (d6C x rho)) :
    (∫ p in cQC x rho, F p) =
      (∫ p in d6C x rho, F p) -
        ∫ p in d6C x (rho * Real.exp (-1)), F p := by
  rw [urV]
  apply setIntegral_sdiff (urT _ _) hF
  exact urU x (mul_le_of_le_one_right jD
    (Real.exp_le_one_iff.mpr (by norm_num)))
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Proofs.lT
theorem uqz
    {O : Set aW} (hO : IsOpen O)
    {u : aW → ℝ} {q : aW → aW}
    {Z : Fin 2 → aW → aW} {k : ℝ} (hk : k ≠ 0)
    (hu : Continuous u) (hq : Continuous q) (bVV : MemLp u 2 (volume.restrict O))
    (hZ : ∀ i, MemLp (Z i) 2 (volume.restrict O))
    (hw : ∀ i j, aaK i (fun p => Z i p j) (fun p => q p j) O)
    (zW : ∀ p, q p = lO (k * u p)) :
    let V := fun i p => k⁻¹ * M64.jvC (q p) (Z i p)
    (∀ i, MemLp (V i) 2 (volume.restrict O)) ∧
      (∀ i, aaK i (V i) u O) ∧
      ∀ i, ∀ᵐ p ∂volume.restrict O, ‖Z i p‖ ^ 2 = k ^ 2 * (V i p) ^ 2 := by
  let V := fun i p => k⁻¹ * M64.jvC (q p) (Z i p)
  have hnorm (p : aW) : ‖q p‖ = 1 := by rw [zW, amC]
  have hprod (i j l : Fin 2) : MemLp (fun p => q p j * Z i p l)
      2 (volume.restrict O) := by
    have hj : AEStronglyMeasurable (fun p => q p j) (volume.restrict O) :=
      ((EuclideanSpace.proj j).continuous.comp hq).aestronglyMeasurable
    apply ((hZ i).eval_piLp l).of_le_mul (c := 1)
      (hj.mul ((hZ i).eval_piLp l).aestronglyMeasurable)
    filter_upwards with p
    simp only [Pi.mul_apply]
    rw [norm_mul, one_mul]
    have hbound : ‖q p j‖ ≤ 1 := (PiLp.norm_apply_le (q p) j).trans_eq (hnorm p)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbound (norm_nonneg (Z i p l))
  have hV (i : Fin 2) : MemLp (V i) 2 (volume.restrict O) :=
    ((hprod i 0 1).sub (hprod i 1 0)).const_mul k⁻¹
  have aaj (i : Fin 2) : aaK i (V i) u O := by
    apply uqu hO bVV (hV i)
    intro a ha
    obtain ⟨r, hr, hrO, hlocal⟩ :=
      up0 hO hk hu hq hZ hw zW ha
    choose W hW hwW using hlocal.2
    have hsub : ball a r ⊆ O := ball_subset_closedBall.trans hrO
    have b9Z := uqm isOpen_ball hlocal.1 hW hwW q Z
      (fun j => (hZ j).mono_measure (Measure.restrict_mono hsub le_rfl))
      (fun j l => (hw j l).restrict isOpen_ball hsub) k (Eventually.of_forall zW)
    have hAE : W i =ᵐ[volume.restrict (ball a r)] V i := by
      filter_upwards [b9Z i] with p hp
      dsimp only [V]
      rw [hp, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    exact ⟨ball a r, isOpen_ball, mem_ball_self hr, hsub,
      bWv EventuallyEq.rfl hAE (hwW i)⟩
  exact ⟨hV, aaj, ozs hO bVV hV aaj q Z hZ hw k
    (Eventually.of_forall zW)⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric Topology
open scoped Topology Manifold
namespace PoincareMT.amP
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ufU
    (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qr B) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hcomp : ∀ (a : aW) (rho : ℝ), 0 < rho → closedBall a rho ⊆ S →
      ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        A.b5w B a (rho * Real.exp (-s)) ≤ C0 * A.czT a rho s) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (a : aW) (rho : ℝ), 0 < rho →
      closedBall a rho ⊆ S →
      A.b5w B a (rho * Real.exp (-1)) ≤ q * A.b5w B a rho := by
  let L := C0 * (4 * C)
  have hL : 0 ≤ L := mul_nonneg hC0.le (mul_nonneg (by norm_num) hC)
  have hL2 : 0 < L + 2 := by linarith
  refine ⟨(L + 1) / (L + 2), div_pos (by linarith) hL2,
    (div_lt_one hL2).mpr (by linarith), ?_⟩
  intro a rho jD hKS
  let Y := A.b5w B a (rho * Real.exp (-1))
  let X := A.b5w B a rho
  have hball : ball a rho ⊆ S := ball_subset_closedBall.trans hKS
  have hYX : Y ≤ X := A.h6W B hB hei hb hpos a
    (mul_le_of_le_one_right jD.le (Real.exp_le_one_iff.mpr (by norm_num))) hball
  have hpoint : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), Y ≤ C0 * A.czT a rho s := by
    filter_upwards [hcomp a rho jD hKS, ae_restrict_mem measurableSet_Icc] with s hs hsI
    have cQ : rho * Real.exp (-1) ≤ rho * Real.exp (-s) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hsI.2])) jD.le
    have abo : rho * Real.exp (-s) ≤ rho :=
      mul_le_of_le_one_right jD.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsI.1))
    exact (A.h6W B hB hei hb hpos a cQ
      ((ball_subset_ball abo).trans hball)).trans hs
  have fem : Y ≤ C0 * ∫ s in Icc (0 : ℝ) 1, A.czT a rho s := by
    have hh := integral_mono_ae (integrable_const Y)
      ((A.ou8 a jD hKS).const_mul C0) hpoint
    rw [integral_const_mul] at hh
    simpa using hh
  have cax := A.ou9 B hB hei hb hpos hC atg
    a jD hKS
  have hY : Y ≤ L * (X - Y) := fem.trans
    ((mul_le_mul_of_nonneg_left cax hC0.le).trans_eq (by dsimp only [L, X, Y]; ring))
  change Y ≤ (L + 1) / (L + 2) * X
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hL2).mpr
  nlinarith
end PoincareMT.amP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Metric Bundle
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT
open Proofs.lT
theorem uhI
    {X E : Type*} [Qp X] [Qj E]
    {mu : Measure X} {f v : X → E} (hf : MemLp f 2 mu) (hv : MemLp v 2 mu) :
    (∫ x, ‖f x‖ ^ 2 ∂mu) ≤
      2 * ((∫ x, ‖f x - v x‖ ^ 2 ∂mu) + ∫ x, ‖v x‖ ^ 2 ∂mu) := by
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hvi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hdi : Integrable (fun x => ‖f x - v x‖ ^ 2) mu :=
    (memLp_two_iff_integrable_sq_norm
    (hf.sub hv).aestronglyMeasurable).mp (hf.sub hv)
  rw [← integral_add hdi hvi, ← integral_const_mul]
  apply integral_mono hfi ((hdi.add hvi).const_mul 2)
  intro x
  have hn : ‖f x‖ ≤ ‖f x - v x‖ + ‖v x‖ := norm_le_norm_sub_add _ _
  have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
  simp only [Pi.add_apply] at *
  nlinarith [sq_nonneg (‖f x - v x‖ - ‖v x‖)]
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "circleMu" => volume.restrict (Icc (0 : ℝ) c9)
theorem uhJ
    (g : RiemannianMetric n M) (f : ℝ → M) (w v : ℝ → E)
    (hf : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 f) (hw : Ql ℝ 1 w)
    (hv : MemLp v 2 circleMu) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, g.cV (f x) (jV f x) ≤ B * ‖deriv w x‖) :
    (∫ x in Icc (0 : ℝ) c9,
      (g.cV (f x) (jV f x)) ^ 2) ≤
        2 * B ^ 2 * ((∫ x in Icc (0 : ℝ) c9, ‖deriv w x - v x‖ ^ 2) +
          ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2) := by
  have hc := M04.bR2 g hf
  have hdc : Continuous (deriv w) := hw.continuous_deriv (by simp)
  have hd : MemLp (deriv w) 2 circleMu := by
    apply (memLp_two_iff_integrable_sq_norm hdc.aestronglyMeasurable).mpr
    exact (hdc.norm.pow 2).integrableOn_Icc
  calc
    _ ≤ B ^ 2 * ∫ x in Icc (0 : ℝ) c9, ‖deriv w x‖ ^ 2 := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on ((hc.pow 2).integrableOn_Icc)
        ((hdc.norm.pow 2).integrableOn_Icc.const_mul _) measurableSet_Icc
      intro x _
      change (g.cV (f x) (jV f x)) ^ 2 ≤ B ^ 2 * ‖deriv w x‖ ^ 2
      have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hB (norm_nonneg _))).mpr
        (hb x)
      simpa +instances only [mul_pow] using! hs
    _ ≤ B ^ 2 * (2 * ((∫ x in Icc (0 : ℝ) c9, ‖deriv w x - v x‖ ^ 2) +
        ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (uhI hd hv) (sq_nonneg _)
    _ = _ := by ring
variable [T2Space M]
theorem uhK
    (g : RiemannianMetric n M) (hcompact : Qo (univ : Set M))
    (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (yA : q6.aKE (n := n) e) (p : M) :
    ∃ (U : Set M) (C : ℝ), IsOpen U ∧ p ∈ U ∧ 0 ≤ C ∧
      ∀ (gamma : ℝ → M), Qr gamma → Function.Periodic gamma c9 →
        (∀ x, gamma x ∈ U) → ∀ (w : ℕ → ℝ → E),
          (∀ j, Ql ℝ 1 (w j)) → (∀ j, Function.Periodic (w j) c9) →
          Qv w (e ∘ gamma) atTop (Icc (0 : ℝ) c9) →
          ∀ v : ℝ → E, MemLp v 2 circleMu →
            ∃ (k : ℕ) (F : aW → M) (Fj : ℕ → aW → M),
              Qr F ∧ (∀ x, F (lO x) = gamma x) ∧
              (∀ z : aW, ‖z‖ ≤ 1 / 2 → F z = gamma 0) ∧
              (∀ j, Qn (𝓡 2) (𝓡 n) 1 (Fj j)) ∧
              (∀ z, Tendsto (fun j => Fj j z) atTop (𝓝 (F z))) ∧
              Qv (fun j x => e (Fj j (lO x))) (e ∘ gamma) atTop
                (Icc (0 : ℝ) c9) ∧
              ∀ j, (∫ z in n7, agl g (Fj j) z) ≤
                C * ((∫ x in Icc (0 : ℝ) c9, ‖deriv (w (j + k)) x - v x‖ ^ 2) +
                  ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2) := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qh (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  obtain ⟨r, hr, B, _, H, hH, ad5, _⟩ := uhL g hcompact
  obtain ⟨P, _, aDT⟩ := jgx
  let A : ℝ := P ^ 2 / 2 * c9 ^ 2 + 2 * B ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let O : Set M := {q | g.edist p q < ENNReal.ofReal (r / 8)}
  have hO : IsOpen O := isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hpO : p ∈ O := by
    change edist p p < ENNReal.ofReal (r / 8)
    rw [edist_self]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨U, D, hU, hpU, hD, happ⟩ :=
    uhM g e he yA p O hO hpO
  refine ⟨U, 2 * A * D ^ 2, hU, hpU, by positivity, ?_⟩
  intro gamma kN cQu ckl w hw hwP hlim v hv
  obtain ⟨k, f, hfc, hfP, dMJ, hfO, uhN, oM⟩ :=
    happ gamma cQu ckl w hw hwP hlim
  have fep (j : ℕ) (x : ℝ) :
      g.edist (f j 0) (f j x) ≤ ENNReal.ofReal (r / 2) := by
    calc
      _ ≤ g.edist (f j 0) p + g.edist p (f j x) := Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal (r / 8) + ENNReal.ofReal (r / 8) :=
        add_le_add (by
          rw [show g.edist (f j 0) p = g.edist p (f j 0) from Manifold.riemannianEDist_comm]
          exact (hfO j 0).le) (hfO j x).le
      _ ≤ ENNReal.ofReal (r / 2) := by
        rw [← ENNReal.ofReal_add (by linarith : 0 ≤ r / 8) (by linarith : 0 ≤ r / 8)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have h7b (x : ℝ) : g.edist (gamma 0) (gamma x) ≤ ENNReal.ofReal (r / 2) :=
    le_of_tendsto ((dMJ 0).edist (dMJ x)) (Eventually.of_forall fun j => fep j x)
  have hV : IsOpen {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r} :=
    isOpen_lt continuous_edist continuous_const
  have cHA (beta : ℝ → M)
      (hb : ∀ x, g.edist (beta 0) (beta x) ≤ ENNReal.ofReal (r / 2))
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      Ja (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 H
        (s, beta 0, beta x) := by
    apply (hH.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ?_)).of_le (by simp)
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
      (hb x).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))⟩
  have h0 (beta : ℝ → M)
      (hb : ∀ x, g.edist (beta 0) (beta x) ≤ ENNReal.ofReal (r / 2)) (x : ℝ) :
      H (0, beta 0, beta x) = beta 0 := (ad5 _ _ (hb x)).1
  let F := bIq H (gamma 0) gamma
  let Fj := fun j => bIq H (f j 0) (f j)
  have hFj (j : ℕ) : Qn (𝓡 2) (𝓡 n) 1 (Fj j) :=
    uhO H (f j 0) (f j) (hfc j) (hfP j)
      (h0 _ (fep j)) (cHA _ (fep j))
  refine ⟨k, F, Fj, uhP H (gamma 0) gamma kN cQu
    (h0 gamma h7b) (fun s hs x => (cHA gamma h7b s hs x).continuousAt),
    ovQ H (gamma 0) gamma cQu
      (fun x => (ad5 _ _ (h7b x)).2.1),
    fun z hz => juP H (gamma 0) gamma (h0 gamma h7b) hz,
    hFj, ?_, ?_, ?_⟩
  · intro z
    exact uhQ H (fun j => f j 0) f (gamma 0) gamma
      (dMJ 0) dMJ (fun s hs x => (cHA gamma h7b s hs x).continuousAt) z
  · have htrace (j : ℕ) (x : ℝ) : Fj j (lO x) = f j x :=
      ovQ H (f j 0) (f j) (hfP j)
        (fun x => (ad5 _ _ (fep j x)).2.1) x
    simpa only [htrace, Function.comp_def] using uhN
  · intro j
    have hc := uhR g H (f j) (hfc j) (hfP j)
      (h0 _ (fep j)) (hFj j) (cHA _ (fep j))
      (fun s hs x => (ad5 _ _ (fep j x)).2.2.1 s hs)
      (fun s hs x => (ad5 _ _ (fep j x)).2.2.2 s hs) aDT
    have hd := uhJ g (f j) (w (j + k)) v
      (hfc j) (hw _) hv hD (oM j)
    exact hc.trans ((mul_le_mul_of_nonneg_left hd hA).trans_eq (by ring))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "S" => interior pJ
local notation "D" => Set.ofPred (fun p : aW =>
  p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Icc (0 : ℝ) 1)
theorem ugV
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (hA : Qd (𝓡 2) (𝓡 n) 1 A.map pJ)
    (hAi : Qd (𝓡 2) (𝓡 n) ∞ A.map S)
    {G : aW → M} (hG : Qd (𝓡 2) (𝓡 n) 1 G D)
    (hGi : Qd (𝓡 2) (𝓡 n) ∞ G S)
    (hae : G =ᵐ[volume.restrict S] A.map ∘ a6B) :
    Qd (𝓡 2) (𝓡 n) 1 A.map {p : aW | p 1 ∈ Icc (0 : ℝ) 1} ∧
      Qd (𝓡 2) (𝓡 n) ∞ A.map {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} := by
  have hD : D ⊆ pJ := fun _ hp => ⟨hp.1.1.le, hp.1.2.le, hp.2⟩
  have hAD := hA.mono hD
  have hleft := ovE hAD.continuousOn hG.continuousOn hae
  have hright := ovF hAD.continuousOn hG.continuousOn hae
  have j8 := ovG hAD hG hleft hright
  have heq : EqOn (cZV A.map G) A.map S := by
    intro p hp
    have hc := (aZJ p).mp hp
    exact juL _ _ ⟨hc.1, hc.2.1⟩
  have hclosed : EqOn (cZV A.map G) A.map pJ :=
    heq.of_subset_closure j8.continuousOn hA.continuousOn interior_subset (by
      have hsub : ay3 ⊆ S := by
        apply interior_maximal _ a8W
        rw [← dPK]
        exact subset_closure
      calc
        pJ = closure ay3 := dPK.symm
        _ ⊆ closure S := closure_mono hsub)
  have hzero (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      A.map (g8 0 y) = G (g8 (c9 / 2) y) :=
    (hclosed (show g8 0 y ∈ pJ from
      ⟨le_rfl, by unfold c9; positivity, hy⟩)).symm.trans
        (h6Y A.map G y).1
  refine ⟨oym hAD hG A.periodic hleft hright hzero, ?_⟩
  have hset : {p : aW | p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Ioo (0 : ℝ) 1} =
      S := by
    ext p
    rw [aZJ]
    simp only [mem_ofPred_eq, mem_Ioo, and_assoc]
  apply oym (Y := Ioo (0 : ℝ) 1)
    (hset.symm ▸ hAi) (hset.symm ▸ hGi) A.periodic
  · intro p hp
    exact hleft ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
  · intro p hp
    exact hright ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
  · exact fun y hy => hzero y ⟨hy.1.le, hy.2.le⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT
def aOu (a : aW) (s : ℝ) (hs : s ≠ 0) : aW ≃ₜ aW :=
  (aIg s hs).toHomeomorph.trans (Homeomorph.addLeft a)
theorem oyd (a : aW) (s : ℝ) (hs : s ≠ 0) :
    MeasurePreserving (aOu a s hs) volume volume :=
  (measurePreserving_add_left (volume : Measure aW) a).comp
    (oye s hs)
theorem unQ {E : Type*} [Qj E]
    {u : aW → E} {O : Set aW} {p : ℝ≥0∞}
    (hu : MemLp u p (volume.restrict O)) (a : aW) (s : ℝ) (hs : s ≠ 0) :
    MemLp (u ∘ aOu a s hs) p
      (volume.restrict (aOu a s hs ⁻¹' O)) :=
  hu.comp_measurePreserving ((oyd a s hs).restrict_preimage_emb
    (aOu a s hs).measurableEmbedding O)
theorem unR {O : Set aW} {u V : aW → ℝ}
    {i : Fin 2} (hw : aaK i V u O)
    (a : aW) (s : ℝ) (hs : s ≠ 0) :
    aaK i
      (fun z => aWo s i * V (aOu a s hs z))
      (u ∘ aOu a s hs) (aOu a s hs ⁻¹' O) := by
  have ht := q6.e92 hw a (show 0 < (1 : ℝ) by norm_num)
  simp only [one_mul, one_smul] at ht
  exact oyf ht s hs
theorem oyg (a : aW) (s : ℝ) (hs : s ≠ 0)
    (x y : aW) :
    dist (aOu a s hs x) (aOu a s hs y) ≤
      ‖(aIg s hs).toContinuousLinearMap‖ * dist x y := by
  change dist (a + aIg s hs x) (a + aIg s hs y) ≤ _
  rw [dist_add_left, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (aIg s hs).toContinuousLinearMap.le_opNorm (x - y)
theorem unY (s : ℝ) (hs : s ≠ 0) (i : Fin 2) :
    ‖aWo s i‖ ≤ ‖(aIg s hs).toContinuousLinearMap‖ := by
  have h := (aIg s hs).toContinuousLinearMap.le_opNorm
    (EuclideanSpace.single i 1)
  change ‖aIg s hs (EuclideanSpace.single i 1)‖ ≤ _ at h
  simpa only [h7I, norm_smul, PiLp.norm_single,
    norm_one, mul_one] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem unN (g : RiemannianMetric n M) (s : ℝ) (hs : s ≠ 0)
    {f : aW → M} {p : aW}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 n) f (aIg s hs p)) (i j : Fin 2) :
    xZ g (f ∘ aIg s hs) p i j =
      aWo s i * aWo s j *
        xZ g f (aIg s hs p) i j := by
  let D := aIg s hs
  have hD : MDifferentiableAt (𝓡 2) (𝓡 2) D p :=
    mdifferentiableAt_iff_differentiableAt.mpr D.differentiableAt
  have hd := mfderiv_comp p hf hD
  rw [mfderiv_eq_fderiv, D.fderiv] at hd
  have hbase (i : Fin 2) : D (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      aWo s i • EuclideanSpace.basisFun (Fin 2) ℝ i := by
    simpa only [EuclideanSpace.basisFun_apply] using h7I s hs i
  have hv (i : Fin 2) : mfderiv (𝓡 2) (𝓡 n) (f ∘ D) p
      (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      aWo s i • mfderiv (𝓡 2) (𝓡 n) f (D p)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    rw [hd]
    change mfderiv (𝓡 2) (𝓡 n) f (D p)
      (D (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
    rw [hbase, map_smul]
  change g.inner (f (D p))
    (mfderiv (𝓡 2) (𝓡 n) (f ∘ D) p (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (mfderiv (𝓡 2) (𝓡 n) (f ∘ D) p (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _
  rw [hv i, hv j]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change _ = _ * _ * g.inner (f (D p)) _ _
  ring
theorem unO (g : RiemannianMetric n M)
    {f : aW → M} {O : Set aW} (hO : IsOpen O)
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) ∞ f O) {p : aW} (hp : p ∈ O)
    {r : ℝ} (hr : 0 < r)
    (hcr : let D := aIg (Real.sqrt r) (Real.sqrt_pos.mpr hr).ne'
      let G := xZ g (f ∘ D)
      let e := EuclideanSpace.basisFun (Fin 2) ℝ
      fderiv ℝ (fun z => G z 0 0 - G z 1 1) (D.symm p) (e 0) =
          fderiv ℝ (fun z => -2 * G z 0 1) (D.symm p) (e 1) ∧
        fderiv ℝ (fun z => G z 0 0 - G z 1 1) (D.symm p) (e 1) =
          -fderiv ℝ (fun z => -2 * G z 0 1) (D.symm p) (e 0)) :
    let G := xZ g f
    let U := fun z => r * G z 0 0 - r⁻¹ * G z 1 1
    let W := fun z => -2 * G z 0 1
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    fderiv ℝ U p (e 0) = r⁻¹ * fderiv ℝ W p (e 1) ∧
      fderiv ℝ U p (e 1) = -r * fderiv ℝ W p (e 0) := by
  let s := Real.sqrt r
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr.le
  have hss : s * s = r := by nlinarith only [hs2]
  have his : s⁻¹ * s⁻¹ = r⁻¹ := by rw [← mul_inv_rev, hss]
  have hD5 : aWo s 0 = s := rfl
  have k8Q : aWo s 1 = s⁻¹ := rfl
  let D := aIg s hs
  let G := xZ g f
  let U := fun z => r * G z 0 0 - r⁻¹ * G z 1 1
  let W := fun z => -2 * G z 0 1
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hpair (i j : Fin 2) :
      (fun z => xZ g (f ∘ D) z i j) =ᶠ[𝓝 (D.symm p)]
        (fun z => aWo s i * aWo s j * G (D z) i j) := by
    have hn : D ⁻¹' O ∈ 𝓝 (D.symm p) :=
      D.continuous.continuousAt.preimage_mem_nhds
        (by simpa only [D.apply_symm_apply] using hO.mem_nhds hp)
    filter_upwards [hn] with z hz
    exact unN g s hs
      ((hf.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)) i j
  have hA : (fun z => xZ g (f ∘ D) z 0 0 -
      xZ g (f ∘ D) z 1 1) =ᶠ[𝓝 (D.symm p)] U ∘ D := by
    filter_upwards [hpair 0 0, hpair 1 1] with z h0 h1
    rw [h0, h1, hD5, k8Q, hss, his]
    rfl
  have hC : (fun z => -2 * xZ g (f ∘ D) z 0 1) =ᶠ[𝓝 (D.symm p)]
      W ∘ D := by
    filter_upwards [hpair 0 1] with z h01
    rw [h01, hD5, k8Q, mul_inv_cancel₀ hs, one_mul]
    rfl
  have hfp := hf.contMDiffAt (hO.mem_nhds hp)
  have hU : DifferentiableAt ℝ U p :=
    ((eqY (g := g) hfp 0 0).differentiableAt (by simp)).const_mul r |>.sub
      (((eqY (g := g) hfp 1 1).differentiableAt (by simp)).const_mul r⁻¹)
  have hW : DifferentiableAt ℝ W p :=
    ((eqY (g := g) hfp 0 1).differentiableAt (by simp)).const_mul (-2)
  have hd (F : aW → ℝ) (hF : DifferentiableAt ℝ F p) (i : Fin 2) :
      fderiv ℝ (F ∘ D) (D.symm p) (e i) =
        aWo s i * fderiv ℝ F p (e i) := by
    have hF' : DifferentiableAt ℝ F (D (D.symm p)) := by
      simpa only [D.apply_symm_apply] using hF
    rw [fderiv_comp (D.symm p) hF' D.differentiableAt, D.fderiv,
      ContinuousLinearMap.comp_apply]
    have hbase : D (e i) = aWo s i • e i := by
      simpa only [e, EuclideanSpace.basisFun_apply] using h7I s hs i
    change fderiv ℝ F (D (D.symm p)) (D (e i)) = _
    rw [hbase, map_smul, D.apply_symm_apply]
    rfl
  change fderiv ℝ _ (D.symm p) (e 0) = _ ∧
    fderiv ℝ _ (D.symm p) (e 1) = _ at hcr
  rw [hA.fderiv_eq (𝕜 := ℝ), hC.fderiv_eq (𝕜 := ℝ),
    hd U hU 0, hd U hU 1, hd W hW 0, hd W hW 1] at hcr
  rw [hD5, k8Q] at hcr
  change fderiv ℝ U p (e 0) = r⁻¹ * fderiv ℝ W p (e 1) ∧
    fderiv ℝ U p (e 1) = -r * fderiv ℝ W p (e 0)
  rw [← hs2]
  constructor
  · have h := hcr.1
    field_simp [hs] at h ⊢
    nlinarith only [h]
  · have h := hcr.2
    field_simp [hs] at h
    nlinarith only [h]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ} {M : Type*} [MetricSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def dAs (f : Plane → M) (O : Set Plane) : Prop :=
  ∀ x ∈ O, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, Qy L ((chartAt E (f x)) ∘ f) V
omit [Qe (𝓡 n) ∞ M] in
theorem owU
    (e k : Qi M E)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (hk : Qd (𝓡 n) (𝓡 n) 1 k k.source)
    {f : Plane → M} {x : Plane} {V : Set Plane} (hV : V ∈ 𝓝 x)
    (hfV : MapsTo f V e.source) {L : ℝ≥0}
    (hL : Qy L (e ∘ f) V) (hxk : f x ∈ k.source) :
    ∃ B : ℝ≥0, ∃ W ∈ 𝓝 x, Qy B (k ∘ f) W := by
  have hxe := hfV (mem_of_mem_nhds hV)
  have kLT : Ja (𝓡 n) (𝓡 n) 1 k (e.symm (e (f x))) := by
    rw [e.left_inv hxe]
    exact hk.contMDiffAt (k.open_source.mem_nhds hxk)
  have ht : Qg ℝ 1 (k ∘ e.symm) (e (f x)) :=
    contMDiffAt_iff_contDiffAt.mp
      (kLT.comp _ (hei.contMDiffAt (e.open_target.mem_nhds (e.map_source hxe))))
  obtain ⟨B, W, hW, htL⟩ := ht.exists_lipschitzOnWith
  have hc : ContinuousAt (e ∘ f) x := hL.continuousOn.continuousAt hV
  refine ⟨B * L, V ∩ (e ∘ f) ⁻¹' W, inter_mem hV (hc.preimage_mem_nhds hW), ?_⟩
  have hcomp := htL.comp (hL.mono inter_subset_left) (fun _ hx => hx.2)
  intro y hy z hz
  have fJ7 : ((k ∘ e.symm) ∘ (e ∘ f)) y = (k ∘ f) y := by
    simp only [Function.comp_apply, e.left_inv (hfV hy.1)]
  have dPz : ((k ∘ e.symm) ∘ (e ∘ f)) z = (k ∘ f) z := by
    simp only [Function.comp_apply, e.left_inv (hfV hz.1)]
  simpa only [fJ7, dPz] using hcomp hy hz
theorem dAs.fFF
    {f : Plane → M} {O : Set Plane} (hlocal : dAs (n := n) f O)
    (hf : Qk f O) (hO : IsOpen O) {x : Plane} (hx : x ∈ O)
    (e : Qi M E) (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hxe : f x ∈ e.source) :
    ∃ L : ℝ≥0, ∃ V ∈ 𝓝 x, Qy L (e ∘ f) V := by
  obtain ⟨L, V, hV, hL⟩ := hlocal x hx
  let c := chartAt E (f x)
  have hsource := (hf.continuousAt (hO.mem_nhds hx)).preimage_mem_nhds
    (c.open_source.mem_nhds (mem_chart_source E (f x)))
  exact owU c e
    contMDiffOn_chart_symm he (inter_mem hV hsource)
    (fun _ hp => hp.2) (hL.mono inter_subset_left) hxe
theorem dAs.ukg
    {f : Plane → M} {O C : Set Plane} (hlocal : dAs (n := n) f O)
    (hf : Qk f O) (hO : IsOpen O) (hC : Qo C) (hCO : C ⊆ O)
    (e : Qi M E) (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hCe : MapsTo f C e.source) :
    ∃ L : ℝ≥0, ∃ V : Set Plane, IsOpen V ∧ C ⊆ V ∧ V ⊆ O ∧
      MapsTo f V e.source ∧ Qy L (e ∘ f) V := by
  let U := O ∩ f ⁻¹' e.source
  have hU : IsOpen U := hf.isOpen_inter_preimage hO e.open_source
  obtain ⟨delta, hdelta, aby⟩ := hC.exists_cthickening_subset_open hU
    (fun _ hx => ⟨hCO hx, hCe hx⟩)
  let Q := Metric.cthickening delta C
  have hQ : Qo Q := hC.cthickening
  have hloc : LocallyLipschitzOn Q (e ∘ f) := by
    intro x hx
    obtain ⟨L, V, hV, hL⟩ := hlocal.fFF hf hO (aby hx).1 e he (aby hx).2
    exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hQ
  refine ⟨L, interior Q, isOpen_interior, ?_,
    (fun _ hx => (aby (interior_subset hx)).1),
    (fun _ hx => (aby (interior_subset hx)).2), hL.mono interior_subset⟩
  exact (Metric.self_subset_thickening hdelta C).trans
    (Metric.thickening_subset_interior_cthickening delta C)
theorem dAs.uki
    {f F : Plane → M} {O V C : Set Plane}
    (hlocal : dAs (n := n) f O)
    (hV : IsOpen V) (hCV : C ⊆ V)
    (e : Qi M E)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (cfj : MapsTo F V e.source) {L : ℝ≥0} (hL : Qy L (e ∘ F) V)
    (aHg : ∀ x, x ∉ C → F =ᶠ[𝓝 x] f) :
    dAs (n := n) F O := by
  intro x hx
  by_cases hxC : x ∈ C
  · exact owU e (chartAt E (F x)) hei
      contMDiffOn_chart (hV.mem_nhds (hCV hxC)) cfj hL
      (mem_chart_source E (F x))
  · obtain ⟨L, W, hW, zO⟩ := hlocal x hx
    have aap := aHg x hxC
    have d6t : F x = f x := aap.self_of_nhds
    refine ⟨L, W ∩ {y | F y = f y}, inter_mem hW aap, ?_⟩
    intro y hy z hz
    have erd : F y = f y := hy.2
    have cly : F z = f z := hz.2
    simpa only [Function.comp_apply, d6t, erd, cly] using zO hy.1 hz.1
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem owd {u : Plane → ℝ} {z : ℂ}
    (hu : InnerProductSpace.HarmonicAt u (Complex.orthonormalBasisOneI.repr z)) :
    InnerProductSpace.HarmonicAt (u ∘ Complex.orthonormalBasisOneI.repr) z := by
  let L := Complex.orthonormalBasisOneI.repr.toContinuousLinearMap
  have hL1 : L 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [L, Complex.orthonormalBasisOneI_repr_apply,
      EuclideanSpace.basisFun_apply]
  have hLI : L Complex.I = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [L, Complex.orthonormalBasisOneI_repr_apply,
      EuclideanSpace.basisFun_apply]
  have hLd : fderiv ℝ (L : ℂ → Plane) = fun _ => L := funext fun _ => L.fderiv
  change InnerProductSpace.HarmonicAt (u ∘ L) z
  refine ⟨hu.1.comp z L.contDiff.contDiffAt, ?_⟩
  filter_upwards [L.continuous.continuousAt.eventually hu.eventually] with w hw
  have h := hw.2.eq_of_nhds
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    u (EuclideanSpace.basisFun (Fin 2) ℝ)] at h
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h
  have hd (v q : ℂ) : fderiv ℝ (fderiv ℝ (u ∘ L)) w v q =
      fderiv ℝ (fderiv ℝ u) (L w) (L v) (L q) := by
    rw [q6.dj9 hw.1 L.contDiff.contDiffAt]
    simp only [hLd, fderiv_const_apply, zero_apply, map_zero, add_zero]
  simpa only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.zero_apply, hd, hL1, hLI] using h
theorem uiW (u : ℂ → ℝ) (z : ℂ) :
    ((fderiv ℝ u z 1 : ℂ) - Complex.I * (fderiv ℝ u z Complex.I : ℂ) = 0) ↔
      fderiv ℝ u z = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have hI := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.zero_re] at h1
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add,
      Complex.zero_im, zero_sub, neg_eq_zero] at hI
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simpa only [Complex.real_smul, mul_one] using v.re_add_im.symm
    rw [hv, map_add, map_smul, map_smul, h1, hI]
    simp
  · intro h
    simp [h]
theorem uiX {u : ℂ → ℝ} {z : ℂ}
    (hu : InnerProductSpace.HarmonicAt u z) :
    (∀ᶠ w in 𝓝 z, fderiv ℝ u w = 0) ∨
      ∀ᶠ w in 𝓝[≠] z, fderiv ℝ u w ≠ 0 := by
  simpa only [uiW, ne_eq] using
    (HarmonicAt.analyticAt_complex_partial hu).eventually_eq_zero_or_eventually_ne_zero
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem uJf
    {q : ℝ → d6} (hq : Qr q)
    {R eta : ℝ} (hR : 0 < R) (jh : 0 < eta)
    (lU : ∀ t ∈ Ioo (0 : ℝ) eta, 1 < ‖q t‖ ∧ ‖q t‖ < 2) :
    ∃ b : ℝ, 0 < b ∧ b ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) b, 1 < ‖q t‖ ∧ ‖q t‖ < 2) ∧
      q b ∈ ap4 ∧
      (b = R ∨ ‖q b‖ = 1 ∨ ‖q b‖ = 2) := by
  let d := min (eta / 2) (R / 2)
  have hd : 0 < d := lt_min (half_pos jh) (half_pos hR)
  have h8J : d < eta := (min_le_left _ _).trans_lt (half_lt_self jh)
  have hdR : d < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  let C : Set ℝ := Icc d R ∩ {t | t = R ∨ ‖q t‖ ≤ 1 ∨ 2 ≤ ‖q t‖}
  have hC : Qo C := by
    apply isCompact_Icc.inter_right
    exact (isClosed_eq continuous_id continuous_const).union
      ((isClosed_le hq.norm continuous_const).union (isClosed_le continuous_const hq.norm))
  have hRC : R ∈ C := ⟨⟨hdR.le, le_rfl⟩, Or.inl rfl⟩
  obtain ⟨b, hbC, hmin⟩ := hC.exists_isLeast ⟨R, hRC⟩
  have hb : 0 < b := hd.trans_le hbC.1.1
  have hbR : b ≤ R := hbC.1.2
  have aeP (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) :
      1 < ‖q t‖ ∧ ‖q t‖ < 2 := by
    by_cases htd : t < d
    · exact lU t ⟨ht.1, htd.trans h8J⟩
    · by_contra hnot
      have htC : t ∈ C := by
        refine ⟨⟨le_of_not_gt htd, ht.2.le.trans hbR⟩, Or.inr ?_⟩
        by_cases nW : 1 < ‖q t‖
        · exact Or.inr (le_of_not_gt (fun hu => hnot ⟨nW, hu⟩))
        · exact Or.inl (le_of_not_gt nW)
      exact (not_le_of_gt ht.2) (hmin htC)
  have j6 : q b ∈ ap4 := by
    have hIoo : Ioo (0 : ℝ) b ∈ 𝓝[<] b := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hb]
      exact self_mem_nhdsWithin
    apply dQc.isClosed.mem_of_tendsto
      (b := 𝓝[<] b) (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hIoo] with t ht
    exact ⟨(aeP t ht).1.le, (aeP t ht).2.le⟩
  refine ⟨b, hb, hbR, aeP, j6, ?_⟩
  rcases hbC.2 with htime | nW | apz
  · exact Or.inl htime
  · exact Or.inr (Or.inl (le_antisymm nW j6.1))
  · exact Or.inr (Or.inr (le_antisymm j6.2 apz))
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
private theorem uGR
    {gamma : ℝ → d6} {T p : ℝ}
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) (hp : p ∈ Icc (0 : ℝ) T)
    (H : Qi (ℝ × ℝ) d6)
    (hps : (p, (0 : ℝ)) ∈ H.source) (hmap : ∀ q, H q = bkz gamma q)
    (w8 : ∀ q ∈ H.source, H q ∈ gamma '' Icc 0 T ↔ q.2 = 0)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • ajJ (deriv gamma p) ∈ U) :
    ∀ᶠ q in 𝓝 (p, (0 : ℝ)), H q ∈ closure U ↔ 0 ≤ q.2 := by
  have cW : H (p, 0) ∈ frontier U := by
    rw [hmap, dQd, hfU]
    exact ⟨p, hp, rfl⟩
  have h9L : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), H q ∈ frontier U ↔ q.2 = 0 := by
    filter_upwards [H.open_source.mem_nhds hps] with q hq
    simpa only [hfU] using w8 q hq
  rcases fK0 hU hV hdisj (hfU.trans hfV.symm)
    H hps cW h9L with hpos | hneg
  · exact hpos
  · have abf : Tendsto (fun r : ℝ => (p, r)) (𝓝 0) (𝓝 (p, (0 : ℝ))) :=
      continuous_const.prodMk continuous_id |>.tendsto 0
    have cev : ∀ᶠ r in 𝓝[>] (0 : ℝ), H (p, r) ∈ closure U ↔ r ≤ 0 :=
      (abf.eventually hneg).filter_mono nhdsWithin_le_nhds
    have hfalse : ∀ᶠ r in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [acX, cev, self_mem_nhdsWithin] with r hrU cQQ hrpos
      have cz9 : 0 < r := hrpos
      have hcl : H (p, r) ∈ closure U := by
        simpa only [hmap, bkz] using subset_closure hrU
      exact cz9.not_ge (cQQ.mp hcl)
    obtain ⟨_, h⟩ := hfalse.exists
    exact False.elim h
theorem uGS
    {gamma : ℝ → d6} (hg : Ql ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hp : p ∈ Ioo (0 : ℝ) T) (l7 : deriv gamma p ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • ajJ (deriv gamma p) ∈ U)
    {w : d6}
    (hw : inner ℝ (ajJ (deriv gamma p)) w ≠ 0)
    (erK : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • w ∈ closure U) :
    0 < inner ℝ (ajJ (deriv gamma p)) w := by
  have hreg : ∀ t ∈ Icc p p, deriv gamma t ≠ 0 := by
    intro t ht
    have he : t = p := le_antisymm ht.2 ht.1
    simpa only [he] using l7
  obtain ⟨delta, hdelta, H, hsource, hmap, _, _, w8⟩ :=
    jxm hg j6 hinj le_rfl hp.1 hp.2 hreg
  have hps : (p, (0 : ℝ)) ∈ H.source := hsource ⟨by simp, ⟨by linarith, hdelta⟩⟩
  have hbase : H (p, 0) = gamma p := by rw [hmap, dQd]
  have hpt : gamma p ∈ H.target := hbase ▸ H.map_source hps
  have yQ : H.symm (gamma p) = (p, 0) := by rw [← hbase, H.left_inv hps]
  have kH := uGR hU hV hdisj hfU hfV ⟨hp.1.le, hp.2.le⟩
    H hps hmap w8 acX
  obtain ⟨L, hL, hd⟩ := gvi hg l7
  have fK1 : (H : (ℝ × ℝ) → d6) = bkz gamma := funext hmap
  have hHd : Qx H (L : (ℝ × ℝ) →L[ℝ] d6) (p, 0) := by
    rw [fK1]
    exact hd.hasFDerivAt
  have hdi : Qx H.symm (L.symm : d6 →L[ℝ] (ℝ × ℝ))
      (gamma p) := H.hasFDerivAt_symm hpt (yQ ▸ hHd)
  have d6N : Qs (fun r : ℝ => gamma p + r • w) w 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (gamma p)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const w) using 1
    simp
  have dAk : Qx H.symm (L.symm : d6 →L[ℝ] (ℝ × ℝ))
      (gamma p + (0 : ℝ) • w) := by simpa only [zero_smul, add_zero] using hdi
  have abf : Qs (fun r : ℝ => H.symm (gamma p + r • w)) (L.symm w) 0 := by
    convert! dAk.comp_hasDerivAt 0 d6N using 1
  have fK2 : Qs (fun r : ℝ => (H.symm (gamma p + r • w)).2)
      (L.symm w).2 0 := by
    convert! hasFDerivAt_snd.comp_hasDerivAt 0 abf using 1
  have hlim : Tendsto (fun r : ℝ => H.symm (gamma p + r • w)) (𝓝 0) (𝓝 (p, 0)) := by
    simpa only [zero_smul, add_zero, yQ] using abf.continuousAt.tendsto
  have htarget : ∀ᶠ r in 𝓝 (0 : ℝ), gamma p + r • w ∈ H.target :=
    d6N.continuousAt.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using H.open_target.mem_nhds hpt)
  have ldJ : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ (H.symm (gamma p + r • w)).2 := by
    filter_upwards [erK, (hlim.eventually kH).filter_mono nhdsWithin_le_nhds,
      htarget.filter_mono nhdsWithin_le_nhds] with r hr cQQ eNt
    apply cQQ.mp
    rwa [H.right_inv eNt]
  have hnonneg : 0 ≤ (L.symm w).2 := by
    apply ge_of_tendsto fK2.tendsto_slope_zero_right
    filter_upwards [ldJ, self_mem_nhdsWithin] with r hr hrpos
    have cz9 : 0 < r := hrpos
    simpa only [zero_add, zero_smul, add_zero, yQ, sub_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr cz9.le) hr
  have horth : inner ℝ (ajJ (deriv gamma p)) (deriv gamma p) = 0 := by
    rw [real_inner_comm]
    exact cZ9 _
  have heq := congrArg (fun z => inner ℝ (ajJ (deriv gamma p)) z) (hL (L.symm w))
  rw [L.apply_symm_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    horth, mul_zero, zero_add] at heq
  have guT : 0 ≤ inner ℝ (ajJ (deriv gamma p)) w := by
    rw [heq]
    exact mul_nonneg hnonneg real_inner_self_nonneg
  exact lt_of_le_of_ne guT (Ne.symm hw)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
theorem oEl (N : ajz) :
    ∃ (G : RiemannianMetric 2 d6) (c : ℝ), 0 < c ∧
      (∀ p ∈ ap4,
        G.jd =ᶠ[𝓝 p] N.metric.jd) ∧
      (∀ p v : d6, c * ‖v‖ ≤ G.cV p v) ∧
      ∀ p : d6, 4 ≤ ‖p‖ → G.jd p = innerSL ℝ := by
  let f : ContDiffBump (0 : d6) := ⟨3, 4, by norm_num, by norm_num⟩
  let E : d6 →L[ℝ] d6 →L[ℝ] ℝ := innerSL ℝ
  let B : d6 → d6 →L[ℝ] d6 →L[ℝ] ℝ :=
    fun p => f p • N.metric.jd p + (1 - f p) • E
  have hB : Ql ℝ ∞ B := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (f.contDiffAt.smul (N.metric.afL p)).add
      ((contDiffAt_const.sub f.contDiffAt).smul contDiffAt_const)
  have hBa (p v w : d6) :
      B p v w = f p * N.metric.inner p v w + (1 - f p) * inner ℝ v w := rfl
  have hsymm (p v w : d6) : B p v w = B p w v := by
    rw [hBa, hBa, N.metric.symm, real_inner_comm v w]
  have hpos (p v : d6) (hv : v ≠ 0) : 0 < B p v v := by
    rw [hBa]
    by_cases hfp : f p = 0
    · simpa only [hfp, zero_mul, sub_zero, one_mul, zero_add] using
        real_inner_self_pos.mpr hv
    · have hfpos : 0 < f p := lt_of_le_of_ne f.nonneg (Ne.symm hfp)
      exact add_pos_of_pos_of_nonneg (mul_pos hfpos (N.metric.pos p v hv))
        (mul_nonneg (sub_nonneg.mpr f.le_one) real_inner_self_nonneg)
  let G := RiemannianMetric.cyF B hB hsymm hpos
  have oFM : G.jd = B := rfl
  have heq (p : d6) (hp : p ∈ Metric.ball 0 3) :
      G.jd p = N.metric.jd p := by
    have hfp : f p = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall.mpr
      (Metric.mem_ball.mp hp).le)
    ext v w
    change B p v w = N.metric.inner p v w
    rw [hBa, hfp]
    ring
  have abY (p : d6) (hp : 4 ≤ ‖p‖) :
      G.jd p = innerSL ℝ := by
    have hfp : f p = 0 := f.zero_of_le_dist (by simpa only [dist_zero_right] using hp)
    ext v w
    change B p v w = inner ℝ v w
    rw [hBa, hfp]
    ring
  obtain ⟨d, hd, jG⟩ := bVW
    (isCompact_closedBall (0 : d6) 4) hB.continuous.continuousOn
      (fun p _ v hv => hpos p v hv)
  let c := min d 1
  have hc : 0 < c := lt_min hd zero_lt_one
  have ahv (p v : d6) : c * ‖v‖ ^ 2 ≤ G.inner p v v := by
    by_cases hp : ‖p‖ ≤ 4
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖v‖)).trans
        (jG p (by simpa only [Metric.mem_closedBall, dist_zero_right] using hp) v)
    · have hg := congrArg (fun A : d6 →L[ℝ]
          d6 →L[ℝ] ℝ => A v v) (abY p (le_of_not_ge hp))
      change G.inner p v v = inner ℝ v v at hg
      rw [hg, real_inner_self_eq_norm_sq]
      exact mul_le_of_le_one_left (sq_nonneg ‖v‖) (min_le_right _ _)
  refine ⟨G, Real.sqrt c, Real.sqrt_pos.mpr hc, ?_, ?_, abY⟩
  · intro p hp
    have a5s : p ∈ Metric.ball (0 : d6) 3 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hp.2.trans_lt (by norm_num)
    filter_upwards [Metric.isOpen_ball.mem_nhds a5s] with x hx
    exact heq x hx
  · intro p v
    have hnonneg : 0 ≤ G.inner p v v := (mul_nonneg hc.le (sq_nonneg ‖v‖)).trans
      (ahv p v)
    have hs := Real.sq_sqrt hnonneg
    have hc2 := Real.sq_sqrt hc.le
    change Real.sqrt c * ‖v‖ ≤ Real.sqrt (G.inner p v v)
    nlinarith [ahv p v, Real.sqrt_nonneg c, Real.sqrt_nonneg (G.inner p v v),
      mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg v)]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uJU
    (G : RiemannianMetric 2 d6) (p : d6) :
    Real.sqrt (max 0 (Matrix.det (fun i j : Fin 2 =>
      G.inner p (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)))) = G.zR id p := by
  have hdensity : G.zR id p =
      Real.sqrt (Matrix.det (fun i j : Fin 2 =>
        G.inner p (EuclideanSpace.basisFun (Fin 2) ℝ i)
          (EuclideanSpace.basisFun (Fin 2) ℝ j))) := by
    unfold RiemannianMetric.zR
    simp only [mfderiv_id, id_eq, ContinuousLinearMap.id_apply]
    rfl
  have hp := (G.aFq (f := id) (x := p) contMDiffAt_id
    (by simpa using Function.injective_id)).2
  have hdet : 0 < Matrix.det (fun i j : Fin 2 =>
      G.inner p (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
    exact Real.sqrt_pos.mp (hdensity ▸ hp)
  rw [max_eq_right hdet.le, hdensity]
theorem ld7
    (G : RiemannianMetric 2 d6) :
    aAU G = (G.e6 ap4).toReal := by
  have hρ (p : d6) := G.aFq
    (f := id) (x := p) contMDiffAt_id (by simpa using Function.injective_id)
  have hρc : Qr (G.zR id) :=
    continuous_iff_continuousAt.mpr (fun p => (hρ p).1.continuousAt)
  have aE4 : G.e6 ap4 =
      ∫⁻ p in ap4, ENNReal.ofReal (G.zR id p) := by
    have h := G.cYg
      (OpenPartialHomeomorph.refl d6) contMDiffOn_id contMDiffOn_id
      dQc.measurableSet (subset_univ _)
    simpa using h
  rw [aAU]
  simp_rw [uJU]
  rw [aE4]
  exact integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun p => (hρ p).2.le) hρc.aestronglyMeasurable
theorem oGf
    (G : RiemannianMetric 2 d6) {S : Set d6}
    (hS : S ⊆ ap4) :
    G.e6 S < ⊤ ∧ (G.e6 S).toReal ≤ aAU G := by
  have hfinite := G.cy3 dQc
  refine ⟨(measure_mono hS).trans_lt hfinite, ?_⟩
  rw [ld7]
  exact ENNReal.toReal_mono hfinite.ne (measure_mono hS)
theorem gvg
    (N : ajz) {K : ℝ} (hK : N.aW9 K)
    {S : Set d6} (hS : Qo S) (hsub : S ⊆ ap4) :
    (∫ p in S, N.connection.aF p / 2 ∂N.metric.e6) ≤
      max K 0 * aAU N.metric := by
  have kq : IntegrableOn (fun p => N.connection.aF p / 2) S
      N.metric.e6 :=
    (N.connection.ayr.div_const 2).continuousOn.integrableOn_compact hS
  have hconst : IntegrableOn (fun _ : d6 => max K 0) S
      N.metric.e6 := continuous_const.continuousOn.integrableOn_compact hS
  have hcomp := setIntegral_mono_on kq hconst hS.measurableSet
    (fun p hp => (hK p (hsub hp)).trans (le_max_left _ _))
  have aeW := (oGf N.metric hsub).2
  calc
    (∫ p in S, N.connection.aF p / 2 ∂N.metric.e6) ≤
        ∫ _ in S, max K 0 ∂N.metric.e6 := hcomp
    _ = max K 0 * (N.metric.e6 S).toReal := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      rfl
    _ ≤ max K 0 * aAU N.metric :=
      mul_le_mul_of_nonneg_left aeW (le_max_right _ _)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem uNX
    (F : Qi (ℝ × ℝ) d6) {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ F.source) (hF : Qg ℝ 1 F (t, 0))
    (ell : d6 →L[ℝ] ℝ)
    (mo : 0 < ell (fderiv ℝ F (t, 0) (1, 0)))
    (hzero : ∀ᶠ z in 𝓝 (0 : ℝ), ell (F (t, z) - F (t, 0)) = 0) :
    ∃ W : Set d6, IsOpen W ∧ F (t, 0) ∈ W ∧ W ⊆ F.target ∧
      ∀ p ∈ W,
        (0 < ell (p - F (t, 0)) ↔ t < (F.symm p).1) ∧
        (ell (p - F (t, 0)) = 0 ↔ t = (F.symm p).1) ∧
        (0 ≤ ell (p - F (t, 0)) ↔ t ≤ (F.symm p).1) := by
  let H : ℝ × ℝ → ℝ × ℝ := fun q => (t + q.1, q.2)
  have hH : Ql ℝ ∞ H := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hH0 : H 0 = (t, 0) := by simp [H]
  let f : ℝ × ℝ → ℝ := fun q => ell (F (H q) - F (t, 0))
  have hf : Qg ℝ 1 f 0 := ell.contDiff.contDiffAt.comp 0
    (((hH0.symm ▸ hF).comp 0 (hH.of_le (by simp)).contDiffAt).sub contDiffAt_const)
  have hdH : Qx H (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    have hd1 : Qx (fun q : ℝ × ℝ => q.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
    have hd2 : Qx (fun q : ℝ × ℝ => q.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
    convert! ((hasFDerivAt_const t (0 : ℝ × ℝ)).add hd1).prodMk hd2 using 1
    ext <;> simp
  have hdF : Qx F (fderiv ℝ F (t, 0)) (H 0) :=
    hH0.symm ▸ hF.differentiableAt_one.hasFDerivAt
  have hdf := ell.hasFDerivAt.comp 0 ((hdF.comp 0 hdH).sub_const (F (t, 0)))
  change HasFDerivAt f
    (ell.comp ((fderiv ℝ F (t, 0)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) 0 at hdf
  have hpos : 0 < fderiv ℝ f 0 (1, 0) := by
    rw [hdf.fderiv]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using mo
  have hz : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → f q = 0 := by
    filter_upwards [continuousAt_snd.tendsto.eventually hzero] with q hq hq0
    simpa only [f, H, hq0, add_zero] using hq
  obtain ⟨delta, hdelta, hsign⟩ := Poincare.Analysis.jyd hf hpos hz
  let D : Set (ℝ × ℝ) := {q | |q.1 - t| < delta ∧ |q.2| < delta}
  have hD : IsOpen D := by
    change IsOpen ({q : ℝ × ℝ | |q.1 - t| < delta} ∩ {q | |q.2| < delta})
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  let W := F '' (F.source ∩ D)
  have hW : IsOpen W := F.isOpen_image_of_subset_source (F.open_source.inter hD) inter_subset_left
  have htD : (t, (0 : ℝ)) ∈ D := by simp [D, hdelta]
  refine ⟨W, hW, ⟨(t, 0), ⟨ht, htD⟩, rfl⟩, ?_, ?_⟩
  · rintro p ⟨q, hq, rfl⟩
    exact F.map_source hq.1
  · rintro p ⟨q, hq, rfl⟩
    rw [F.left_inv hq.1]
    have hs := hsign (q.1 - t) q.2 hq.2.1 hq.2.2
    have he : H (q.1 - t, q.2) = q := by dsimp only [H]; congr 1; ring
    simpa only [f, he, sub_pos, sub_eq_zero, eq_comm, sub_nonneg] using hs
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem uNY
    {alpha beta : ℝ → d6}
    (ha : Ql ℝ ∞ alpha) (hb : Ql ℝ ∞ beta)
    {A B c eta : ℝ} (jh : 0 < eta) (hc : 0 < c)
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A) :
    ∃ epsilon > 0, epsilon < eta ∧
      ∃ (L : d6 ≃L[ℝ] (ℝ × ℝ)) (X : Set ℝ) (h : ℝ → ℝ),
        (∀ z, L z = (inner ℝ (deriv alpha A) z,
          inner ℝ (ajJ (deriv alpha A)) z)) ∧
        IsOpen X ∧ Qk h X ∧ (L (alpha A)).1 ∈ X ∧
        Qs h 0 (L (alpha A)).1 ∧
        ∀ z : d6, (L z).1 ∈ X →
          (z ∈ alpha '' Icc (A - epsilon) A ∪ beta '' Icc B (B + epsilon) ↔
            (L z).2 = h (L z).1) := by
  classical
  obtain ⟨epsilon, hepsilon, fMd, hleft, hright, _, _, _⟩ :=
    oHL ha hb jh hc j6 hreg aks
  have hAE : A - epsilon < A := sub_lt_self _ hepsilon
  have hBE : B < B + epsilon := lt_add_of_pos_right _ hepsilon
  obtain ⟨la, ua, G, L, f, hla, hua, hsource, axV, hL, hm, hGs,
      _, _, hf, r7, himage, htarget, _⟩ :=
    feU ha hAE.le
      (fun t ht => (hleft t ht).1)
  obtain ⟨lb, ub, H, R, g, hlb, hub, aUu, anh, hR, hm', hHs,
      _, _, hg, cZ8, bgY, dAB, _⟩ :=
    feU hb hBE.le
      (fun t ht => (hright t ht).1)
  have hLR : L = R := by
    apply ContinuousLinearEquiv.ext
    funext z
    exact (hL z).trans (hR z).symm
  subst R
  have hI : Icc (A - epsilon) A ⊆ G.source := by
    rw [hsource]
    exact fun t ht => ⟨hla.trans_le ht.1, ht.2.trans_lt hua⟩
  have hJ : Icc B (B + epsilon) ⊆ H.source := by
    rw [aUu]
    exact fun t ht => ⟨hlb.trans_le ht.1, ht.2.trans_lt hub⟩
  have hG : StrictMonoOn G G.source := by
    intro x hx y hy hxy
    simpa only [axV] using hm hx hy hxy
  have hH : StrictMonoOn H H.source := by
    intro x hx y hy hxy
    simpa only [anh] using hm' hx hy hxy
  have hA := hI (right_mem_Icc.mpr hAE.le)
  have hB := hJ (left_mem_Icc.mpr hBE.le)
  have hbase : G A = H B := by rw [axV, anh, j6]
  have oHT : (L (alpha A)).1 = G A := congrArg Prod.fst (r7 A hA)
  have hfg : f (G A) = g (G A) := by
    have heq := congrArg L j6
    rw [r7 A hA, cZ8 B hB, ← hbase] at heq
    exact congrArg Prod.snd heq
  have hta := fK3 ha L G hGs hf r7 hA
  have htb := fK3 hb L H hHs hg cZ8 hB
  have hGa : 0 < deriv G A := by
    have fO := congrArg Prod.fst hta
    simp only [Prod.smul_fst, smul_eq_mul, mul_one] at fO
    rw [← fO, hL]
    exact real_inner_self_pos.mpr hreg
  have hHb : 0 < deriv H B := by
    have fO := congrArg Prod.fst htb
    simp only [Prod.smul_fst, smul_eq_mul, mul_one] at fO
    rw [← fO, hL]
    exact (hright B (left_mem_Icc.mpr hBE.le)).1
  have hz : (L (deriv alpha A)).2 = 0 := by
    rw [hL]
    exact (real_inner_comm _ _).trans (cZ9 _)
  have hz' : (L (deriv beta B)).2 = 0 := by
    rw [aks, map_smul, Prod.smul_snd, smul_eq_mul, hz, mul_zero]
  have hfzero : deriv f (G A) = 0 := by
    have hs := congrArg Prod.snd hta
    simp only [Prod.smul_snd, smul_eq_mul, hz] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left hGa.ne'
  have aLD : deriv g (G A) = 0 := by
    have hs := congrArg Prod.snd htb
    simp only [Prod.smul_snd, smul_eq_mul, hz'] at hs
    rw [hbase]
    exact (mul_eq_zero.mp hs.symm).resolve_left hHb.ne'
  have hdf : Qs f 0 (G A) := by
    rw [← hfzero]
    exact ((hf.contDiffAt (G.open_target.mem_nhds (G.map_source hA))).differentiableAt
      (by simp)).hasDerivAt
  have hdg : Qs g 0 (G A) := by
    rw [← aLD]
    exact ((hg.contDiffAt (H.open_target.mem_nhds (hbase ▸ H.map_source hB))).differentiableAt
      (by simp)).hasDerivAt
  let X := (G.target ∩ H.target) ∩ Ioo (G (A - epsilon)) (H (B + epsilon))
  let h : ℝ → ℝ := (Iic (G A)).piecewise f g
  have hX : IsOpen X := (G.open_target.inter H.open_target).inter isOpen_Ioo
  have hx : G A ∈ X := ⟨⟨G.map_source hA, hbase ▸ H.map_source hB⟩,
    hG (hI (left_mem_Icc.mpr hAE.le)) hA hAE,
    hbase ▸ hH hB (hJ (right_mem_Icc.mpr hBE.le)) hBE⟩
  have hfc : Qk f X := hf.continuousOn.mono (fun _ ht => ht.1.1)
  have hgc : Qk g X := hg.continuousOn.mono (fun _ ht => ht.1.2)
  have hh : Qk h X := by
    apply ContinuousOn.if
    · intro t ht
      have ht0 : t = G A := by
        have ht' := ht.2
        change t ∈ frontier (Iic (G A)) at ht'
        simpa only [frontier_Iic, mem_singleton_iff] using ht'
      simpa only [ht0] using hfg
    · exact hfc.mono inter_subset_left
    · exact hgc.mono inter_subset_left
  have hd : Qs h 0 (G A) :=
    uzW hdf hdg hfg (Iic (G A))
  refine ⟨epsilon, hepsilon, fMd, L, X, h, hL, hX, hh,
    oHT ▸ hx, oHT ▸ hd, ?_⟩
  intro z hzX
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · have hle : G s ≤ G A := hG.monotoneOn (hI hs) hA hs.2
      rw [r7 s (hI hs)]
      exact (piecewise_eq_of_mem (Iic (G A)) f g hle).symm
    · have hge : G A ≤ H t := hbase ▸ hH.monotoneOn hB (hJ ht) ht.1
      rw [cZ8 t (hJ ht)]
      change g (H t) = (Iic (G A)).piecewise f g (H t)
      by_cases hle : H t ≤ G A
      · have ht0 := le_antisymm hle hge
        rw [piecewise_eq_of_mem (Iic (G A)) f g hle, ht0, hfg]
      · exact (piecewise_eq_of_notMem (Iic (G A)) f g hle).symm
  · intro hz
    by_cases hle : (L z).1 ≤ G A
    · have hxI : (L z).1 ∈ Icc (G (A - epsilon)) (G A) := ⟨hzX.2.1.le, hle⟩
      obtain ⟨s, hs, uNZ⟩ := (himage ▸ hxI : (L z).1 ∈ G '' Icc (A - epsilon) A)
      refine Or.inl ⟨s, hs, L.injective ?_⟩
      rw [r7 s (hI hs), uNZ]
      refine Prod.ext rfl ?_
      rw [hz]
      exact (piecewise_eq_of_mem (Iic (G A)) f g hle).symm
    · have hxI : (L z).1 ∈ Icc (H B) (H (B + epsilon)) :=
        ⟨hbase ▸ (le_of_not_ge hle), hzX.2.2.le⟩
      obtain ⟨t, ht, ia3⟩ := (bgY ▸ hxI : (L z).1 ∈ H '' Icc B (B + epsilon))
      refine Or.inr ⟨t, ht, L.injective ?_⟩
      rw [cZ8 t (hJ ht), ia3]
      refine Prod.ext rfl ?_
      rw [hz]
      exact (piecewise_eq_of_notMem (Iic (G A)) f g hle).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Weak Euclidean aPG aOi b9A
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
private theorem uzh
    {u : Plane → ℝ} (huc : Qr u) (hc : Jb u)
    (hzero : ∀ z : Plane, z 0 = 0 → u z = 0) (hu : awB 2 u Half) :
    aLR 2 ((Half).indicator u) Half := by
  have hLp : MemLp ((Half).indicator u) 2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr hu.1
  have hp (i : Fin 2) : MemLp ((Half).indicator (afg 2 i u Half))
      2 volume :=
    (memLp_indicator_iff_restrict ayw.measurableSet).mpr
      (aXW hu i)
  have hw : awB 2 ((Half).indicator u) univ := by
    refine ⟨by simpa only [Measure.restrict_univ] using hLp, fun i => ?_⟩
    refine ⟨(Half).indicator (afg 2 i u Half),
      by simpa only [Measure.restrict_univ] using hp i, ?_⟩
    exact ut8 i huc hzero hu.1
      (aXW hu i)
      (aMo hu i)
  have hzc : Jb ((Half).indicator u) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro z hz
    apply subset_tsupport u
    change u z ≠ 0
    intro huz
    by_cases hzH : z ∈ Half <;> simp [hzH, huz] at hz
  exact usq hw.h8E hzc 0 (fun z hz => by
    apply indicator_of_notMem
    exact not_lt.mpr hz.le)
theorem oCm
    (k : ℕ) (B : apg 2 univ)
    {W V : Set Plane} (hW : IsOpen W) (hWc : Qo (closure W))
    (hV : IsOpen V) (hVc : Qo (closure V)) (hVW : closure V ⊆ W)
    {u f : Plane → ℝ} (huc : Qr u)
    (hzero : ∀ z ∈ W, z 0 = 0 → u z = 0)
    (hu : awB 2 u (W ∩ Half)) (hf : ac4 k 2 f (W ∩ Half))
    (heq : ∀ phi : Plane → ℝ, Ql ℝ ∞ phi → Jb phi →
      tsupport phi ⊆ W ∩ Half →
      (∫ z in W ∩ Half, ∑ i, ∑ j,
        B.a z i j * afg 2 j u (W ∩ Half) z *
          fderiv ℝ phi z (EuclideanSpace.single i 1)) =
        ∫ z in W ∩ Half, f z * phi z) :
    ac4 (k + 2) 2 u (V ∩ Half) := by
  obtain ⟨U, hU, hVU, hUW⟩ :=
    hVc.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hVW)
  have hUc : Qo (closure U) :=
    hWc.of_isClosed_subset isClosed_closure (hUW.trans subset_closure)
  obtain ⟨oF, alb, hc, _, hone, hs⟩ :=
    apg.bzR hUc hW hUW
  let w : Plane → ℝ := fun z => oF z * u z
  let fKQ : Plane → ℝ := (Half).indicator w
  have hwc : Qr w := alb.continuous.mul huc
  have ara (z : Plane) (hz : z 0 = 0) : w z = 0 := by
    by_cases oCu : oF z = 0
    · simp only [w, oCu, zero_mul]
    · rw [show w z = oF z * u z from rfl, hzero z (hs (subset_tsupport oF oCu)) hz,
        mul_zero]
  have hw : awB 2 w Half :=
    (cfe 1 ayw hW
      (ac4.cOY.mpr hu) alb hc hs).aDZ
  have hz0 : aLR 2 fKQ Half :=
    uzh hwc hc.mul_right ara hw
  have hUH : IsOpen (U ∩ Half) := hU.inter ayw
  have hsub : U ∩ Half ⊆ W ∩ Half :=
    inter_subset_inter_left _ (subset_closure.trans hUW)
  have hzu : fKQ =ᵐ[volume.restrict (U ∩ Half)] u := by
    filter_upwards [ae_restrict_mem hUH.measurableSet] with z hz
    simp only [fKQ, indicator_of_mem hz.2, w, hone z (subset_closure hz.1), one_mul]
  have hp (i : Fin 2) : afg 2 i fKQ (U ∩ Half)
      =ᵐ[volume.restrict (U ∩ Half)] afg 2 i u (W ∩ Half) :=
    (gu8 (by norm_num) hUH hzu i).trans
      (fKR (by norm_num) hUH hsub hu i).symm
  have bgZ : ∀ phi : Plane → ℝ, Ql ℝ ∞ phi → Jb phi →
      tsupport phi ⊆ U ∩ Half →
      (∫ z in U ∩ Half, ∑ i, ∑ j,
        B.a z i j * afg 2 j fKQ (U ∩ Half) z *
          fderiv ℝ phi z (EuclideanSpace.single i 1)) =
        ∫ z in U ∩ Half, f z * phi z := by
    intro phi jw hpc hps
    have z8 := Poincare.Analysis.Elliptic.enZ hsub
      (a := B.a) (q := fun j => afg 2 j u (W ∩ Half))
      (fun _ _ => rfl) (fun _ _ _ => rfl) heq phi jw hpc hps
    simp only [Finset.sum_mul] at z8
    rw [← z8]
    apply integral_congr_ae
    filter_upwards [eventually_all.mpr hp] with z hz
    simp only [hz]
  have ero : ac4 (k + 2) 2 fKQ (V ∩ Half) :=
    kTz k B hU hV hVc hVU hz0
      (hf.mono_set (by norm_num) hUH hsub) bgZ
  apply (bu0 (by norm_num) (hV.inter ayw) (v := u) ?_).mp ero
  filter_upwards [ae_restrict_mem (hV.inter ayw).measurableSet] with z hz
  simp only [fKQ, indicator_of_mem hz.2, w,
    hone z (subset_closure (hVU (subset_closure hz.1))), one_mul]
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Complex
open scoped Topology ContDiff BigOperators
namespace PoincareMT.M64.aES
open amO
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin n)
def gu6 (dQ : Qi Target Target)
    (Gamma : Target → Target →L[ℝ] Target →L[ℝ] Target) :
    Target → Target →L[ℝ] Target →L[ℝ] Target := fun y =>
  (ContinuousLinearMap.compL ℝ Target Target Target (fderiv ℝ dQ.symm (dQ y))).comp
      ((Gamma (dQ y)).bilinearComp (fderiv ℝ dQ y) (fderiv ℝ dQ y)) -
    (fderiv ℝ (fderiv ℝ dQ.symm) (dQ y)).bilinearComp
      (fderiv ℝ dQ y) (fderiv ℝ dQ y)
theorem uzb (dQ : Qi Target Target)
    (Gamma : Target → Target →L[ℝ] Target →L[ℝ] Target) (y v w : Target) :
    gu6 dQ Gamma y v w =
      fderiv ℝ dQ.symm (dQ y)
          (Gamma (dQ y) (fderiv ℝ dQ y v) (fderiv ℝ dQ y w)) -
        fderiv ℝ (fderiv ℝ dQ.symm) (dQ y)
          (fderiv ℝ dQ y v) (fderiv ℝ dQ y w) := rfl
def jwx (dQ : Qi Target Target)
    (Gamma : Target → Target →L[ℝ] Target →L[ℝ] Target) (j : Fin n) :
    Target → Target →L[ℝ] Target →L[ℝ] ℝ := fun y =>
  (ContinuousLinearMap.compL ℝ Target Target ℝ (EuclideanSpace.proj j)).comp
    (gu6 dQ Gamma y)
theorem uzc
    (dQ : Qi Target Target)
    (Gamma : Target → Target →L[ℝ] Target →L[ℝ] Target)
    (j : Fin n) (y v w : Target) :
    jwx dQ Gamma j y v w =
      (gu6 dQ Gamma y v w) j := rfl
theorem uzd
    (dQ : Qi Target Target)
    (aaV : Qf ℝ ∞ dQ dQ.source)
    (aMq : Qf ℝ ∞ dQ.symm dQ.target)
    {Gamma : Target → Target →L[ℝ] Target →L[ℝ] Target}
    (ahj : Qf ℝ ∞ Gamma dQ.target) :
    Qf ℝ ∞ (gu6 dQ Gamma) dQ.source := by
  have fcE : Qf ℝ ∞ (fderiv ℝ dQ) dQ.source :=
    aaV.fderiv_of_isOpen dQ.open_source (by simp)
  have oCq : Qf ℝ ∞ (fderiv ℝ dQ.symm) dQ.target :=
    aMq.fderiv_of_isOpen dQ.open_target (by simp)
  have uze : Qf ℝ ∞ (fderiv ℝ (fderiv ℝ dQ.symm)) dQ.target :=
    oCq.fderiv_of_isOpen dQ.open_target (by simp)
  have hG := ahj.comp aaV (fun y hy => dQ.map_source hy)
  have hD := oCq.comp aaV (fun y hy => dQ.map_source hy)
  have hDD := uze.comp aaV (fun y hy => dQ.map_source hy)
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  change ContDiffOn ℝ ∞ (fun y =>
    fderiv ℝ dQ.symm (dQ y)
        (Gamma (dQ y) (fderiv ℝ dQ y v) (fderiv ℝ dQ y w)) -
      fderiv ℝ (fderiv ℝ dQ.symm) (dQ y)
        (fderiv ℝ dQ y v) (fderiv ℝ dQ y w)) dQ.source
  exact (hD.clm_apply ((hG.clm_apply (fcE.clm_apply contDiffOn_const)).clm_apply
    (fcE.clm_apply contDiffOn_const))).sub
      ((hDD.clm_apply (fcE.clm_apply contDiffOn_const)).clm_apply
        (fcE.clm_apply contDiffOn_const))
theorem uyY
    (dQ : Qi Target Target)
    (aaV : Qf ℝ ∞ dQ dQ.source)
    (aMq : Qf ℝ ∞ dQ.symm dQ.target)
    {Gamma : Target → Target →L[ℝ] Target →L[ℝ] Target}
    (ahj : Qf ℝ ∞ Gamma dQ.target) (j : Fin n) :
    Qf ℝ ∞ (jwx dQ Gamma j) dQ.source := by
  have hB := uzd dQ aaV aMq ahj
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  exact (EuclideanSpace.proj j).contDiff.comp_contDiffOn
    ((hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
theorem uzf
    (dQ : Qi Target Target)
    (aaV : Qf ℝ ∞ dQ dQ.source)
    (aMq : Qf ℝ ∞ dQ.symm dQ.target)
    {Gamma : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {H : Plane → Target} {z : Plane} (hH : Qg ℝ 2 H z)
    (hz : H z ∈ dQ.target)
    (heq : -(∑ i : Fin 2, fderiv ℝ (fderiv ℝ H) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      ∑ i : Fin 2, Gamma (H z) (fderiv ℝ H z (EuclideanSpace.single i 1))
        (fderiv ℝ H z (EuclideanSpace.single i 1))) :
    -(∑ i : Fin 2, fderiv ℝ (fderiv ℝ (dQ.symm ∘ H)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      ∑ i : Fin 2, gu6 dQ Gamma (dQ.symm (H z))
        (fderiv ℝ (dQ.symm ∘ H) z (EuclideanSpace.single i 1))
        (fderiv ℝ (dQ.symm ∘ H) z (EuclideanSpace.single i 1)) := by
  have oCr : Qg ℝ 2 dQ.symm (H z) :=
    (aMq.contDiffAt (dQ.open_target.mem_nhds hz)).of_le (by norm_cast)
  have hu : Qg ℝ 2 (dQ.symm ∘ H) z := oCr.comp z hH
  have gu7 : Qg ℝ 2 dQ (dQ.symm (H z)) :=
    (aaV.contDiffAt (dQ.open_source.mem_nhds (dQ.map_target hz))).of_le (by norm_cast)
  have hrec : H =ᶠ[𝓝 z] dQ ∘ (dQ.symm ∘ H) := by
    filter_upwards [hH.continuousAt.preimage_mem_nhds (dQ.open_target.mem_nhds hz)]
      with p hp
    exact (dQ.right_inv hp).symm
  have aPw (v : Plane) : fderiv ℝ H z v =
      fderiv ℝ dQ (dQ.symm (H z)) (fderiv ℝ (dQ.symm ∘ H) z v) := by
    rw [hrec.fderiv_eq, fderiv_comp z (gu7.differentiableAt (by norm_num))
      (hu.differentiableAt (by norm_num))]
    rfl
  have hsum := congrArg (fderiv ℝ dQ.symm (H z)) heq
  simp only [map_neg, map_sum] at hsum
  have hrhs : (∑ i : Fin 2, gu6 dQ Gamma (dQ.symm (H z))
        (fderiv ℝ (dQ.symm ∘ H) z (EuclideanSpace.single i 1))
        (fderiv ℝ (dQ.symm ∘ H) z (EuclideanSpace.single i 1))) =
      (∑ i : Fin 2, fderiv ℝ dQ.symm (H z)
        (Gamma (H z) (fderiv ℝ H z (EuclideanSpace.single i 1))
          (fderiv ℝ H z (EuclideanSpace.single i 1)))) -
      ∑ i : Fin 2, fderiv ℝ (fderiv ℝ dQ.symm) (H z)
        (fderiv ℝ H z (EuclideanSpace.single i 1))
        (fderiv ℝ H z (EuclideanSpace.single i 1)) := by
    simp only [uzb, dQ.right_inv hz, ← aPw,
      Finset.sum_sub_distrib]
  rw [oCs hH oCr, hrhs, ← hsum, map_sum]
  abel
theorem uy0
    (dQ : Qi Target Target)
    (aaV : Qf ℝ ∞ dQ dQ.source)
    (aMq : Qf ℝ ∞ dQ.symm dQ.target)
    {Gamma : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {H : Plane → Target} {z : Plane} (hH : Qg ℝ 2 H z)
    (hz : H z ∈ dQ.target)
    (heq : -(∑ i : Fin 2, fderiv ℝ (fderiv ℝ H) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      ∑ i : Fin 2, Gamma (H z) (fderiv ℝ H z (EuclideanSpace.single i 1))
        (fderiv ℝ H z (EuclideanSpace.single i 1))) (j : Fin n) :
    -(∑ i : Fin 2, (fderiv ℝ (fderiv ℝ (dQ.symm ∘ H)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) j) =
      cz6 (jwx dQ Gamma j) (dQ.symm ∘ H)
        (fun i => bSI i (dQ.symm ∘ H)) z := by
  have h := congrArg (EuclideanSpace.proj j)
    (uzf dQ aaV aMq hH hz heq)
  simpa only [map_neg, map_sum, EuclideanSpace.proj, PiLp.proj_apply,
    cz6, bSI, uzc,
    Function.comp_apply] using h
theorem uzg
    {g : RiemannianMetric n Target} (D : aO g)
    {H : ℂ → Target} {z : ℂ} (hH : Qg ℝ ∞ H z)
    (heq : ahO (amD H) z = bfp D H z (amD H z)) :
    -(fderiv ℝ (fderiv ℝ H) z 1 1 + fderiv ℝ (fderiv ℝ H) z I I) =
      ak2.ajw D (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1) +
        ak2.ajw D (H z) (fderiv ℝ H z I) (fderiv ℝ H z I) := by
  rw [jse hH, k23] at heq
  have h := congrArg (fun v : Fin n → ℂ => (2 : ℂ) • v) heq
  simp only [smul_smul, mul_neg, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul, neg_one_smul] at h
  apply neg_eq_iff_eq_neg.mpr
  ext j
  have hj := congrArg (fun v : Fin n → ℂ => (v j).re) h
  simpa only [aTt, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, EuclideanSpace.proj, PiLp.proj_apply,
    Complex.ofRealCLM_apply, Pi.neg_apply, PiLp.neg_apply,
    Complex.neg_re, Complex.ofReal_re] using hj
theorem uy1
    {g : RiemannianMetric n Target} (D : aO g)
    {H : ℂ → Target} {p : Plane}
    (hH : Qg ℝ ∞ H (aDC p))
    (heq : ahO (amD H) (aDC p) =
      bfp D H (aDC p)
        (amD H (aDC p))) :
    -(∑ i : Fin 2, fderiv ℝ (fderiv ℝ (H ∘ aDC)) p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
      ∑ i : Fin 2, ak2.ajw D (H (aDC p))
        (fderiv ℝ (H ∘ aDC) p (EuclideanSpace.single i 1))
        (fderiv ℝ (H ∘ aDC) p (EuclideanSpace.single i 1)) := by
  have aPw (i : Fin 2) :
      fderiv ℝ (H ∘ aDC) p (EuclideanSpace.single i 1) =
        fderiv ℝ H (aDC p) (if i = 0 then I else 1) := by
    rw [fderiv_comp p (hH.differentiableAt (by simp))
      aDC.differentiableAt,
      show fderiv ℝ aDC p =
        aDC.toContinuousLinearEquiv.toContinuousLinearMap from
          aDC.toContinuousLinearEquiv.fderiv]
    exact congrArg (fderiv ℝ H (aDC p)) (h8D i)
  have h := uzg D hH heq
  simpa only [Fin.sum_univ_two, oCt hH, aPw,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, add_comm] using h
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
structure laV
    (P : oY.ac5 F circumference) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (A : agw (P.flow.metric time) ad9 agM) (r epsilon : ℝ) where
  first : ℝ → P.charts.Point
  second : ℝ → P.charts.Point
  bWC : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ first
  caB : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ second
  jwe : Function.Periodic first c9
  jwf : Function.Periodic second c9
  jwg : aKM P first time
  laW : aKM P second time
  oBI : |aik P.flow (fun y _ => first y) time -
    aik P.flow (fun y _ => ad9 y) time| < epsilon
  oBJ : |aik P.flow (fun y _ => second y) time -
    aik P.flow (fun y _ => agM y) time| < epsilon
  oBK : r / 2 < aik P.flow (fun y _ => first y) time
  oBL : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
    akH P.flow (fun y _ => first y) time alpha beta ≤ r / 2 →
    aNF P.flow (fun y _ => first y) time alpha beta < (3 / 400 : ℝ)
  annulus : agw (P.flow.metric time) first second
  eK5 : annulus.area < A.area + epsilon
variable [T2Space M] [CompactSpace M]
  {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
theorem uxk
    (P : oY.ac5 F circumference)
    {time : ℝ} (htime : time ∈ Icc a b)
    {e : P.charts.Point → W} (he : Qn (𝓡 (n + 1)) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → P.charts.Point}
    (jD : Qd 𝓘(ℝ, W) (𝓡 (n + 1)) ∞ rho U)
    (hre : ∀ p, rho (e p) = p)
    {ad9 agM : ℝ → P.charts.Point}
    (axj : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9) (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A : agw (P.flow.metric time) ad9 agM)
    {r : ℝ} (hr : 0 < r)
    (uj : r ≤ aik P.flow (fun y _ => ad9 y) time)
    (aqn : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
      akH P.flow (fun y _ => ad9 y) time alpha beta ≤ r →
      aNF P.flow (fun y _ => ad9 y) time alpha beta < (1 / 200 : ℝ))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Nonempty (laV P time ad9 agM A r epsilon) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  obtain ⟨aeY, aPB, uxl⟩ := oBE
    P.flow htime he hU heU jD hre axj hp0 (u9.c8W P a5p)
      (half_pos hepsilon)
  obtain ⟨awi, bov, uxm⟩ := oBE
    P.flow htime he hU heU jD hre aTx hp1 (u9.c8W P bku)
      (half_pos hepsilon)
  obtain ⟨aie, jjA, bO1, oBM, dkQ, uxn, atN, uxo⟩ :=
    uxp P htime he hU heU jD hre
      axj hp0 a5p hr uj aqn (lt_min hepsilon aPB)
  obtain ⟨ajd, oBN, bLF, oBO, eqH, laX⟩ :=
    oBH P htime he hU heU jD hre
      aTx hp1 bku (lt_min hepsilon bov)
  have uxq : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 aie :=
    jjA.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have uxr : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ajd :=
    oBN.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  obtain ⟨uxs, oBc⟩ := uxl aie uxq bO1
    (u9.c8W P oBM) (fun x =>
      ⟨(dkQ x).1.trans_le (min_le_right _ _),
        (dkQ x).2.1.trans_le (min_le_right _ _),
        (dkQ x).2.2.trans_le (min_le_right _ _)⟩)
  obtain ⟨uxt, oBd⟩ := uxm ajd uxr bLF
    (u9.c8W P oBO) (fun x =>
      ⟨(eqH x).1.trans_le (min_le_right _ _),
        (eqH x).2.1.trans_le (min_le_right _ _),
        (eqH x).2.2.trans_le (min_le_right _ _)⟩)
  obtain ⟨left, _hleftMap, k6X⟩ :=
    dPJ (fJ0 uxs) A
  obtain ⟨B, _hBMap, uxu⟩ := dPJ left uxt
  have uxv : B.area < A.area + epsilon := by
    rw [uxu, k6X, gtW]
    linarith
  have p8 : 0 ≤ c9 := by unfold c9; positivity
  have uxw : |aik P.flow (fun y _ => ajd y) time -
      aik P.flow (fun y _ => agM y) time| < min epsilon awi :=
    (laX 0 c9 p8 (by simp)).1
  exact ⟨{
    first := aie
    second := ajd
    bWC := jjA
    caB := oBN
    jwe := bO1
    jwf := bLF
    jwg := oBM
    laW := oBO
    oBI := uxn.trans_le (min_le_left _ _)
    oBJ := uxw.trans_le (min_le_left _ _)
    oBK := atN
    oBL := uxo
    annulus := B
    eK5 := uxv }⟩
theorem uxx
    (P : oY.ac5 F circumference)
    {time : ℝ} (htime : time ∈ Icc a b)
    {ad9 agM : ℝ → P.charts.Point}
    (axj : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : Qn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9) (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A : agw (P.flow.metric time) ad9 agM)
    {r : ℝ} (hr : 0 < r)
    (uj : r ≤ aik P.flow (fun y _ => ad9 y) time)
    (aqn : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
      akH P.flow (fun y _ => ad9 y) time alpha beta ≤ r →
      aNF P.flow (fun y _ => ad9 y) time alpha beta < (1 / 200 : ℝ))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Nonempty (laV P time ad9 agM A r epsilon) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Nonempty P.charts.Point := ⟨ad9 0⟩
  obtain ⟨dimension, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 (n + 1)) (M := P.charts.Point)
  obtain ⟨U, rho, hU, heU, jD, hre, _hmin, _huniq⟩ :=
    u9.czj e hemb he hinj
  exact uxk P htime he hU heU jD hre
    axj aTx hp0 hp1 a5p bku A hr uj aqn hepsilon
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff ComplexConjugate Matrix.Norms.Elementwise
namespace Complex
private theorem t6R
    (K : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hK : Ql ℝ ∞ K) (hpos : ∀ z, (K z).PosDef) :
    Ql ℝ ∞ (fun z => cHx (K z)) := by
  have he (i j : Fin 2) : Ql ℝ ∞ (fun z => K z i j) :=
    (contDiff_apply_apply ℝ ℝ i j).comp hK
  have hdet : Ql ℝ ∞ (fun z => (K z).det) := by
    simpa only [Matrix.det_fin_two] using
      ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have yT := hdet.sqrt (fun z => (hpos z).det_pos.ne')
  have hden := ((he 0 0).add (he 1 1)).add
    ((contDiff_const : Ql ℝ ∞ (fun _ : ℂ => (2 : ℝ))).mul yT)
  have cyh (z : ℂ) : 0 < K z 0 0 + K z 1 1 + 2 * Real.sqrt (K z).det := by
    linarith [(hpos z).diag_pos (i := 0), (hpos z).diag_pos (i := 1),
      Real.sqrt_nonneg (K z).det]
  have hnum := (ofRealCLM.contDiff.comp ((he 0 0).sub (he 1 1))).add
    ((ofRealCLM.contDiff.comp
      ((contDiff_const : Ql ℝ ∞ (fun _ : ℂ => (2 : ℝ))).mul (he 0 1))).mul
        (contDiff_const : Ql ℝ ∞ (fun _ : ℂ => I)))
  simpa only [cHx, div_eq_mul_inv] using!
    hnum.mul ((ofRealCLM.contDiff.comp hden).inv
      (fun z => ofReal_ne_zero.mpr (cyh z).ne'))
theorem t6S
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef)
    (L A : ℂ →L[ℝ] ℂ) (hLA : L.comp A = ContinuousLinearMap.id ℝ ℂ)
    (heq : L 1 + I * L I = cHx K * (L 1 - I * L I)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℂ,
      K 0 0 * (A v).re ^ 2 + 2 * K 0 1 * (A v).re * (A v).im +
        K 1 1 * (A v).im ^ 2 = c * ‖v‖ ^ 2 := by
  let w : ℂ := (L 1 - I * L I) / 2
  have hv (v : ℂ) : w * (A v + cHx K * conj (A v)) = v := by
    rw [← orp L (cHx K) heq (A v)]
    exact DFunLike.congr_fun hLA v
  have hw : w ≠ 0 := by
    intro hzero
    have hh := hv 1
    rw [hzero, zero_mul] at hh
    exact zero_ne_one hh
  have hn : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  let d : ℝ := (K 0 0 + K 1 1 + 2 * Real.sqrt K.det) / 4
  have hd : 0 < d := by
    have h0 := hK.diag_pos (i := 0)
    have h1 := hK.diag_pos (i := 1)
    dsimp only [d]
    positivity
  refine ⟨d / ‖w‖ ^ 2, div_pos hd hn, ?_⟩
  intro v
  rw [t6T K hK (A v)]
  have hnorm : ‖v‖ ^ 2 =
      ‖w‖ ^ 2 * ‖A v + cHx K * conj (A v)‖ ^ 2 := by
    calc
      _ = ‖w * (A v + cHx K * conj (A v))‖ ^ 2 :=
        congrArg (fun x : ℂ => ‖x‖ ^ 2) (hv v).symm
      _ = _ := by rw [norm_mul, mul_pow]
  change d * _ = d / ‖w‖ ^ 2 * _
  rw [hnorm]
  field_simp [hn.ne']
theorem tW8
    (K : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hK : Ql ℝ ∞ K) (hpos : ∀ z, (K z).PosDef) (δ : ℝ)
    (hzero : ∀ᶠ z in 𝓝 (0 : ℂ), K z = δ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hout : ∀ z, 1 ≤ ‖z‖ → K z = δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ φ : ℂ ≃ₜ ℂ, Ql ℝ ∞ (φ : ℂ → ℂ) ∧ Ql ℝ ∞ (φ.symm : ℂ → ℂ) ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ z, ‖φ z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      (∀ z, ‖φ z‖ < 1 ↔ ‖z‖ < 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∀ v : ℂ,
        K (φ z) 0 0 * (fderiv ℝ (φ : ℂ → ℂ) z v).re ^ 2 +
          2 * K (φ z) 0 1 * (fderiv ℝ (φ : ℂ → ℂ) z v).re *
            (fderiv ℝ (φ : ℂ → ℂ) z v).im +
          K (φ z) 1 1 * (fderiv ℝ (φ : ℂ → ℂ) z v).im ^ 2 = c * ‖v‖ ^ 2 := by
  let μ : ℂ → ℂ := fun z => cHx (K z)
  have hiso : cHx (δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    simp [cHx]
  have hμzero : ∀ᶠ z in 𝓝 (0 : ℂ), μ z = 0 := by
    filter_upwards [hzero] with z hz
    exact (congrArg cHx hz).trans hiso
  have t6U (z : ℂ) (hz : 1 ≤ ‖z‖) : μ z = 0 :=
    (congrArg cHx (hout z hz)).trans hiso
  obtain ⟨f, hf, hfi, hf0, hf1, hclosed, hopen, heq⟩ :=
    t6L μ (t6R K hK hpos)
      hμzero t6U (fun z => t6V (K z) (hpos z))
  refine ⟨f.symm, hfi, hf, ?_, ?_, ?_, ?_, ?_⟩
  · exact f.symm_apply_eq.mpr hf0.symm
  · exact f.symm_apply_eq.mpr hf1.symm
  · intro z
    simpa only [f.apply_symm_apply] using (hclosed (f.symm z)).symm
  · intro z
    simpa only [f.apply_symm_apply] using (hopen (f.symm z)).symm
  · intro z hz
    have hin : ‖f.symm z‖ ≤ 1 := (hclosed (f.symm z)).mp (by simpa using hz)
    have hLA : (fderiv ℝ (f : ℂ → ℂ) (f.symm z)).comp
        (fderiv ℝ (f.symm : ℂ → ℂ) z) = ContinuousLinearMap.id ℝ ℂ := by
      have hh := fderiv_comp z (hf.differentiable (by simp)).differentiableAt
        (hfi.differentiable (by simp)).differentiableAt
      simpa only [Function.comp_def, f.apply_symm_apply, fderiv_fun_id] using hh.symm
    exact t6S (K (f.symm z)) (hpos _) _ _ hLA
      (heq _ hin)
end Complex
end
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
theorem uao
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    eMF P c p (t, x) ∈
      eMD (a := a) (b := b) p := by
  exact ⟨ht, (chartAt (Qa ℝ (Fin n)) p).map_source hx,
    oY.aDl P.flow c hc (Ioo_subset_Icc_self ht) x⟩
theorem os8 [T2Space M]
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    eME F p (eMF P c p (t, x)) =
      bWr P c p 1 t x := by
  unfold eME
  dsimp only [eMF]
  rw [h6E P c hc p ht hx,
    os9 P c hc p ht hx]
  exact (uaZ P c hc p ht hx).symm
theorem ua0 [T2Space M]
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    gtP F p (eMF P c p (t, x)) =
      ajm P.flow c t x + abB P.flow c t x := by
  unfold gtP
  rw [os8 P c hc p ht hx]
  dsimp only [eMF]
  rw [h6E P c hc p ht hx]
  dsimp only [bft]
  rw [← ua3 P c hc p (Ioo_subset_Icc_self ht) hx]
  exact (ua4 P c hc p ht hx).symm
theorem osS [T2Space M]
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qs (fun r => bft P c p (r, x))
      (d6m F p (eMF P c p (t, x))) t := by
  have hq := k6h P c hc p ht hx
  have hv := oY.czh P.flow c hc ht x
  have hu := uaP P c hc ht x
  have hprod := (hasDerivAt_id t).prodMk (hq.prodMk (hv.prodMk hu))
  apply hprod.congr_deriv
  unfold d6m
  rw [os8 P c hc p ht hx,
    ua0 P c hc p ht hx]
  dsimp only [eMF]
  rw [h6E P c hc p ht hx,
    os9 P c hc p ht hx]
  simp only [bft, add_comm]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
noncomputable def dAa {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (p : M) : ℕ → ℝ → ℝ → Qa ℝ (Fin n) × ℝ
  | 0, t, x => ((chartAt (Qa ℝ (Fin n)) p) (c x t).1, t)
  | j + 1, t, x => (bWr P c p j t x,
      (P.flow.metric t).inner (c x t) (cao P.flow c j t x)
        (P.charts.aWi (c x t)))
noncomputable def fJY (F : bY n M (Icc a b)) (p : M) :
    (j : ℕ) → (ℝ × (Fin (j + 2) → EuclideanSpace ℝ (Fin n) × ℝ)) →
      EuclideanSpace ℝ (Fin n) × ℝ
  | 0, z => (z.1 • (z.2 1).1, 0)
  | j + 1, z =>
      let q := z.2 ⟨0, by omega⟩
      let S := z.2 ⟨1, by omega⟩
      let Y := z.2 ⟨j + 1, by omega⟩
      let H := z.2 ⟨j + 2, by omega⟩
      (z.1 • H.1 - M04.axl (F.connection q.2)
        (chartAt (EuclideanSpace ℝ (Fin n)) p) q.1 (z.1 • S.1) Y.1,
        z.1 * H.2)
noncomputable def gtO (F : bY n M (Icc a b)) (p : M)
    (z : Fin 3 → Qa ℝ (Fin n) × ℝ) : ℝ :=
  -(fd9 F p ((z 0).2, (z 0).1) (z 1).1 (z 1).1 +
    bAd F p ((z 0).2, (z 0).1) (z 2).1 (z 2).1 + (z 2).2 ^ 2)
def h6C (p : M) (j : ℕ) :
    Set (ℝ × (Fin (j + 2) → Qa ℝ (Fin n) × ℝ)) :=
  {z | (z.2 0).2 ∈ Ioo a b ∧
    (z.2 0).1 ∈ (chartAt (Qa ℝ (Fin n)) p).target}
def juf (p : M) : Set (Fin 3 → Qa ℝ (Fin n) × ℝ) :=
  {z | (z 0).2 ∈ Ioo a b ∧ (z 0).1 ∈ (chartAt (Qa ℝ (Fin n)) p).target}
omit [Qe (𝓡 n) ∞ M] in
theorem uaF (p : M) (j : ℕ) :
    IsOpen (h6C (n := n) (a := a) (b := b) p j) := by
  exact (isOpen_Ioo.preimage (by fun_prop)).inter
    ((chartAt (EuclideanSpace ℝ (Fin n)) p).open_target.preimage (by fun_prop))
omit [Qe (𝓡 n) ∞ M] in
theorem uaG (p : M) :
    IsOpen (juf (n := n) (a := a) (b := b) p) := by
  exact (isOpen_Ioo.preimage (by fun_prop)).inter
    ((chartAt (EuclideanSpace ℝ (Fin n)) p).open_target.preimage (by fun_prop))
theorem uaH [T2Space M] (p : M) (j : ℕ) :
    Qf ℝ ∞ (fJY F p j)
      (h6C (a := a) (b := b) p j) := by
  cases j with
  | zero =>
    have h : Ql ℝ ∞ (fJY F p 0) := by
      unfold fJY
      fun_prop
    exact h.contDiffOn
  | succ j =>
    intro z hz
    have u7 : Qg ℝ ∞
        (fun w : ℝ × (Fin (j + 1 + 2) → Qa ℝ (Fin n) × ℝ) =>
          ((w.2 0).2, (w.2 0).1)) z := by fun_prop
    have ahj := (oY.h6v F p).contDiffAt
      (prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2)
        ((chartAt (Qa ℝ (Fin n)) p).open_target.mem_nhds hz.2))
    have hcoeff := ahj.comp (f := fun w :
      ℝ × (Fin (j + 1 + 2) → Qa ℝ (Fin n) × ℝ) =>
        ((w.2 0).2, (w.2 0).1)) z u7
    apply ContDiffAt.contDiffWithinAt
    unfold fJY
    dsimp only
    fun_prop
theorem uaI (p : M) :
    Qf ℝ ∞ (gtO F p)
      (juf (a := a) (b := b) p) := by
  intro z hz
  have u7 : Qg ℝ ∞
      (fun w : Fin 3 → Qa ℝ (Fin n) × ℝ => ((w 0).2, (w 0).1)) z := by
    fun_prop
  have iJ := (isOpen_Ioo.prod (chartAt (Qa ℝ (Fin n)) p).open_target).mem_nhds
    (show ((z 0).2, (z 0).1) ∈ Ioo a b ×ˢ
      (chartAt (Qa ℝ (Fin n)) p).target from hz)
  have d7 := ((gtQ F p).contDiffAt iJ).comp z u7
  have asQ := ((otb F p).contDiffAt iJ).comp z u7
  apply ContDiffAt.contDiffWithinAt
  unfold gtO
  fun_prop
theorem k58 [T2Space M] {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) (j : ℕ) {t x : ℝ}
    (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qg ℝ ∞ (dAa P c p j t) x := by
  let := P.charts.chartedSpace
  have hbase : Qr (fun y => (c y t).1) :=
    continuous_fst.comp (hc.wA_regular t (Ioo_subset_Icc_self ht)).continuous
  have hU := (chartAt (Qa ℝ (Fin n)) p).open_source.preimage hbase
  cases j with
  | zero =>
    have hpos := (fd8 P c hc p ht hx).snd.fst
    exact (hpos.comp x (contDiffAt_const.prodMk contDiffAt_id)).prodMk contDiffAt_const
  | succ j =>
    have aPC :=
      ((Proofs.M09.cP9 p).comp
        (otf P c hc ht j).contMDiffOn
        (fun y (hy : y ∈ (fun y => (c y t).1) ⁻¹'
          (chartAt (Qa ℝ (Fin n)) p).source) => hy)).contDiffOn.snd
    have aaL := juj c hc j
    have hunit :=
      (oY.ck1 P).c8V.comp_contMDiffOn hc.aoa
    have aJ1 := (oY.clf P.flow c hc.aoa
      (fun z => cao P.flow c j z.2 z.1)
      (fun z => P.charts.aWi (c z.1 z.2)) aaL hunit).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
    exact (aPC.contDiffAt (hU.mem_nhds hx)).prodMk aJ1.contDiffAt
theorem ubc [T2Space M] {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) {t : ℝ} (ht : t ∈ Ioo a b) (j : ℕ) (x : ℝ) :
    Qs (fun y => (P.flow.metric t).inner (c y t)
      (cao P.flow c j t y) (P.charts.aWi (c y t)))
      (oc P.flow c t x * (P.flow.metric t).inner (c x t)
        (cao P.flow c (j + 1) t x) (P.charts.aWi (c x t))) x := by
  let := P.charts.chartedSpace
  have hP := oY.ck1 P
  have aak := (hc.wA_regular t (Ioo_subset_Icc_self ht) x).mdifferentiableAt (by norm_num)
  have hunit := (hP.c8V (c x t)).mdifferentiableAt (by simp)
  have nQ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent
      (fun y => (⟨c y t, cao P.flow c j t y⟩ :
        Qq (𝓡 (n + 1)) P.charts.Point)) x := by
    simpa only [Function.comp_def, id_eq] using
      ((juj c hc j).comp_contMDiff
        (contDiff_id.prodMk contDiff_const).contMDiff
        (fun _ => ⟨mem_univ _, ht⟩)).mdifferentiableAt (by simp) (x := x)
  have aum : adf (P.flow.connection t)
      (fun y => c y t) (fun y => P.charts.aWi (c y t)) x = 0 := by
    rw [oY.dOt (P.flow.connection t) aak P.charts.aWi hunit]
    exact hP.fHz t (c x t) _
  have hp := oY.bSs (P.flow.connection t) aak nQ (hunit.comp x aak)
  apply hp.congr_deriv
  rw [aum, ote c hc (Ioo_subset_Icc_self ht)]
  simp only [map_zero, add_zero, map_smul, smul_apply, smul_eq_mul]
theorem uaB [T2Space M] {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) (j : ℕ) {t x : ℝ}
    (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qs (dAa P c p j t)
      (fJY F p j
        (oc P.flow c t x, fun l => dAa P c p l t x)) x := by
  cases j with
  | zero =>
    exact (gtR P c hc p (Ioo_subset_Icc_self ht) hx).prodMk
      (hasDerivAt_const x t)
  | succ j =>
    exact (otd P c hc p ht hx j).prodMk
      (ubc P c hc ht j x)
theorem uaC {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    gtO F p (fun l => dAa P c p l t x) =
      -(ajm P.flow c t x + abB P.flow c t x) := by
  unfold gtO
  dsimp only [dAa]
  change -(fd9 F p _
    (mfderiv (𝓡 n) (𝓡 n) _ _ (P.charts.split _ (afv P.flow c t x)).1)
    (mfderiv (𝓡 n) (𝓡 n) _ _ (P.charts.split _ (afv P.flow c t x)).1) +
    bAd F p _
      (mfderiv (𝓡 n) (𝓡 n) _ _ (P.charts.split _ (adK P.flow c t x)).1)
      (mfderiv (𝓡 n) (𝓡 n) _ _ (P.charts.split _ (adK P.flow c t x)).1) +
    ((P.flow.metric t).inner _ (adK P.flow c t x) (P.charts.aWi _)) ^ 2) = _
  rw [otg F p ht hx, gtN F p t hx]
  exact congrArg Neg.neg (osY P c t x).symm
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.ak2
open amO atB
private theorem omq {E : Type*} [Qj E]
    [Qu ℝ E] (G : E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ) (v : E) :
    (Real.sqrt (G (a • v) (a • v)))⁻¹ • (a • v) =
      (a / |a|) • ((Real.sqrt (G v v))⁻¹ • v) := by
  have hs : Real.sqrt (G (a • v) (a • v)) = |a| * Real.sqrt (G v v) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show a * (a * G v v) = a ^ 2 * G v v by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  rw [hs, smul_smul, smul_smul]
  congr 1
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring
theorem omk {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    {c : ℝ → Qa ℝ (Fin n)} {f : ℝ → ℝ} {t : ℝ}
    (hc : Qg ℝ 2 c (f t)) (hv : deriv c (f t) ≠ 0)
    (hf : Qg ℝ 1 f t) :
    Qg ℝ 1 (fun s =>
      (Real.sqrt (g.inner (c (f s)) (deriv c (f s)) (deriv c (f s))))⁻¹ •
        deriv c (f s)) t := by
  have hV : Qg ℝ 1 (fun s => deriv c (f s)) t :=
    ((hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).comp t hf
  have hcf : Qg ℝ 1 (fun s => c (f s)) t :=
    (hc.of_le (by norm_num)).comp t hf
  have hG : Qg ℝ 1 (fun s => g.jd (c (f s))) t :=
    ((g.afL _).of_le (by simp)).comp t hcf
  have hpos : 0 < g.inner (c (f t)) (deriv c (f t)) (deriv c (f t)) :=
    g.pos _ _ hv
  exact ((((hG.clm_apply hV).clm_apply hV).sqrt hpos.ne').inv
    (Real.sqrt_pos.mpr hpos).ne').smul hV
theorem omj {n : ℕ}
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : Even m)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (xg : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      aEQ H r z = z ^ m • Q z)
    (hF : ContinuousOn
      (fun z => bdK (g.jd (H z)) (Q z))
      (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hunit : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := (bdK (g.jd (H z)) (Q z)).1
      g.inner (H z) T T = 1)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    (hc : ContDiffAt ℝ 2 c (f 0)) (hc0 : deriv c (f 0) ≠ 0)
    (hf : ContDiff ℝ 1 f) (hmono : Monotone f ∨ Antitone f)
    (aak : ∀ᶠ t : ℝ in 𝓝 0, H (t : ℂ) = c (f t)) :
    let T := fun t : ℝ =>
      (bdK (g.jd (H (t : ℂ))) (Q (t : ℂ))).1
    let U := fun t : ℝ =>
      (Real.sqrt (g.inner (c (f t)) (deriv c (f t)) (deriv c (f t))))⁻¹ • deriv c (f t)
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), T t = ε • U t) ∧ ContDiffAt ℝ 1 T 0 := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let A := fun t : ℝ => aM2 (Q (t : ℂ))
  let T := fun t : ℝ =>
    (bdK (g.jd (H (t : ℂ))) (Q (t : ℂ))).1
  let U := fun t : ℝ =>
    (Real.sqrt (g.inner (c (f t)) (deriv c (f t)) (deriv c (f t))))⁻¹ • deriv c (f t)
  have hTc : ContinuousAt T 0 := by
    have hreal : ContinuousOn T (Ioo (-r) r) :=
      hF.fst.comp continuous_ofReal.continuousOn (fun t ht => by
        refine ⟨mem_closedBall_zero_iff.mpr ?_, by simp⟩
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_lt.mpr ⟨ht.1, ht.2⟩).le)
    exact hreal.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hr⟩)
  have hU : ContDiffAt ℝ 1 U 0 :=
    omk g hc hc0 hf.contDiffAt
  have iJ : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ < r :=
    continuous_ofReal.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  have hcd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ c (f t) :=
    hf.continuous.continuousAt.eventually ((hc.eventually (by norm_num)).mono
      (fun _ ht => ht.differentiableAt (by norm_num)))
  have z8 : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 →
      deriv f t ≠ 0 ∧ (deriv f t / |deriv f t|) • U t = T t := by
    filter_upwards [iJ, hcd, aak.eventually_nhds] with t ht hct hXh htn
    have hK : (t : ℂ) ∈ K := ⟨mem_closedBall_zero_iff.mpr ht.le, by simp⟩
    have hD := hct.hasDerivAt.scomp t (hf.differentiable one_ne_zero t).hasDerivAt
    have hce : (fun s : ℝ => H (s : ℂ)) =ᶠ[𝓝 t] c ∘ f := hXh
    have hdiam := (h4p hH ht).congr_of_eventuallyEq hce.symm
    have adD := hD.unique hdiam
    let L := fderivWithin ℝ H K (t : ℂ)
    have hreal : aM2 (aEQ H r (t : ℂ)) = L 1 := by
      simpa only [amD, L.fderiv, L, aEQ, K] using
        (b97 L 0).1
    rw [xg (t : ℂ) hK, (fdH _ _).1] at hreal
    simp only [← Complex.ofReal_pow, ofReal_re, ofReal_im, zero_smul, add_zero] at hreal
    have hfac : deriv f t • deriv c (f t) = t ^ m • A t := adD.trans hreal.symm
    have hA : A t ≠ 0 := by
      intro hz
      have hh := hunit (t : ℂ) hK
      change g.inner (H (t : ℂ))
        ((Real.sqrt (g.inner (H (t : ℂ)) (A t) (A t)))⁻¹ • A t)
        ((Real.sqrt (g.inner (H (t : ℂ)) (A t) (A t)))⁻¹ • A t) = 1 at hh
      simp only [hz, smul_zero, map_zero] at hh
      exact zero_ne_one hh
    have hb : 0 < t ^ m := hm.pow_pos htn
    have hd : deriv f t ≠ 0 := by
      intro hd
      rw [hd, zero_smul] at hfac
      exact (smul_ne_zero hb.ne' hA) hfac.symm
    refine ⟨hd, ?_⟩
    have hnorm := congrArg (fun v =>
      (Real.sqrt (g.inner (H (t : ℂ)) v v))⁻¹ • v) hfac
    change (Real.sqrt (g.jd (H (t : ℂ))
      (deriv f t • deriv c (f t)) (deriv f t • deriv c (f t))))⁻¹ •
        (deriv f t • deriv c (f t)) =
      (Real.sqrt (g.jd (H (t : ℂ))
        (t ^ m • A t) (t ^ m • A t)))⁻¹ • (t ^ m • A t) at hnorm
    rw [omq, omq,
      abs_of_pos hb, div_self hb.ne', one_smul] at hnorm
    change (deriv f t / |deriv f t|) •
      ((Real.sqrt (g.inner (H (t : ℂ)) (deriv c (f t)) (deriv c (f t))))⁻¹ •
        deriv c (f t)) = T t at hnorm
    have hvalue : H (t : ℂ) = c (f t) := hce.self_of_nhds
    dsimp only [U]
    rw [← hvalue]
    exact hnorm
  obtain ⟨ε, hε, hsign⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ t, deriv f t ≠ 0 → deriv f t / |deriv f t| = ε := by
    rcases hmono with hm | hm
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro t ht
      rw [abs_of_pos (lt_of_le_of_ne hm.deriv_nonneg (Ne.symm ht)), div_self ht]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro t ht
      rw [abs_of_neg (lt_of_le_of_ne hm.deriv_nonpos ht), div_neg, div_self ht]
  have h4Q : T =ᶠ[𝓝[≠] (0 : ℝ)] fun t => ε • U t := by
    filter_upwards [z8.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htn
    obtain ⟨hd, he⟩ := ht htn
    rw [hsign t hd] at he
    exact he.symm
  have hεU : ContinuousAt (fun t => ε • U t) 0 :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => ε) 0).smul hU.continuousAt
  have hzero : T 0 = ε • U 0 := tendsto_nhds_unique_of_eventuallyEq
    (hTc.tendsto.mono_left nhdsWithin_le_nhds)
    (hεU.tendsto.mono_left nhdsWithin_le_nhds) h4Q
  have heq : T =ᶠ[𝓝 (0 : ℝ)] fun t => ε • U t := by
    filter_upwards [z8] with t ht
    by_cases ht0 : t = 0
    · simpa only [ht0] using hzero
    · obtain ⟨hd, he⟩ := ht ht0
      rw [hsign t hd] at he
      exact he.symm
  have tTv : ContDiffAt ℝ 1 (fun t => ε • U t) 0 :=
    (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => ε) 0).smul hU
  exact ⟨ε, hε, heq, tTv.congr_of_eventuallyEq heq⟩
end PoincareMT.ak2
namespace PoincareMT.aAy
open amO atB ak2
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Complex InnerProductSpace
open scoped Topology ContDiff Laplacian
namespace PoincareMT.ak2
open amO atB
private theorem omf {n : ℕ}
    {G : ℂ → Qa ℝ (Fin n)} {z : ℂ}
    (hG : Qg ℝ ∞ G z) :
    ahO (amD G) z =
      (2 : ℂ)⁻¹ • aTt (Δ G z) := by
  simpa only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    using jse hG
private theorem tSP {n : ℕ}
    {G : ℂ → Qa ℝ (Fin n)} {psi : ℂ → ℂ} {z : ℂ}
    (hG : Qg ℝ ∞ G (psi z)) (aad : Qg ℂ ∞ psi z) :
    Δ (G ∘ psi) z = ‖deriv psi z‖ ^ 2 • Δ G (psi z) := by
  have hGR : Qg ℝ ∞ (G ∘ psi) z := hG.comp z (aad.restrict_scalars ℝ)
  have hgd : Qm ℝ (amD G) (psi z) := by
    have hD : Qg ℝ 1 (fderiv ℝ G) (psi z) :=
      hG.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    exact ((aTt.contDiff.contDiffAt.comp _
      (hD.clm_apply contDiffAt_const)).sub
        ((aTt.contDiff.contDiffAt.comp _
          (hD.clm_apply contDiffAt_const)).const_smul I)).differentiableAt one_ne_zero
  have hpd : Qm ℂ (deriv psi) z := by
    have hh : Qg ℂ 1 (fun w => fderiv ℂ psi w 1) z :=
      (aad.fderiv_right (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const
    simpa only [fderiv_apply_one_eq_deriv] using hh.differentiableAt one_ne_zero
  have jsf := (aad.differentiableAt (by simp)).hasDerivAt
  have k2Q : ∀ᶠ w in 𝓝 z, Qm ℝ G (psi w) :=
    aad.continuousAt.eventually (((hG.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually
      (by simp)).mono (fun _ hw => hw.differentiableAt one_ne_zero))
  have tSQ : ∀ᶠ w in 𝓝 z, Qm ℂ psi w :=
    ((aad.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ hw => hw.differentiableAt one_ne_zero)
  have aaL : amD (G ∘ psi) =ᶠ[𝓝 z]
      fun w => deriv psi w • amD G (psi w) := by
    filter_upwards [k2Q, tSQ] with w hw hp
    exact k18 hw hp.hasDerivAt
  have hbar : ahO (amD (G ∘ psi)) z =
      ahO (fun w => deriv psi w • amD G (psi w)) z :=
    congrArg bfo aaL.fderiv_eq
  change ahO (amD (G ∘ psi)) z =
    ahO (fun w => deriv psi w • (amD G ∘ psi) w) z at hbar
  rw [ok5 (hpd.restrictScalars ℝ)
      (hgd.comp z (jsf.differentiableAt.restrictScalars ℝ)),
    k19 hpd, zero_smul, zero_add,
    ok4 hgd jsf,
    omf hGR, omf hG] at hbar
  have hs : deriv psi z * star (deriv psi z) = (‖deriv psi z‖ ^ 2 : ℝ) := by
    change deriv psi z * (starRingEnd ℂ) (deriv psi z) = (‖deriv psi z‖ ^ 2 : ℝ)
    simpa only [ofReal_pow] using Complex.mul_conj' (deriv psi z)
  rw [smul_smul, hs] at hbar
  have hh := congrArg (fun q : Fin n → ℂ => (2 : ℂ) • q) hbar
  simp only [smul_smul] at hh
  have htwo : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  have dy0 : (2 : ℂ) * ((‖deriv psi z‖ ^ 2 : ℝ) * (2 : ℂ)⁻¹) =
      (‖deriv psi z‖ ^ 2 : ℝ) := by
    rw [mul_left_comm, htwo, mul_one]
  rw [htwo, one_smul, dy0] at hh
  ext i
  have hi := congrArg (fun q : Fin n → ℂ => (q i).re) hh
  change (((Δ (G ∘ psi) z) i : ℝ) : ℂ).re =
    (((‖deriv psi z‖ ^ 2 : ℝ) : ℂ) * (((Δ G (psi z)) i : ℝ) : ℂ)).re at hi
  simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    PiLp.smul_apply, smul_eq_mul] using hi
theorem tSR {f : ℂ → ℝ} {psi : ℂ → ℂ} {z : ℂ}
    (hf : Qg ℝ ∞ f (psi z)) (aad : Qg ℂ ∞ psi z) :
    Δ (f ∘ psi) z = ‖deriv psi z‖ ^ 2 * Δ f (psi z) := by
  let v := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let J : ℝ →L[ℝ] Qa ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hJ : Qg ℝ ∞ (J ∘ f) (psi z) := J.contDiff.contDiffAt.comp _ hf
  have hh := tSP hJ aad
  change Δ (J ∘ (f ∘ psi)) z = ‖deriv psi z‖ ^ 2 • Δ (J ∘ f) (psi z) at hh
  rw [((hf.comp z (aad.restrict_scalars ℝ)).of_le
      (WithTop.coe_le_coe.mpr le_top)).laplacian_CLM_comp_left,
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).laplacian_CLM_comp_left] at hh
  have hi := congrArg (fun w : Qa ℝ (Fin 1) => w 0) hh
  simpa only [Function.comp_apply, J, v, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_true, mul_one] using hi
theorem tSS
    {lambda b5l : ℂ → ℝ} {psi : ℂ → ℂ} {z : ℂ}
    (aaY : Qg ℝ ∞ lambda (psi z)) (hpos : 0 < lambda (psi z))
    (aad : AnalyticAt ℂ psi z) (hne : deriv psi z ≠ 0)
    (heq : b5l =ᶠ[𝓝 z] fun w => lambda (psi w) * ‖deriv psi w‖ ^ 2) :
    Δ (fun w => Real.log (b5l w)) z =
      ‖deriv psi z‖ ^ 2 * Δ (fun w => Real.log (lambda w)) (psi z) := by
  have hlog : Qg ℝ ∞ (fun w => Real.log (lambda w)) (psi z) :=
    aaY.log hpos.ne'
  have ai3 : HarmonicAt (fun w => Real.log ‖deriv psi w‖) z :=
    aad.deriv.harmonicAt_log_norm hne
  have tST : ∀ᶠ w in 𝓝 z, lambda (psi w) ≠ 0 :=
    (aaY.continuousAt.comp aad.continuousAt).eventually_ne hpos.ne'
  have fI7 : ∀ᶠ w in 𝓝 z, deriv psi w ≠ 0 :=
    aad.deriv.continuousAt.eventually_ne hne
  have hB8 : (fun w => Real.log (b5l w)) =ᶠ[𝓝 z]
      fun w => Real.log (lambda (psi w)) + 2 * Real.log ‖deriv psi w‖ := by
    filter_upwards [heq, tST, fI7] with w hw hL hD
    rw [hw, Real.log_mul hL (pow_ne_zero 2 (norm_ne_zero_iff.mpr hD)), Real.log_pow]
    norm_num
  have hsum := ((hlog.comp z (aad.contDiffAt.restrict_scalars ℝ)).of_le
    (WithTop.coe_le_coe.mpr le_top)).laplacian_add (ai3.1.const_smul (2 : ℝ))
  change Δ (fun w => Real.log (lambda (psi w)) + 2 * Real.log ‖deriv psi w‖) z =
    Δ ((fun w => Real.log (lambda w)) ∘ psi) z +
      Δ (fun w => 2 * Real.log ‖deriv psi w‖) z at hsum
  have hmul := laplacian_smul (2 : ℝ) ai3.1
  change Δ (fun w => 2 * Real.log ‖deriv psi w‖) z =
    2 * Δ (fun w => Real.log ‖deriv psi w‖) z at hmul
  rw [(laplacian_congr_nhds hB8).self_of_nhds, hsum, hmul,
    ai3.2.self_of_nhds, Pi.zero_apply, mul_zero, add_zero]
  exact tSR hlog aad.contDiffAt
theorem tSU {psi : ℂ → ℂ} {z p : ℂ}
    (aad : Qs psi p z) : (fderiv ℝ psi z).det = ‖p‖ ^ 2 := by
  have hd := aad.hasFDerivAt.restrictScalars ℝ
  have hcol (v : ℂ) : fderiv ℝ psi z v = v * p := by
    simpa only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      congrArg (fun D : ℂ →L[ℝ] ℂ => D v) hd.fderiv
  change LinearMap.det (fderiv ℝ psi z).toLinearMap = _
  rw [← LinearMap.det_toMatrix orthonormalBasisOneI.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, orthonormalBasisOneI_repr_apply,
    coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change (fderiv ℝ psi z 1).re * (fderiv ℝ psi z I).im -
    (fderiv ℝ psi z I).re * (fderiv ℝ psi z 1).im = _
  rw [hcol, hcol, one_mul, I_mul_re, I_mul_im, Complex.sq_norm, Complex.normSq_apply]
  ring
end PoincareMT.ak2
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Metric Complex MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.ak2
open amO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem tSy (D : aO g)
    {H W : ℂ → Qa ℝ (Fin n)} {a : ℂ → ℝ} {z : ℂ}
    (ha : Qm ℝ a z) (hW : Qm ℝ W z) (v : ℂ) :
    awK D H (fun w => a w • W w) z v =
      fderiv ℝ a z v • W z + a z • awK D H W z v := by
  rw [awK, fderiv_fun_smul ha hW]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_smul, awK]
  module
theorem oma (D : aO g)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {z : ℂ}
    (hH : ContDiffAt ℝ ∞ H z)
    (hpos : 0 < g.inner (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1))
    (abP : ∀ᶠ w in 𝓝 z,
      g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w 1) =
        g.inner (H w) (fderiv ℝ H w I) (fderiv ℝ H w I) ∧
      g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w I) = 0) :
    let lam := fun w => g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w 1)
    let F := fun w => bdK (g.jd (H w))
      (amD H w)
    g.inner (H z) (awK D H (fun w => (F w).1) z 1) (F z).2 =
      -fderiv ℝ (fun w => Real.log (lam w)) z I / 2 := by
  let X := fun w => fderiv ℝ H w 1
  let Y := fun w => fderiv ℝ H w I
  let lam := fun w => g.inner (H w) (X w) (X w)
  let a := fun w => (Real.sqrt (lam w))⁻¹
  let F := fun w => bdK (g.jd (H w))
    (amD H w)
  have hHd := hH.differentiableAt (by simp)
  have hD := (hH.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hX : DifferentiableAt ℝ X z := hD.clm_apply (differentiableAt_const 1)
  have hY : DifferentiableAt ℝ Y z := hD.clm_apply (differentiableAt_const I)
  have hG : DifferentiableAt ℝ (fun w => g.jd (H w)) z :=
    ((g.afL (H z)).differentiableAt (by simp)).comp z hHd
  have aq3 : DifferentiableAt ℝ lam z := (hG.clm_apply hX).clm_apply hX
  have ha : DifferentiableAt ℝ a z := (aq3.sqrt hpos.ne').inv
    (Real.sqrt_pos.mpr hpos).ne'
  have hF1 : (fun w => (F w).1) = fun w => a w • X w := by
    funext w
    simp only [F, bdK, (b97 H w).1,
      (b97 H w).2]
    rfl
  have hF2 : (fun w => (F w).2) = fun w => a w • Y w := by
    funext w
    simp only [F, bdK, (b97 H w).1,
      (b97 H w).2]
    rfl
  have mD : g.inner (H z) (X z) (Y z) = 0 := abP.self_of_nhds.2
  have hzero : (fun w => g.inner (H w) (X w) (Y w)) =ᶠ[𝓝 z] fun _ => 0 :=
    abP.mono fun _ hw => hw.2
  have c9z : fderiv ℝ (fun w => g.inner (H w) (X w) (Y w)) z 1 = 0 := by
    rw [hzero.fderiv_eq, fderiv_const_apply, zero_apply]
  have d7 := d2S D hHd hX hY 1
  rw [c9z] at d7
  have hnorm := d2S D hHd hX hX I
  change fderiv ℝ lam z I = _ at hnorm
  rw [g.symm (H z) (X z)] at hnorm
  have htorsion : awK D H Y z 1 =
      awK D H X z I := by
    change awK D H (fun w => fderiv ℝ H w I) z 1 =
      awK D H (fun w => fderiv ℝ H w 1) z I
    rw [djL D hH,
      djL D hH, emS D hH]
  rw [htorsion, g.symm (H z) (X z)] at d7
  have hpair : g.inner (H z) (awK D H X z 1) (Y z) =
      -fderiv ℝ lam z I / 2 := by linarith only [d7, hnorm]
  have jg : a z * a z = (lam z)⁻¹ := by
    dsimp only [a]
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  change g.inner (H z) (awK D H (fun w => (F w).1) z 1)
    (F z).2 = -fderiv ℝ (fun w => Real.log (lam w)) z I / 2
  rw [hF1, congrFun hF2 z, tSy D ha hX]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, mD,
    mul_zero, zero_add, hpair, fderiv.log aq3 hpos.ne']
  calc
    _ = (a z * a z) * (-fderiv ℝ lam z I / 2) := by ring
    _ = _ := by rw [jg]; ring
theorem tSz (D : aO g)
    {H T N : ℂ → Qa ℝ (Fin n)} {a b : ℂ → ℝ} {z : ℂ}
    (hH : Qm ℝ H z) (hT : Qm ℝ T z)
    (hN : Qm ℝ N z)
    (ha : Qm ℝ a z) (hb : Qm ℝ b z)
    (horth : ∀ᶠ w in 𝓝 z, g.inner (H w) (T w) (T w) = 1 ∧
      g.inner (H w) (T w) (N w) = 0 ∧ g.inner (H w) (N w) (N w) = 1)
    (hab : a z ^ 2 + b z ^ 2 = 1) (v : ℂ) :
    g.inner (H z)
        (awK D H (fun w => a w • T w + b w • N w) z v)
        ((-b z) • T z + a z • N z) =
      g.inner (H z) (awK D H T z v) (N z) +
        a z * fderiv ℝ b z v - b z * fderiv ℝ a z v := by
  have tSA : (fun w => g.inner (H w) (T w) (T w)) =ᶠ[𝓝 z] fun _ => 1 :=
    horth.mono fun _ h => h.1
  have tSB : (fun w => g.inner (H w) (N w) (N w)) =ᶠ[𝓝 z] fun _ => 1 :=
    horth.mono fun _ h => h.2.2
  have tSC : (fun w => g.inner (H w) (T w) (N w)) =ᶠ[𝓝 z] fun _ => 0 :=
    horth.mono fun _ h => h.2.1
  have hTT := d2S D hH hT hT v
  rw [tSA.fderiv_eq, fderiv_const_apply, zero_apply, g.symm (H z) (T z)] at hTT
  have hNN := d2S D hH hN hN v
  rw [tSB.fderiv_eq, fderiv_const_apply, zero_apply, g.symm (H z) (N z)] at hNN
  have hTN := d2S D hH hT hN v
  rw [tSC.fderiv_eq, fderiv_const_apply, zero_apply, g.symm (H z) (T z)] at hTN
  have hdt : g.inner (H z) (awK D H T z v) (T z) = 0 := by
    linarith only [hTT]
  have hdn : g.inner (H z) (awK D H N z v) (N z) = 0 := by
    linarith only [hNN]
  have hswap : g.inner (H z) (awK D H N z v) (T z) =
      -g.inner (H z) (awK D H T z v) (N z) := by
    linarith only [hTN]
  have alH : awK D H (fun w => a w • T w + b w • N w) z v =
      fderiv ℝ a z v • T z + a z • awK D H T z v +
        (fderiv ℝ b z v • N z + b z • awK D H N z v) := by
    have hadd := ((ha.hasFDerivAt.smul hT.hasFDerivAt).add
      (hb.hasFDerivAt.smul hN.hasFDerivAt)).fderiv
    change fderiv ℝ (fun w => a w • T w + b w • N w) z = _ at hadd
    rw [awK, hadd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, awK]
    module
  obtain ⟨cO6, mD, fI6⟩ := horth.self_of_nhds
  have bn2 : g.inner (H z) (N z) (T z) = 0 := (g.symm _ _ _).trans mD
  rw [alH]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    cO6, mD, bn2, fI6, hdt, hdn, hswap]
  calc
    _ = (a z ^ 2 + b z ^ 2) *
        g.inner (H z) (awK D H T z v) (N z) +
          a z * fderiv ℝ b z v - b z * fderiv ℝ a z v := by ring
    _ = _ := by rw [hab, one_mul]
theorem tSD
    (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hG : ∀ v w, G v w = G w v) (q : Fin n → ℂ) (s : ℂ)
    (mD : G (aM2 q) (a7H q) = 0)
    (hdiag : G (a7H q) (a7H q) =
      G (aM2 q) (aM2 q)) :
    let F := bdK G q
    (bdK G (s • q)).1 =
        (s.re / ‖s‖) • F.1 + (s.im / ‖s‖) • F.2 ∧
      (bdK G (s • q)).2 =
        (-s.im / ‖s‖) • F.1 + (s.re / ‖s‖) • F.2 := by
  let a := aM2 q
  let b := a7H q
  let rho := G a a
  obtain ⟨hsa, hsb⟩ := fdH s q
  have hba : G b a = 0 := (hG _ _).trans mD
  have jg : G (aM2 (s • q)) (aM2 (s • q)) =
      ‖s‖ ^ 2 * rho := by
    rw [hsa]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      mD, hba, hdiag, rho, a, b, Complex.sq_norm, Complex.normSq_apply]
    ring
  have yT : Real.sqrt (G (aM2 (s • q)) (aM2 (s • q))) =
      ‖s‖ * Real.sqrt rho := by
    rw [jg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  dsimp only [bdK]
  rw [yT, hsa, hsb]
  simp only [mul_inv_rev, smul_add, smul_smul, div_eq_mul_inv, a, rho]
  constructor <;> module
theorem tSE {s : ℂ → ℂ} {z : ℂ}
    (hs : Qm ℝ s z) (hne : s z ≠ 0) (v : ℂ) :
    (s z).re / ‖s z‖ * fderiv ℝ (fun w => (s w).im / ‖s w‖) z v -
      (s z).im / ‖s z‖ * fderiv ℝ (fun w => (s w).re / ‖s w‖) z v =
        (fderiv ℝ s z v / s z).im := by
  let d := fun w => ‖s w‖⁻¹
  have hn : ‖s z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hd : Qm ℝ d z := (hs.norm ℝ hne).inv hn
  have hr := Complex.reCLM.hasFDerivAt.comp z hs.hasFDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp z hs.hasFDerivAt
  have hreal : fderiv ℝ (fun w => (s w).re / ‖s w‖) z v =
      (fderiv ℝ s z v).re * d z + (s z).re * fderiv ℝ d z v := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hr.mul hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun w => (s w).re * d w) z v = _ at h
    change fderiv ℝ (fun w => (s w).re * d w) z v = _
    rw [h]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, Complex.reCLM_apply, Function.comp_def]
    ring
  have nVH : fderiv ℝ (fun w => (s w).im / ‖s w‖) z v =
      (fderiv ℝ s z v).im * d z + (s z).im * fderiv ℝ d z v := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hi.mul hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun w => (s w).im * d w) z v = _ at h
    change fderiv ℝ (fun w => (s w).im * d w) z v = _
    rw [h]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, Complex.imCLM_apply, Function.comp_def]
    ring
  rw [hreal, nVH, Complex.div_im, Complex.normSq_eq_norm_sq]
  dsimp only [d]
  field_simp
  ring
theorem tSF (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (fderiv ℝ (fun w : ℂ => w ^ m) z 1 / z ^ m).im =
        (m : ℝ) * z⁻¹.im ∧
      (fderiv ℝ (fun w : ℂ => w ^ m) z 1 / z ^ m).im ≤ 0 := by
  have hzne : z ≠ 0 := by
    intro h
    simp only [h, zero_im, lt_self_iff_false] at hz
  have hder : fderiv ℝ (fun w : ℂ => w ^ m) z 1 = (m : ℂ) * z ^ (m - 1) := by
    have h := ((hasDerivAt_id z).pow m).hasFDerivAt.restrictScalars ℝ
    have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h.fderiv
    change fderiv ℝ (fun w : ℂ => w ^ m) z 1 =
      (1 : ℂ) * ((m : ℂ) * z ^ (m - 1) * 1) at hh
    simpa only [one_mul, mul_one] using hh
  have heq : fderiv ℝ (fun w : ℂ => w ^ m) z 1 / z ^ m = (m : ℂ) * z⁻¹ := by
    rw [hder]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      field_simp
  have him : ((m : ℂ) * z⁻¹).im = (m : ℝ) * z⁻¹.im := by simp
  rw [heq, him]
  refine ⟨rfl, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_⟩
  rw [Complex.inv_im]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (Complex.normSq_nonneg z)
theorem tSq (D : aO g) (m : ℕ)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hH : ContDiffAt ℝ ∞ H z)
    (hQ : DifferentiableAt ℝ Q z) (bb6 : Q z ≠ 0)
    (xg : ∀ᶠ w in 𝓝 z, amD H w = w ^ m • Q w)
    (abP : ∀ᶠ w in 𝓝 z,
      g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w 1) =
        g.inner (H w) (fderiv ℝ H w I) (fderiv ℝ H w I) ∧
      g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w I) = 0) :
    let lam := fun w => g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w 1)
    let F := fun w => bdK (g.jd (H w)) (Q w)
    let A := g.inner (H z)
      (awK D H (fun w => (F w).1) z 1) (F z).2;
    -fderiv ℝ (fun w => Real.log (lam w)) z I / 2 = A + (m : ℝ) * z⁻¹.im ∧
      -fderiv ℝ (fun w => Real.log (lam w)) z I / 2 ≤ A := by
  let G := fun w => g.jd (H w)
  let X := fun w => aM2 (Q w)
  let Y := fun w => a7H (Q w)
  let rho := fun w => G w (X w) (X w)
  let F := fun w => bdK (G w) (Q w)
  let J := fun w => bdK (G w) (amD H w)
  let s := fun w : ℂ => w ^ m
  let a := fun w => (s w).re / ‖s w‖
  let b := fun w => (s w).im / ‖s w‖
  have hzne : z ≠ 0 := by
    intro h
    simp only [h, zero_im, lt_self_iff_false] at hz
  have hsne : s z ≠ 0 := pow_ne_zero m hzne
  have hs : DifferentiableAt ℝ s z := differentiableAt_id.pow m
  have hsn : ‖s z‖ ≠ 0 := norm_ne_zero_iff.mpr hsne
  have hsre : DifferentiableAt ℝ (fun w => (s w).re) z :=
    (Complex.reCLM.hasFDerivAt.comp z hs.hasFDerivAt).differentiableAt
  have tSG : DifferentiableAt ℝ (fun w => (s w).im) z :=
    (Complex.imCLM.hasFDerivAt.comp z hs.hasFDerivAt).differentiableAt
  have ha : DifferentiableAt ℝ a z := by
    simpa +instances only [a, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using!
      hsre.mul ((hs.norm ℝ hsne).inv hsn)
  have hb : DifferentiableAt ℝ b z := by
    simpa +instances only [b, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using!
      tSG.mul ((hs.norm ℝ hsne).inv hsn)
  have hres : ∀ᶠ w in 𝓝 z, G w (X w) (Y w) = 0 ∧
      G w (Y w) (Y w) = G w (X w) (X w) := by
    filter_upwards [xg, abP, eventually_ne_nhds hzne] with w hf hc hn
    obtain ⟨he1, heI⟩ := b97 H w
    rw [hf] at he1 heI
    exact h4G (G w) (g.symm (H w))
      (pow_ne_zero m hn) (Q w) (by simpa +instances only [G, he1, heI] using! hc.2)
      (by simpa +instances only [G, he1, heI] using! hc.1.symm)
  have hpos : 0 < rho z := eL0 (G z) (g.pos (H z))
    bb6 hres.self_of_nhds.2
  have hHd := hH.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G z :=
    ((g.afL (H z)).differentiableAt (by simp)).comp z hHd
  have hX : DifferentiableAt ℝ X z := aM2.differentiableAt.comp z hQ
  have hY : DifferentiableAt ℝ Y z := a7H.differentiableAt.comp z hQ
  have jD : DifferentiableAt ℝ rho z := (hG.clm_apply hX).clm_apply hX
  have jg : DifferentiableAt ℝ (fun w => (Real.sqrt (rho w))⁻¹) z :=
    (jD.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
  have hT : DifferentiableAt ℝ (fun w => (F w).1) z := jg.smul hX
  have hN : DifferentiableAt ℝ (fun w => (F w).2) z := jg.smul hY
  have horth : ∀ᶠ w in 𝓝 z, g.inner (H w) (F w).1 (F w).1 = 1 ∧
      g.inner (H w) (F w).1 (F w).2 = 0 ∧ g.inner (H w) (F w).2 (F w).2 = 1 := by
    filter_upwards [hres, hQ.continuousAt.eventually_ne bb6] with w hc hn
    exact omb (G w) (Q w)
      (eL0 (G w) (g.pos (H w)) hn hc.2) hc.1 hc.2
  have hab : a z ^ 2 + b z ^ 2 = 1 := by
    dsimp only [a, b]
    rw [div_pow, div_pow, ← add_div]
    have hn : (s z).re ^ 2 + (s z).im ^ 2 = ‖s z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hn, div_self (pow_ne_zero 2 hsn)]
  have nY : ∀ᶠ w in 𝓝 z,
      (J w).1 = a w • (F w).1 + b w • (F w).2 ∧
        (J w).2 = (-b w) • (F w).1 + a w • (F w).2 := by
    filter_upwards [xg, hres] with w hf hc
    dsimp only [J]
    rw [hf]
    simpa only [F, a, b, s, neg_div] using
      tSD (G w) (g.symm (H w)) (Q w) (w ^ m) hc.1 hc.2
  have fO : (fun w => (J w).1) =ᶠ[𝓝 z]
      (fun w => a w • (F w).1 + b w • (F w).2) := nY.mono fun _ h => h.1
  have hconn : awK D H (fun w => (J w).1) z 1 =
      awK D H
        (fun w => a w • (F w).1 + b w • (F w).2) z 1 := by
    simp only [awK, fO.fderiv_eq, fO.self_of_nhds]
  have alH := tSz D hHd hT hN ha hb horth hab 1
  rw [← hconn, ← nY.self_of_nhds.2] at alH
  have h4H : amD H z ≠ 0 := by
    rw [xg.self_of_nhds]
    exact smul_ne_zero hsne bb6
  have k2O : 0 < g.inner (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1) := by
    have hh := eL0 (G z) (g.pos (H z)) h4H
      (by simpa +instances only [G, (b97 H z).1,
        (b97 H z).2] using! abP.self_of_nhds.1.symm)
    simpa +instances only [G, (b97 H z).1] using! hh
  have hlog := oma D hH k2O abP
  have zW := tSE hs hsne 1
  have aoK := tSF m hz
  change g.inner (H z) (awK D H (fun w => (J w).1) z 1)
    (J z).2 = _ at hlog
  change a z * fderiv ℝ b z 1 - b z * fderiv ℝ a z 1 = _ at zW
  dsimp only
  constructor
  · linarith only [hlog, alH, zW, aoK.1]
  · linarith only [hlog, alH, zW, aoK.2]
end PoincareMT.ak2
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.aAy
open amO atB ak2
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem omd (S : aAy g connection gamma)
    {x : aW} (hx : x ∈ ball (0 : aW) 1) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ ball (0 : aW) 1 ∧
      IntegrableOn (fun z => -(∑ i : Fin 2, fderiv ℝ (fun y =>
        fderiv ℝ (fun w => Real.log (S.aAf w)) y
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
            z (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2) (ball x r) volume := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let z0 := e.symm x
  let q := chartAt lQ (S.disk.map x)
  let G := q ∘ S.disk.map
  let H := G ∘ e
  obtain ⟨gE, DE, V, hV, hxV, gsL, hsource, hG, d7, _heq⟩ :=
    S.jrP hx
  obtain ⟨m, Q, hQc, hQ0, hfac⟩ := S.olf hx
  obtain ⟨VQ, hVQ, hQs⟩ := hQc.contDiffOn le_rfl (by simp)
  have hpre : ∀ᶠ z in 𝓝 z0, e z ∈ V := by
    have he : Tendsto e (𝓝 z0) (𝓝 x) := by
      have hh : Tendsto e (𝓝 z0) (𝓝 (e z0)) := e.continuous.continuousAt
      simpa only [z0, e.apply_symm_apply] using hh
    exact he (hV.mem_nhds hxV)
  have hall : ∀ᶠ z in 𝓝 z0,
      z ∈ VQ ∧ e z ∈ V ∧ Q z ≠ 0 ∧ amD H z = (z - z0) ^ m • Q z := by
    filter_upwards [hVQ, hpre, hQc.continuousAt.eventually_ne hQ0, hfac] with z hz hv hn hf
    exact ⟨hz, hv, hn, hf⟩
  obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.mp hall
  let r := d / 2
  have hr : 0 < r := half_pos hd
  let K := closedBall z0 r
  let U := ball z0 r \ {z0}
  have hKsub (z : ℂ) (hz : z ∈ K) :
      z ∈ VQ ∧ e z ∈ V ∧ Q z ≠ 0 ∧ amD H z = (z - z0) ^ m • Q z :=
    hds (closedBall_subset_ball (half_lt_self hd) hz)
  have hK : Qo K := isCompact_closedBall z0 r
  have hKU : UniqueDiffOn ℝ K := by
    apply uniqueDiffOn_convex (convex_closedBall z0 r)
    rw [interior_closedBall z0 hr.ne']
    exact nonempty_ball.mpr hr
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUK : U ⊆ K := fun _ hz => ball_subset_closedBall hz.1
  have hcl : K ⊆ closure U := by
    have hh : ball z0 r ⊆ closure U := by
      simpa only [U, Set.sdiff_eq] using
        (dense_compl_singleton z0).open_subset_closure_inter (isOpen_ball (x := z0) (ε := r))
    simpa only [K, closure_ball z0 hr.ne', closure_closure] using closure_mono hh
  have hH : Qf ℝ ∞ H K :=
    hG.comp e.contDiff.contDiffOn (fun z hz => (hKsub z hz).2.1)
  have hQ : Qf ℝ 1 Q K := hQs.mono (fun z hz => (hKsub z hz).1)
  have hmap : MapsTo (orthonormalBasisOneI.repr ∘ (fun z : ℂ => z)) K n7 :=
    fun z hz => ball_subset_closedBall (gsL (hKsub z hz).2.1)
  have hnorm (z : ℂ) (hz : z ∈ K) (v : ℂ) :
      gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
        bLu g S.disk.map (e z) * ‖v‖ ^ 2 := by
    have hh := h4j g gE (S.disk.map x)
      S.cQf S.dmb (hKU z hz) hz (hasDerivAt_id z) hmap
      (hsource (hKsub z hz).2.1) (d7 (e z) (hKsub z hz).2.1) v
    simpa +instances only [Function.comp_id, id_eq, norm_one, one_pow, mul_one, H, G, q, e]
      using! hh
  have abP (z : ℂ) (hz : z ∈ K) :
      let T := fderivWithin ℝ H K z
      gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T I) (T I) ∧
        gE.inner (H z) (T 1) (T I) = 0 := by
    let T := fderivWithin ℝ H K z
    have h1 := hnorm z hz 1
    have hI := hnorm z hz I
    have hsum := hnorm z hz (1 + I)
    have hs : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply]
    simp only [norm_one, norm_I, one_pow, mul_one] at h1 hI
    rw [hs, map_add] at hsum
    change gE.inner (H z) (T 1 + T I) (T 1 + T I) = _ at hsum
    simp only [map_add, add_apply] at hsum
    rw [gE.symm (H z) (T I) (T 1)] at hsum
    exact ⟨h1.trans hI.symm, by linarith⟩
  have xg (z : ℂ) (hz : z ∈ U) :
      ∃ s : ℂ, s ≠ 0 ∧ amD H z = s • Q z := by
    refine ⟨(z - z0) ^ m, pow_ne_zero m (sub_ne_zero.mpr ?_), (hKsub z (hUK hz)).2.2.2⟩
    simpa only [mem_singleton_iff] using hz.2
  have hL := tSH DE hK hKU hU hUK hcl hH hQ
    (fun z hz => (hKsub z hz).2.2.1) xg abP
  let lam := fun z : aW => gE.inner (H (e.symm z))
    (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let L := fun z => -(∑ i : Fin 2, fderiv ℝ (fun y =>
    fderiv ℝ (fun w => Real.log (lam w)) y (b i)) z (b i)) / 2
  change IntegrableOn L (e.symm ⁻¹' U) volume at hL
  have hball (z : aW) : e.symm z ∈ ball z0 r ↔ z ∈ ball x r := by
    change dist (e.symm z) (e.symm x) < r ↔ dist z x < r
    rw [show dist (e.symm z) (e.symm x) = dist z x from
      orthonormalBasisOneI.repr.symm.dist_map z x]
  have hset : e.symm ⁻¹' U = ball x r \ {x} := by
    ext z
    change (e.symm z ∈ ball z0 r ∧ e.symm z ∉ {z0}) ↔
      (z ∈ ball x r ∧ z ∉ {x})
    rw [hball]
    simp only [z0, mem_singleton_iff, e.symm.injective.eq_iff]
  have aq3 (z : aW) (hz : z ∈ ball x r) : lam z = S.aAf z := by
    have hh := hnorm (e.symm z) (ball_subset_closedBall ((hball z).mpr hz)) 1
    have he : e (e.symm z) = z := e.apply_symm_apply z
    rw [he] at hh
    simpa +instances only [norm_one, one_pow, mul_one, e.apply_symm_apply, lam,
      aAf, bLv, bLu, bow] using! hh
  have adD (z : aW) (hz : z ∈ ball x r) : L z =
      -(∑ i : Fin 2, fderiv ℝ (fun y =>
        fderiv ℝ (fun w => Real.log (S.aAf w)) y (b i)) z (b i)) / 2 := by
    have heq : (fun w => Real.log (lam w)) =ᶠ[𝓝 z]
        (fun w => Real.log (S.aAf w)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [aq3 w hw]
    have hpart (i : Fin 2) : (fun y => fderiv ℝ (fun w => Real.log (lam w)) y (b i))
        =ᶠ[𝓝 z] (fun y => fderiv ℝ (fun w => Real.log (S.aAf w)) y (b i)) :=
      (heq.fderiv (𝕜 := ℝ)).mono fun y hy => congrArg (fun A => A (b i)) hy
    dsimp only [L]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun A => A (b i)) ((hpart i).fderiv_eq (𝕜 := ℝ))
  rw [hset] at hL
  have tS2 := hL.congr_fun (fun z hz => adD z hz.1)
    (isOpen_ball.measurableSet.diff (measurableSet_singleton x))
  have aag : (ball x r \ {x} : Set aW) =ᵐ[volume] ball x r := by
    exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton x))
  refine ⟨r, hr, ?_, (integrableOn_congr_set_ae aag).mp tS2⟩
  intro z hz
  have hh := gsL (hKsub (e.symm z) (ball_subset_closedBall ((hball z).mpr hz))).2.1
  simpa only [e.apply_symm_apply] using hh
end PoincareMT.aAy
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
private theorem tYT (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ p in Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi, p.1 * f p.2) =
      (r ^ 2 / 2) * ∫ θ in Icc (-Real.pi) Real.pi, f θ := by
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun s : ℝ => s) f]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    integral_id]
  ring
theorem tXE {E : Type*}
    [Qj E] [InnerProductSpace ℝ E]
    {g : Qa ℝ (Fin 3) → E}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qk v (Icc (-Real.pi) Real.pi))
    (hg : Qf ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) :
    (∫ z in closedBall x r, ∑ i : Fin 2, ‖aTu g r v0 v d x i z‖ ^ 2) ≤
      (K ^ 2 / 2) * ∫ θ in Icc (-Real.pi) Real.pi, (‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (-Real.pi) Real.pi
  let A (θ : ℝ) := ‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2
  let c := (r⁻¹) ^ 2 * K ^ 2
  have hS : Qo S := isCompact_Icc.prod isCompact_Icc
  have hA : IntegrableOn A (Icc (-Real.pi) Real.pi) :=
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
      (K ^ 2 / 2) * ∫ θ in Icc (-Real.pi) Real.pi, A θ := by
    calc
      _ = c * ∫ p in S, p.1 * A p.2 := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun p => by ring
      _ = c * ((r ^ 2 / 2) * ∫ θ in Icc (-Real.pi) Real.pi, A θ) := by
        rw [tYT A hr.le]
      _ = _ := by
        dsimp only [c]
        field_simp
  rw [jsI]
  calc
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2 := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      intro p hp
      have hpt : p ∈ polarCoord.target := ⟨hp.1.1, hp.2⟩
      simp only [fJe g r v0 v d x _ hpt]
    _ = ∫ p in S,
        p.1 * ∑ i : Fin 2, ‖aW4 g r v0 v d p.1 p.2 i‖ ^ 2 :=
      setIntegral_congr_set (Measure.set_prod_ae_eq
        (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)) (Ioo_ae_eq_Icc (α := ℝ) (μ := volume)))
    _ ≤ _ := hbound.trans_eq h5B
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
theorem tW5 {g : Qa ℝ (Fin 3) → ℝ}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : AbsolutelyContinuousOnInterval v (-Real.pi) Real.pi)
    (hper : v (-Real.pi) = v Real.pi)
    (hg : Qf ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hinc : ∀ t ∈ Icc (-Real.pi) Real.pi, ∀ u ∈ Icc (-Real.pi) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Ql ℝ 1 test) (i : Fin 2) :
    (∫ p in Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi,
      p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
        g (asZ r v0 v p.1 p.2) *
          fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
      r * ∫ θ in (-Real.pi)..Real.pi,
        g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (-Real.pi) Real.pi
  let R (p : ℝ × ℝ) := deriv (fun s => cad g r v0 v x test i s p.2) p.1
  let Q (p : ℝ × ℝ) := deriv (fun θ => bg3 g r v0 v x test i p.1 θ) p.2
  have hπ : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hvc : Qk v (Icc (-Real.pi) Real.pi) := by
    simpa only [uIcc_of_le hπ.le] using hv.continuousOn
  have hI : IntervalIntegrable d volume (-Real.pi) Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hπ.le).mpr
      (hd.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  have hR : IntegrableOn R S :=
    (gs8 hr hρ hvc hg h0 hvb x test ht i).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hQ : IntegrableOn Q S :=
    jsR hr hρ hK hπ hvc hg h0 hvb hd hinc hD x test ht i
  have hprod : ∀ᵐ p ∂volume.restrict S, Qs v (d p.2) p.2 := by
    have h := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Icc (0 : ℝ) r))).ae (gs7 hπ hI hinc)
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have heq : (fun p : ℝ × ℝ =>
      p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
        g (asZ r v0 v p.1 p.2) *
          fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      =ᵐ[volume.restrict S] fun p => R p + Q p := by
    filter_upwards [hprod, ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)]
      with p hp hpS
    have hm : asZ r v0 v p.1 p.2 ∈
        ball (0 : Qa ℝ (Fin 3)) (2 * ρ) :=
      (closedBall_subset_ball (by linarith))
        (cfI hr h0 (hvb hpS.2) hpS.1)
    exact (gs9 r v0 v d x test i p.1 p.2 hp
      ((hg.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero)
      (ht.differentiable one_ne_zero _)).symm
  have hRp : Integrable R
      ((volume.restrict (Icc (0 : ℝ) r)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQp : Integrable Q
      ((volume.restrict (Icc (0 : ℝ) r)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hrad : (∫ p in S, R p) = r * ∫ θ in (-Real.pi)..Real.pi,
      g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i := by
    have hf := integral_prod_symm R hRp
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hf
    calc
      _ = ∫ θ in Icc (-Real.pi) Real.pi, ∫ s in Icc (0 : ℝ) r, R (s, θ) := hf
      _ = ∫ θ in Icc (-Real.pi) Real.pi,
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
          ← intervalIntegral.integral_of_le hπ.le]
  have hang : (∫ p in S, Q p) = 0 := by
    have hf := integral_prod Q hQp
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hf
    calc
      _ = ∫ s in Icc (0 : ℝ) r, ∫ θ in Icc (-Real.pi) Real.pi, Q (s, θ) := hf
      _ = ∫ _s in Icc (0 : ℝ) r, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        dsimp only
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hπ.le]
        exact tXI hr hρ hv hper hg h0 hvb hI hinc hs x test ht i
      _ = 0 := integral_zero _ _
  change (∫ p in S, _) = _
  rw [integral_congr_ae heq, integral_add hR hQ, hrad, hang, add_zero]
end PoincareMT.aqW
end
section
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qe (𝓡 3) ∞ M] {N : ℕ}
private theorem tZG (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (p : M)
    (v w : Qa ℝ (Fin N)) :
    aTv g e p v w = aTv g e p w v := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (Qh (𝓡 3) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qh (𝓡 3) : M → Type _) p
  have : CompleteSpace (Qh (𝓡 3) p) := FiniteDimensional.complete ℝ _
  unfold aTv
  exact aqW.ooq _ v w
set_option maxHeartbeats 1600000 in
theorem tZH (g : RiemannianMetric 3 M)
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (he : Qn (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qo (univ : Set M))
    (F : ℕ → awE e γ) (G : awE e γ)
    (hu : Tendsto (fun n => (F n).bAb) atTop (𝓝 G.bAb))
    {D E : ℝ} (hd : ∀ n i, ‖(F n).derivative i‖ ≤ D)
    (aaj : ∀ i v, Tendsto (fun n => ⟪(F n).derivative i, v⟫_ℝ) atTop
      (𝓝 ⟪G.derivative i, v⟫_ℝ))
    (zQ : Tendsto (fun n => (F n).energy g) atTop (𝓝 E)) : G.energy g ≤ E := by
  let V := Qa ℝ (Fin N)
  let mu : Measure aW := volume.restrict n7
  let L := Lp V 2 mu
  let : TopologicalSpace.PseudoMetrizableSpace M := hemb.toIsInducing.pseudoMetrizableSpace
  let J : StrongDual ℝ V →L[ℝ] V :=
    (toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A (p : M) : V →L[ℝ] V := J.comp (aTv g e p)
  have hA : Qr A :=
    continuous_const.clm_comp (jsP g e he hinj).continuous
  have fDh (p : M) (v w : V) : ⟪A p v, w⟫_ℝ = aTv g e p v w := by
    exact toDual_symm_apply
  obtain ⟨C0, hC0⟩ := compact.exists_bound_of_continuousOn hA.continuousOn
  let C := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hAC (p : M) : ‖A p‖ ≤ C := (hC0 p (mem_univ p)).trans (le_max_left _ _)
  have hmeas (Q : awE e γ) : AEStronglyMeasurable (fun z => A (Q.value z)) mu :=
    hA.comp_aestronglyMeasurable (hemb.aestronglyMeasurable_comp_iff.mp
      ((Lp.memLp Q.bAb).1.congr Q.czJ))
  let T (Q : awE e γ) : L →L[ℝ] L :=
    Lp.bs1 (fun z => A (Q.value z)) (hmeas Q) C (ae_of_all _ fun z => hAC _)
  have hT (Q : awE e γ) (v : L) :
      T Q v =ᵐ[mu] fun z => A (Q.value z) (v z) :=
    Lp.c9F _ _ _ _ v
  have hp (Q : awE e γ) (u v : L) :
      (fun z => ⟪u z, (T Q v) z⟫_ℝ) =ᵐ[mu]
        fun z => aTv g e (Q.value z) (v z) (u z) := by
    filter_upwards [hT Q v] with z hz
    rw [hz, real_inner_comm, fDh]
  have hpair (Q : awE e γ) (u v : L) :
      ⟪u, T Q v⟫_ℝ = ∫ z, aTv g e (Q.value z) (v z) (u z) ∂mu := by
    rw [L2.inner_def]
    exact integral_congr_ae (hp Q u v)
  have hint (Q : awE e γ) (u v : L) :
      Integrable (fun z => aTv g e (Q.value z) (v z) (u z)) mu :=
    (L2.integrable_inner u (T Q v)).congr (hp Q u v)
  have hpos (Q : awE e γ) (v : L) : 0 ≤ ⟪v, T Q v⟫_ℝ := by
    rw [hpair]
    exact integral_nonneg fun z => h5w g e _ _
  have hsymm (Q : awE e γ) (u v : L) : ⟪u, T Q v⟫_ℝ = ⟪v, T Q u⟫_ℝ := by
    rw [hpair, hpair]
    exact integral_congr_ae (ae_of_all _ fun z => tZG g e _ _ _)
  have hE (Q : awE e γ) :
      Q.energy g = (1 / 2 : ℝ) * ∑ i, ⟪Q.derivative i, T Q (Q.derivative i)⟫_ℝ := by
    change (∫ z, (1 / 2 : ℝ) *
      ∑ i, aTv g e (Q.value z) (Q.derivative i z) (Q.derivative i z) ∂mu) = _
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint Q _ _]
    simp only [hpair]
  obtain ⟨σ, hσ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hpoint : ∀ᵐ z ∂mu, Tendsto (fun n => (F (σ n)).value z) atTop (𝓝 (G.value z)) := by
    filter_upwards [hae, ae_all_iff.mpr (fun n => (F n).czJ),
      G.czJ] with z hz hn h0
    apply hemb.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, hn, h0] using hz
  have hcoef : ∀ᵐ z ∂mu, Tendsto (fun n => A ((F (σ n)).value z)) atTop
      (𝓝 (A (G.value z))) := by
    filter_upwards [hpoint] with z hz
    exact (hA.tendsto _).comp hz
  have awx (v : L) : Tendsto (fun n => T (F (σ n)) v) atTop (𝓝 (T G v)) :=
    Lp.ooT (fun n => hmeas (F (σ n))) (hmeas G) hC
      (fun n => ae_of_all _ fun z => hAC _) (ae_of_all _ fun z => hAC _) hcoef v
  let low (n : ℕ) (i : Fin 2) : ℝ :=
    2 * ⟪(F (σ n)).derivative i, T (F (σ n)) (G.derivative i)⟫_ℝ -
      ⟪G.derivative i, T (F (σ n)) (G.derivative i)⟫_ℝ
  have nW (i : Fin 2) : Tendsto (fun n => low n i) atTop
      (𝓝 ⟪G.derivative i, T G (G.derivative i)⟫_ℝ) := by
    have mD := tZI
      (Eventually.of_forall fun n => hd (σ n) i)
      (fun v => (aaj i v).comp hσ.tendsto_atTop) (awx (G.derivative i))
    have nT : Tendsto (fun n => ⟪G.derivative i, T (F (σ n)) (G.derivative i)⟫_ℝ)
        atTop (𝓝 ⟪G.derivative i, T G (G.derivative i)⟫_ℝ) :=
      (tendsto_const_nhds (x := G.derivative i)).inner (awx (G.derivative i))
    have hl := ((tendsto_const_nhds (x := (2 : ℝ))).mul mD).sub nT
    have heq : 2 * ⟪G.derivative i, T G (G.derivative i)⟫_ℝ -
        ⟪G.derivative i, T G (G.derivative i)⟫_ℝ =
        ⟪G.derivative i, T G (G.derivative i)⟫_ℝ := by ring
    rw [heq] at hl
    exact hl
  have hle (n : ℕ) : (1 / 2 : ℝ) * ∑ i, low n i ≤ (F (σ n)).energy g := by
    rw [hE]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    have hh := hpos (F (σ n)) ((F (σ n)).derivative i - G.derivative i)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at hh
    rw [hsymm (F (σ n)) (G.derivative i) ((F (σ n)).derivative i)] at hh
    dsimp only [low]
    linarith
  have hl := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    (tendsto_finsetSum Finset.univ (fun i _ => nW i))
  rw [← hE G] at hl
  exact le_of_tendsto_of_tendsto hl (zQ.comp hσ.tendsto_atTop)
    (Eventually.of_forall hle)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
private theorem or6
    {P Z E : Type*} [Qj P] [Qu ℝ P]
    [Qj Z] [Qu ℝ Z]
    [Qj E] [Qu ℝ E]
    (Q : P × Z → E) (w : P × Z) (hQ : Qm ℝ Q w) :
    fderiv ℝ (fun p => Q (p, w.2)) w.1 =
      (fderiv ℝ Q w).comp ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z)) := by
  have w8 := (hasFDerivAt_id (𝕜 := ℝ) w.1).prodMk (hasFDerivAt_const w.2 w.1)
  simpa +instances only [Function.comp_def, Prod.eta] using!
    (hQ.hasFDerivAt.comp w.1 w8).fderiv
private theorem t8m
    {P Z E : Type*} [Qj P] [Qu ℝ P] [CompleteSpace P]
    [Qj Z] [Qu ℝ Z]
    [Qj E] [Qu ℝ E] [CompleteSpace E]
    (Q : P × Z → E) (w : P × Z) (hQ : Qg ℝ 1 Q w)
    (aPN : Function.Bijective (fderiv ℝ (fun p => Q (p, w.2)) w.1)) :
    ∃ U : Set (P × Z), IsOpen U ∧ w ∈ U ∧ Qf ℝ 1 Q U ∧
      ∀ v ∈ U, Function.Bijective (fderiv ℝ (fun p => Q (p, v.2)) v.1) := by
  let B : P × Z → P →L[ℝ] E := fun v =>
    (fderiv ℝ Q v).comp ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z))
  have hB : ContinuousAt B w :=
    (hQ.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have hBw : Function.Bijective (B w) := by
    change Function.Bijective ((fderiv ℝ Q w).comp
      ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] Z)))
    rw [← or6 Q w hQ.differentiableAt_one]
    exact aPN
  let A : P ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (B w)
    (LinearMap.ker_eq_bot.mpr hBw.1) (LinearMap.range_eq_top.mpr hBw.2)
  have h6s : B w ∈ range ((↑) : (P ≃L[ℝ] E) → P →L[ℝ] E) :=
    ⟨A, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have iJ := hB.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds h6s)
  obtain ⟨O, hO, hQO⟩ := hQ.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUsub, hU, hwU⟩ := mem_nhds_iff.mp (inter_mem hO iJ)
  have hQU : Qf ℝ 1 Q U := hQO.mono (fun _ hx => (hUsub hx).1)
  refine ⟨U, hU, hwU, hQU, ?_⟩
  intro v hv
  rw [or6 Q v (hQU.contDiffAt (hU.mem_nhds hv)).differentiableAt_one]
  obtain ⟨e, he⟩ := (hUsub hv).2
  change Function.Bijective (B v)
  rw [← he]
  exact e.bijective
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qe (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {J : Set ℝ}
theorem t8n
    (C : bFj F J) (hJ : IsOpen J) (z : lQ) (ht : z 2 ∈ J)
    (hxy : (⟨Proofs.lT.lO (z 0), Proofs.lT.amC (z 0)⟩ : q9) ≠
      ⟨Proofs.lT.lO (z 1), Proofs.lT.amC (z 1)⟩)
    (heq : qo (C.loops (z 2)) (z 0) = qo (C.loops (z 2)) (z 1)) :
    ∃ (d : ℝ) (beta : aW → ℝ) (dQ : Fin 3 → M × ℝ → M)
        (U : Set ((Fin 3 → ℝ) × lQ)),
      0 < d ∧ Ql ℝ ∞ beta ∧ (∀ w, beta w ∈ Icc (0 : ℝ) 1) ∧
      beta (Proofs.lT.lO (z 0)) = 1 ∧
      beta (Proofs.lT.lO (z 1)) = 0 ∧
      (∀ i, Qd ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
        (univ ×ˢ Ioo (-d) d)) ∧ (∀ i y, dQ i (y, 0) = y) ∧
      IsOpen U ∧ (0, z) ∈ U ∧
      Qf ℝ 1 (cal C dQ
        (fun _ x => beta (Proofs.lT.lO x)) (List.finRange 3)
        (qo (C.loops (z 2)) (z 0))) U ∧
      ∀ w ∈ U, Function.Bijective (fderiv ℝ (fun p =>
        cal C dQ (fun _ x => beta (Proofs.lT.lO x))
          (List.finRange 3) (qo (C.loops (z 2)) (z 0)) (p, w.2)) w.1) := by
  obtain ⟨d, beta, dQ, hd, aam, hbound, hx, hy, aaV, hzero, aPN⟩ :=
    t8o C z hxy heq
  obtain ⟨aiL, _, k5W⟩ := jt4 beta aam hbound
  have hxq : qo (C.loops (z 2)) (z 0) ∈
      (chartAt lQ (qo (C.loops (z 2)) (z 0))).source :=
    mem_chart_source _ _
  have hyq : qo (C.loops (z 2)) (z 1) ∈
      (chartAt lQ (qo (C.loops (z 2)) (z 0))).source := heq ▸ hxq
  have hQ := t8p C hJ dQ
    (fun _ x => beta (Proofs.lT.lO x)) d hd aaV hzero
    (fun _ => aiL) (fun _ => k5W) (List.finRange 3)
    (qo (C.loops (z 2)) (z 0)) z ht hxq hyq
  obtain ⟨U, hU, hwU, hQU, hBU⟩ := t8m _ (0, z)
    (hQ.of_le (by simp)) aPN
  exact ⟨d, beta, dQ, U, hd, aam, hbound, hx, hy, aaV, hzero, hU, hwU, hQU, hBU⟩
end PoincareMT.aKP
end
end
section
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
local notation "ang" => (fun x : ℝ =>
  (Subtype.mk (Proofs.lT.lO x) (Proofs.lT.amC x) : q9))
private theorem t82 : IsOpenQuotientMap ang := by
  refine ⟨gtI,
    Proofs.lT.aDi.continuous.subtype_mk _, ?_⟩
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [← jub x]
  exact image_mem_map (hU.mem_nhds hx)
variable {P : Type*} [Qj P] [Qu ℝ P]
  {M : Type u} [Qb M] [Qc lQ M]
  [Qe (𝓡 3) ∞ M]
theorem t8S
    (Gamma : P → ℝ → yW (M := M)) (V : Set P) (J : Set ℝ)
    (hV : IsOpen V) (hJ : IsOpen J)
    (ahj : Qd 𝓘(ℝ, (ℝ × P) × ℝ) (𝓡 3) 1
      (fun z => qo (Gamma z.1.2 z.2) z.1.1) ((univ ×ˢ V) ×ˢ J)) :
    Qk (fun z : (q9 × P) × ℝ => Gamma z.1.2 z.2 z.1.1)
      ((univ ×ˢ V) ×ˢ J) := by
  intro z hz
  obtain ⟨x, hx⟩ := gtI z.1.1
  let Q := Prod.map (Prod.map ang (id : P → P)) (id : ℝ → ℝ)
  have hQ : IsOpenQuotientMap Q :=
    (t82.prodMap IsOpenQuotientMap.id).prodMap IsOpenQuotientMap.id
  have z8 := (ahj.contMDiffAt
    (((isOpen_univ.prod hV).prod hJ).mem_nhds
      (show ((x, z.1.2), z.2) ∈ (univ ×ˢ V) ×ˢ J from
        ⟨⟨mem_univ _, hz.1.2⟩, hz.2⟩))).continuousAt
  have hcomp : ContinuousAt ((fun z : (q9 × P) × ℝ =>
      Gamma z.1.2 z.2 z.1.1) ∘ Q) ((x, z.1.2), z.2) := by
    apply z8.congr
    exact Filter.Eventually.of_forall (fun w => (Gamma w.1.2 w.2).boundary (ang w.1.1))
  have akj := hQ.continuousAt_comp_iff.mp hcomp
  have hpoint : Q ((x, z.1.2), z.2) = z := by
    change ((ang x, z.1.2), z.2) = z
    rw [hx]
  rw [hpoint] at akj
  exact akj.continuousWithinAt
variable [T2Space M]
omit [Qc lQ M] [Qe (𝓡 3) ∞ M] in
theorem t8T
    (c : ℝ → q9 → M) (K : Set ℝ) (hK : Qo K)
    (hc : Qk (fun z : q9 × ℝ => c z.2 z.1) (univ ×ˢ K))
    (rho : ℝ) :
    Qo {z : (q9 × q9) × ℝ |
      z.2 ∈ K ∧ rho ≤ dist z.1.1 z.1.2 ∧ c z.2 z.1.1 = c z.2 z.1.2} := by
  have hbase : Qo ((univ : Set (q9 × q9)) ×ˢ K) :=
    isCompact_univ.prod hK
  have hleft : Qk (fun z : (q9 × q9) × ℝ => c z.2 z.1.1)
      (univ ×ˢ K) := hc.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hright : Qk (fun z : (q9 × q9) × ℝ => c z.2 z.1.2)
      (univ ×ˢ K) := hc.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
        (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hdist : IsClosed {z : (q9 × q9) × ℝ | rho ≤ dist z.1.1 z.1.2} :=
    isClosed_le continuous_const (continuous_fst.fst.dist continuous_fst.snd)
  have heq := hbase.isClosed.isClosed_eq hleft hright
  have hcompact := (hbase.of_isClosed_subset heq (fun _ hz => hz.1)).inter_right hdist
  convert hcompact using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and]
  tauto
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
def cQn {k : ℕ} (i : Fin k) : (Fin 3 → ℝ) →L[ℝ] (Fin (k * 3) → ℝ) :=
  ContinuousLinearMap.pi (fun j => if (finProdFinEquiv.symm j).1 = i then
    ContinuousLinearMap.proj (finProdFinEquiv.symm j).2 else 0)
theorem t8r {k : ℕ} (i : Fin k) (j : Fin 3) :
    cQn i (Pi.single j 1) = Pi.single (finProdFinEquiv (i, j)) 1 := by
  ext v
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective v
  change (if (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1 = i then
    ContinuousLinearMap.proj (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2 else 0)
      (Pi.single j 1) = _
  rw [finProdFinEquiv.symm_apply_apply]
  by_cases hai : a = i
  · subst a
    simp [Pi.single_apply, finProdFinEquiv.injective.eq_iff]
  · simp [hai, finProdFinEquiv.injective.eq_iff]
private theorem or8 {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ i, delta ≤ d i := by
  have hfinite (s : Finset (Fin k)) : ∃ delta : ℝ, 0 < delta ∧ ∀ i ∈ s, delta ≤ d i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s hi ih =>
      obtain ⟨delta, hdelta, hle⟩ := ih
      refine ⟨min delta (d i), lt_min hdelta (hd i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle j hj)
  obtain ⟨delta, hdelta, hle⟩ := hfinite Finset.univ
  exact ⟨delta, hdelta, fun i => hle i (Finset.mem_univ i)⟩
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qe (𝓡 3) ∞ M] {a b : ℝ} {F : bY 3 M (Icc a b)}
  {J : Set ℝ} {k : ℕ}
set_option maxHeartbeats 800000 in
theorem t8s (C : bFj F J)
    (d : Fin k → ℝ) (hd : ∀ i, 0 < d i)
    (beta : Fin k → aW → ℝ) (aam : ∀ i, Ql ℝ ∞ (beta i))
    (hbound : ∀ i w, beta i w ∈ Icc (0 : ℝ) 1)
    (dQ : Fin k → Fin 3 → M × ℝ → M)
    (aaV : ∀ i j, Qd ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i j)
      (univ ×ˢ Ioo (-(d i)) (d i)))
    (hzero : ∀ i j y, dQ i j (y, 0) = y)
    (i : Fin k) (q : M) (z : lQ)
    (hx : qo (C.loops (z 2)) (z 0) ∈ (chartAt lQ q).source)
    (hy : qo (C.loops (z 2)) (z 1) ∈ (chartAt lQ q).source) :
    (fderiv ℝ (fun p => cal C
      (fun j => dQ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
      (fun j x => beta (finProdFinEquiv.symm j).1 (Proofs.lT.lO x))
      (List.finRange (k * 3)) q (p, z)) 0).comp (cQn i) =
        fderiv ℝ (fun p => cal C (dQ i)
          (fun _ x => beta i (Proofs.lT.lO x)) (List.finRange 3) q (p, z)) 0 := by
  obtain ⟨delta, hdelta, hle⟩ := or8 d hd
  let eqO : Fin (k * 3) → M × ℝ → M :=
    fun j => dQ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  let fJT : Fin (k * 3) → ℝ → ℝ :=
    fun j x => beta (finProdFinEquiv.symm j).1 (Proofs.lT.lO x)
  have t8t (j : Fin (k * 3)) : Qd ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞
      (eqO j) (univ ×ˢ Ioo (-delta) delta) :=
    (aaV (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).mono
      (prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg (hle _)) (hle _)))
  have aiL (j : Fin k) := jt4 (beta j) (aam j) (hbound j)
  let A := (fderiv ℝ (fun p => cal C eqO fJT
    (List.finRange (k * 3)) q (p, z)) 0).comp (cQn i)
  let B := fderiv ℝ (fun p => cal C (dQ i)
    (fun _ x => beta i (Proofs.lT.lO x)) (List.finRange 3) q (p, z)) 0
  have hcol (j : Fin 3) : A (Pi.single j 1) = B (Pi.single j 1) := by
    have ahv := k5X C eqO fJT delta hdelta t8t
      (fun v => hzero (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2)
      (fun v => (aiL (finProdFinEquiv.symm v).1).1)
      (fun v => (aiL (finProdFinEquiv.symm v).1).2.2)
      (List.finRange (k * 3)) (List.nodup_finRange _) (finProdFinEquiv (i, j))
      (List.mem_finRange _) q z hx hy
    have t8u : eqO (finProdFinEquiv (i, j)) = dQ i j := by
      simp only [eqO, finProdFinEquiv.symm_apply_apply]
    rw [t8u] at ahv
    have hlocal := k5X C (dQ i)
      (fun _ x => beta i (Proofs.lT.lO x)) (d i) (hd i) (aaV i) (hzero i)
      (fun _ => (aiL i).1) (fun _ => (aiL i).2.2)
      (List.finRange 3) (List.nodup_finRange _) j (List.mem_finRange _) q z hx hy
    change A (Pi.single j 1) = fderiv ℝ (fun p => cal C (dQ i)
      (fun _ x => beta i (Proofs.lT.lO x)) (List.finRange 3) q (p, z)) 0
        (Pi.single j 1)
    rw [hlocal]
    simpa +instances only [A, ContinuousLinearMap.comp_apply, t8r,
      eqO, fJT, finProdFinEquiv.symm_apply_apply] using! ahv
  change A = B
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.pi_ext
  intro j r
  have hr : (Pi.single j r : Fin 3 → ℝ) = r • Pi.single j 1 := by
    ext v
    by_cases hv : v = j <;> simp [hv]
  change A (Pi.single j r) = B (Pi.single j r)
  rw [hr, map_smul, map_smul, hcol]
theorem t8v (C : bFj F J)
    (d : Fin k → ℝ) (hd : ∀ i, 0 < d i)
    (beta : Fin k → aW → ℝ) (aam : ∀ i, Ql ℝ ∞ (beta i))
    (hbound : ∀ i w, beta i w ∈ Icc (0 : ℝ) 1)
    (dQ : Fin k → Fin 3 → M × ℝ → M)
    (aaV : ∀ i j, Qd ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i j)
      (univ ×ˢ Ioo (-(d i)) (d i)))
    (hzero : ∀ i j y, dQ i j (y, 0) = y) :
    ∃ (delta : ℝ) (Gamma : (Fin (k * 3) → ℝ) → ℝ → yW (M := M)),
      0 < delta ∧ (∀ i, delta ≤ d i) ∧
      (∀ p ∈ ball 0 delta, ∀ t ∈ J, ∀ x,
        qo (Gamma p t) x = bmA
          (fun j => dQ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
          (fun j x => beta (finProdFinEquiv.symm j).1 (Proofs.lT.lO x))
          (List.finRange (k * 3)) p x (qo (C.loops t) x)) ∧
      Qd 𝓘(ℝ, (Fin (k * 3) → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
        (fun w => qo (Gamma w.1 w.2.2) w.2.1)
        (ball 0 delta ×ˢ (univ ×ˢ J)) ∧
      ∀ t ∈ J, ∀ x, qo (Gamma 0 t) x = qo (C.loops t) x := by
  obtain ⟨delta, hdelta, hle⟩ := or8 d hd
  have aiL (i : Fin k) := jt4 (beta i) (aam i) (hbound i)
  obtain ⟨Gamma, ahj, hsmooth, hbase⟩ := t8w F C
    (fun j : Fin (k * 3) => dQ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    (fun j x => beta (finProdFinEquiv.symm j).1 (Proofs.lT.lO x)) delta hdelta
    (fun j => (aaV (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).mono
      (prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg (hle _)) (hle _))))
    (fun j => hzero (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    (fun j => (aiL (finProdFinEquiv.symm j).1).1)
    (fun j => (aiL (finProdFinEquiv.symm j).1).2.1)
    (fun j => (aiL (finProdFinEquiv.symm j).1).2.2) (List.finRange (k * 3))
  exact ⟨delta, Gamma, hdelta, hle, ahj, hsmooth, hbase⟩
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tEW
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Qo (univ : Set M))
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    {c : ℝ → ℝ → M}
    (hc : akG F c (Ico a T))
    (hi : bom F c (Ico a T))
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ t ∈ Ico a T, ∀ x, ah2 F c t x ≤ K) :
    ∃ d : ℝ → ℝ → M, akG F d (Icc a T) ∧
      ∀ t ∈ Ico a T, ∀ x, d x t = c x t := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Nonempty M := ⟨c 0 a⟩
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
    czj e hemb he hinj
  obtain ⟨alpha, haa, haT'⟩ := exists_between haT
  obtain ⟨tau, hat, htT⟩ := exists_between haT'
  have hat' : a < tau := haa.trans hat
  have aal : alpha ∈ Ico a T := ⟨haa.le, haT'⟩
  let ell := ∫ x in (0 : ℝ)..c9,
    oc F (fun y _ => c y alpha) alpha x
  obtain ⟨hell, phi, _hformula, jw, aad, _hzero, hpos, ck6,
      hshift, c9c, _hper, _hreg, _himm, axB, _hprincipal⟩ :=
    grb F (fun x => c x alpha) alpha
      (hc.periodic alpha aal) (hc.wA_regular alpha aal)
      (hc.immersed alpha aal)
  let q : ℝ → ℝ → M := fun x t => c (phi.symm x) t
  let v0 : ℝ := ell / c9
  have hv0 : 0 < v0 := div_pos hell Real.two_pi_pos
  have z5 (x : ℝ) : oc F q alpha x = v0 := by
    change oc F (fun y _ => c (phi.symm y) alpha) alpha x = _
    exact axB x
  have hq : akG F q (Ico alpha T) :=
    bsM (epL F hc aad ck6 c9c)
      (fun t ht => ⟨haa.le.trans ht.1, ht.2⟩)
  have hsmooth (s : ℝ) (hs : s ∈ Ioo alpha T) :
      bxP F q (Icc alpha s) := by
    have abC : Icc alpha s ⊆ Ico a T :=
      fun t ht => ⟨haa.le.trans ht.1, ht.2.trans_lt hs.2⟩
    obtain ⟨_Q, _hQvalue, _hQ, oD, qO⟩ :=
      jpY F hc hi haa hs.1
        abC aad ck6 c9c z5 he hU heU hρ hρe
    exact jpM F hs.1
      (bsM hq (fun t ht => ⟨ht.1, ht.2.trans_lt hs.2⟩)) he hU heU hρ hρe
      (fun t ht => (he.comp (oD t (Ioo_subset_Icc_self ht))).contDiff)
      (fun k => (qO k).mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
  have ohx (t : ℝ) (ht : t ∈ Ioo alpha T) (x : ℝ) :
      abB F q t x ≤ K ^ 2 := by
    have htc : t ∈ Ico a T := ⟨(haa.trans ht.1).le, ht.2⟩
    have heq := kZm F c
      ((hc.wA_regular t htc).mdifferentiable (by norm_num))
      (aad.differentiable (by norm_num)) ck6
      ((b9M F c (hc.wA_regular t htc)
        (hc.immersed t htc) (phi.symm x)).mdifferentiableAt (by norm_num))
    have hkq : ah2 F q t x ≤ K := heq.trans_le (kq t htc (phi.symm x))
    rw [← oY.bLo F q t x]
    exact pow_le_pow_left₀ (oY.bIe F q t x) hkq 2
  obtain ⟨K0, _J, m, V, G, J1, J2, hK0, af6, _hJ, hm,
      hV, hG, hJ1, hJ2, _hshort, oM, awQ, qO, anz⟩ :=
    og3 F hcompact haa.le hat htT hTb hsmooth
      (pow_nonneg hK 2) hv0 z5 ohx
  obtain ⟨r, s, h, v, g, hrep, hrange, cZk, fO, kJ, dNx⟩ :=
    tG7 F hcompact haa.le hat htT hTb he hU heU hρ hρe hsmooth
      hK0 (pow_nonneg hK 2) hm hV hG hJ1 hJ2 af6 ohx oM awQ qO anz
  obtain ⟨qbar, hYF, tIn⟩ := tG4 F haa.le hat htT hTb
    he hU heU hρ hρe hq r s h v g hrep hrange
    (fun t z => hm.trans_le (cZk t z)) fO kJ dNx
  let w : ℝ → ℝ → M := fun x t => qbar (phi x) t
  have hw : akG F w (Icc tau T) :=
    epL F hYF jw hpos hshift
  have tIo (t : ℝ) (ht : t ∈ Ico tau T) (x : ℝ) : w x t = c x t := by
    change qbar (phi x) t = c x t
    rw [tIn t ht]
    exact congrArg (fun y => c y t) (phi.symm_apply_apply x)
  let d : ℝ → ℝ → M := fun x t => if t < T then c x t else w x t
  have ohy (t : ℝ) (ht : t ∈ Ico a T) (x : ℝ) : d x t = c x t := by
    simp only [d, if_pos ht.2]
  have fIm : akG F d (Ico a T) := gq8 hc ohy
  have grS : akG F d (Icc a tau) :=
    bsM fIm (fun t ht => ⟨ht.1, ht.2.trans_lt htT⟩)
  have grT : akG F d (Icc tau T) := by
    apply gq8 hw
    intro t ht x
    by_cases ht' : t < T
    · simp only [d, if_pos ht']
      exact (tIo t ⟨ht.1, ht'⟩ x).symm
    · simp only [d, if_neg ht']
  have hunion : (univ ×ˢ Icc a tau : Set (ℝ × ℝ)) ∪ (univ ×ˢ Icc tau T) =
      univ ×ˢ Icc a T := by
    rw [← prod_union, Icc_union_Icc_eq_Icc hat'.le htT.le]
  refine ⟨d, ?_, ohy⟩
  refine { aIH := Icc_subset_Icc le_rfl hTb
           periodic := ?_
           wA_regular := ?_
           bE3 := ?_
           immersed := ?_
           continuous := ?_
           bbX := ?_
           bdC := ?_
           equation := ?_ }
  · intro t ht
    by_cases htt : t ≤ tau
    · exact grS.periodic t ⟨ht.1, htt⟩
    · exact grT.periodic t ⟨(lt_of_not_ge htt).le, ht.2⟩
  · intro t ht
    by_cases htt : t ≤ tau
    · exact grS.wA_regular t ⟨ht.1, htt⟩
    · exact grT.wA_regular t ⟨(lt_of_not_ge htt).le, ht.2⟩
  · simpa only [interior_Icc, interior_Ico] using fIm.bE3
  · intro t ht
    by_cases htt : t ≤ tau
    · exact grS.immersed t ⟨ht.1, htt⟩
    · exact grT.immersed t ⟨(lt_of_not_ge htt).le, ht.2⟩
  · rw [← hunion]
    exact grS.continuous.union_of_isClosed grT.continuous
      (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  · rw [← hunion]
    exact grS.bbX.union_of_isClosed grT.bbX
      (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  · rw [← hunion]
    exact grS.bdC.union_of_isClosed grT.bdC
      (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
  · intro t ht
    exact fIm.equation t (by simpa only [interior_Icc, interior_Ico] using ht)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "StateV" => State ((ℤ × Fin 2) × ι)
theorem tJq
    (F : bY n M (Icc a b)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) {U : Set W} (hU : IsOpen U)
    (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {γ : ℝ → M} (hγp : Function.Periodic γ L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 γ)
    (ajq : ∀ x, jV (n := n) γ x ≠ 0)
    (hunit : ∀ x, oc F (fun y _ => γ y) a x = 1)
    {a5n : ℝ} (bLs : 0 < a5n) (dlT : a5n < b - a) :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ a5n ∧ T ≤ 1 ∧
      ∃ (w : StateV) (wn : ℕ → StateV) (m : ℕ → ℝ)
        (u : StateV → aiB ((ℤ × Fin 2) × ι) T) (ψ : ℕ → ℝ → ℝ → ℝ),
        let V := fun z => avR lambda z hT.le (u z)
        let q := bOL (L := L) hT.le w (u w)
        let qn := fun j => bOL (L := L) hT.le (wn j) (u (wn j))
        let c0 := fun x => e (γ x)
        let S := T / 4
        let κ := L / c9
        let A := fun j t x => awC F ρ (a + t) (qn j t x) (deriv (qn j t) x)
        let cn := fun j x t => ρ (qn j (t - a) (ψ j (t - a) (κ * x)))
        Tendsto wn atTop (𝓝 w) ∧ Tendsto (fun j => V (wn j)) atTop (𝓝 (V w)) ∧
        (∀ j, 1 / 2 ≤ m j ∧ m j ≤ 3 / 2) ∧ Tendsto m atTop (𝓝 1) ∧
        Continuous (Function.uncurry q) ∧
        Continuous (fun z : ℝ × ℝ => deriv (q z.1) z.2) ∧
        (∀ t, Function.Periodic (q t) L) ∧ (∀ x, q 0 x = c0 x) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x, q t x ∈ U ∧
          mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0) ∧
        (∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x,
          ‖qn j 0 x - c0 x‖ < eps ∧ ‖deriv (qn j 0) x - deriv c0 x‖ < eps ∧
            ‖deriv (deriv (qn j 0)) x - deriv (deriv c0) x‖ < eps) ∧
        ∀ j,
          ContDiffOn ℝ ∞ (Function.uncurry (qn j)) (Icc (0 : ℝ) T ×ˢ univ) ∧
          (∀ t : Icc (0 : ℝ) T, ContDiffAt ℝ ∞
            (fun s : ℝ => arK (L := L) s (V (wn j) t)) 0) ∧
          (∀ t, Function.Periodic (qn j t) L) ∧
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x, qn j t x ∈ U ∧
            mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j t x) (deriv (qn j t) x) ≠ 0) ∧
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x, qn j t x = e (ρ (qn j t x))) ∧
          (∀ t ∈ Ioo (0 : ℝ) T, ∀ x, HasDerivAt (fun s => qn j s x)
            (A j t x • deriv (deriv (qn j t)) x +
              aHn F e ρ (a + t) (qn j t x) (deriv (qn j t) x)) t) ∧
          (∀ x, oc F (fun y _ => ρ (qn j 0 y)) a x = m j) ∧
          (∀ x, ψ j 0 x = x) ∧
          (∀ t ∈ Icc (0 : ℝ) S, ∀ x, ψ j t (x + L) = ψ j t x + L) ∧
          ContDiffOn ℝ ∞ (Function.uncurry (ψ j)) (Icc (0 : ℝ) S ×ˢ univ) ∧
          (∀ t ∈ Icc (0 : ℝ) S, ∀ x, HasDerivWithinAt (fun s => ψ j s x)
            (deriv (A j t) (ψ j t x) / 2) (Icc (0 : ℝ) S) t) ∧
          (∀ t ∈ Icc (0 : ℝ) S, ∀ x, 0 < deriv (ψ j t) x) ∧
          (∀ t ∈ Icc (0 : ℝ) S, Function.Bijective (ψ j t)) ∧
          bxP F (cn j) (Icc a (a + S)) ∧
          (∀ x, cn j x a = ρ (qn j 0 (κ * x))) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
            (fun z : ℝ × ℝ => cn j z.1 z.2) (univ ×ˢ Icc a (a + S)) := by
  classical
  dsimp only
  have hab : a < b := by linarith only [bLs, dlT]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  obtain ⟨r, m0, w, zn, hm0, tJr, _hr, _hrp, a2N, _hrimm,
      hY9, cfw, hw, hzn, oh4, zW⟩ :=
    tJs F he hU heU hρ hρe ha hγp hγ ajq hunit
  let c0 := fun x => e (γ x)
  have hc0 : ContDiff ℝ 2 c0 :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp hγ).contDiff
  have aAt (x : ℝ) : mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (c0 x) (deriv c0 x) =
      jV (n := n) γ x := by
    have hv : jV (n := n) (fun y => ρ (c0 y)) x =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (c0 x) (deriv c0 x) := by
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ c0) x) 1 = _
      erw [mfderiv_comp x
        ((hρ.contMDiffAt (hU.mem_nhds (heU (mem_range_self _)))).mdifferentiableAt (by simp))
        ((hc0.contMDiff x).mdifferentiableAt (by norm_num)),
        ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
      rfl
    have hid : (fun y => ρ (c0 y)) = γ := funext fun y => hρe (γ y)
    rw [hid] at hv
    exact hv.symm
  have aCM (x : ℝ) : awC F ρ a (c0 x) (deriv c0 x) = 1 := by
    unfold awC
    rw [aAt]
    change ((F.metric a).inner (ρ (e (γ x))) (jV γ x) (jV γ x))⁻¹ = 1
    rw [hρe, ← oY.cr6 F (fun y _ => γ y) a x, hunit]
    norm_num
  let E : (ι → ℝ) ≃L[ℝ] W := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let jet := fun (z : StateV) (x : AddCircle L) =>
    (E (akB (L := L) 1 0 (by omega) z x),
      E (akB (L := L) 1 1 (by omega) z x))
  have oh5 (x : ℝ) : jet w (x : AddCircle L) = (c0 x, deriv c0 x) :=
    Prod.ext (hw x).1 (hw x).2
  let K := range (jet w)
  have hK : IsCompact K := isCompact_range
    ((E.continuous.comp (akB (L := L) 1 0 (by omega) w).continuous).prodMk
      (E.continuous.comp (akB (L := L) 1 1 (by omega) w).continuous))
  have hKsub : K ⊆ {z : W × W |
      z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} := by
    rintro z ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (jet w (y : AddCircle L)).1 ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (jet w (y : AddCircle L)).1
        (jet w (y : AddCircle L)).2 ≠ 0
    rw [oh5]
    exact ⟨heU (mem_range_self _), by rw [aAt]; exact ajq y⟩
  have kZH (x : AddCircle L) :
      awC F ρ a (jet w x).1 (jet w x).2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [oh5]
    exact aCM y
  obtain ⟨T, hT, dOM, hT1, B, u, hB, hwB, abf,
      _hqc, c81, p8, hzero, anG, an1⟩ :=
    ogM F he hU heU hρ hρe hK hKsub w bLs dlT
      (fun x => mem_range_self x) kZH
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (oh4.eventually (hB.mem_nhds hwB))
  let wn := fun j => zn (N0 + j)
  let m := fun j => m0 (N0 + j)
  have hshift : Tendsto (fun j : ℕ => N0 + j) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N0
  have jqn : Tendsto wn atTop (𝓝 w) := oh4.comp hshift
  have grZ (j : ℕ) : wn j ∈ B := hN0 (N0 + j) (Nat.le_add_right N0 j)
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := fun z : StateV => avR lambda z hT.le (u z)
  let Q := fun z : StateV => bOL (L := L) hT.le z (u z)
  have bE9 : Tendsto (fun j => V (wn j)) atTop (𝓝 (V w)) :=
    (abf.continuousOn.continuousAt (hB.mem_nhds hwB)).tendsto.comp jqn
  have tJt : Continuous (fun z : ℝ × ℝ => deriv (Q w z.1) z.2) := by
    exact ContinuousOn.comp_continuous
      (g := fun z : StateV × (ℝ × ℝ) => deriv (Q z.1 z.2.1) z.2.2)
      (f := fun z : ℝ × ℝ => (w, z)) (s := B ×ˢ (univ : Set (ℝ × ℝ)))
      c81 (continuous_const.prodMk continuous_id) (fun _ => ⟨hwB, mem_univ _⟩)
  have hQzero (j : ℕ) : Q (wn j) 0 = r (N0 + j) :=
    funext fun x => (hzero (wn j) (grZ j) x).trans (hzn (N0 + j) x).1
  have hZ4 (j : ℕ) := an1 (wn j) (grZ j) (zW (N0 + j)).contDiffAt
  have nT (j : ℕ) : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      Q (wn j) t x = e (ρ (Q (wn j) t x)) := by
    apply (hZ4 j).2.2.2
    intro x
    change Q (wn j) 0 x = e (ρ (Q (wn j) 0 x))
    rw [hQzero]
    exact (a2N (N0 + j) x).2.symm
  have htime (j : ℕ) : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
      HasDerivAt (fun s => Q (wn j) s x)
        (awC F ρ (a + t) (Q (wn j) t x) (deriv (Q (wn j) t) x) •
            deriv (deriv (Q (wn j) t)) x +
          aHn F e ρ (a + t) (Q (wn j) t x) (deriv (Q (wn j) t) x)) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (hZ4 j).2.2.1
  have hTb : a + T ≤ b := by linarith only [dOM, dlT]
  have hS : 0 < T / 4 := by positivity
  have hS1 : T / 4 ≤ 1 / 2 := by linarith only [hT1]
  have ae0 (j : ℕ) := oe1
    F he hU heU hρ hρe (Fact.out : 0 < L) hT hS hTb le_rfl hS1
      (hZ4 j).1 (fun t _ => p8 (wn j) (grZ j) t)
      (anG (wn j) (grZ j)) (nT j) (htime j)
  choose ψ hψ using ae0
  refine ⟨T, hT, dOM, hT1, w, wn, m, u, ψ, jqn, bE9,
    fun j => hm0 (N0 + j), tJr.comp hshift,
    (grf (L := L) hT.le w (u w)).1, tJt,
    p8 w hwB, fun x => (hzero w hwB x).trans (hw x).1,
    anG w hwB, ?_, ?_⟩
  · intro eps oQ
    obtain ⟨N, hN⟩ := cfw eps oQ
    refine ⟨N, fun j hj x => ?_⟩
    change ‖Q (wn j) 0 x - c0 x‖ < eps ∧
      ‖deriv (Q (wn j) 0) x - deriv c0 x‖ < eps ∧
      ‖deriv (deriv (Q (wn j) 0)) x - deriv (deriv c0) x‖ < eps
    rw [hQzero]
    exact hN (N0 + j) (hj.trans (Nat.le_add_left j N0)) x
  · intro j
    refine ⟨(hZ4 j).1, (hZ4 j).2.1, p8 (wn j) (grZ j),
      anG (wn j) (grZ j), nT j, htime j, ?_, hψ j⟩
    intro x
    change oc F (fun y _ => ρ (Q (wn j) 0 y)) a x = m j
    rw [hQzero]
    exact hY9 (N0 + j) x
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tHL
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Qo (univ : Set M))
    {S T : ℝ} (haS : a < S) (hST : S < T) (hTb : T ≤ b)
    {c : ℝ → ℝ → M}
    (hc : akG F c (Icc a T))
    (hi : bom F c (Icc a S)) :
    ∃ S' : ℝ, S < S' ∧ S' ≤ T ∧ bom F c (Icc a S') := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Nonempty M := ⟨c 0 a⟩
  have hcS := bsM hc (Icc_subset_Icc_right hST.le)
  have grK : bom F c (Ico a S) :=
    { cG0 := fun i => by
        simpa only [interior_Icc, interior_Ico] using hi.cG0 i
      dOp := fun r s har hrs hsub i =>
        hi.dOp r s har hrs (hsub.trans Ico_subset_Icc_self) i }
  have yP := (ohf F hcompact haS
    (hST.le.trans hTb) hcS grK).2
  have tHM (i : ℕ) (t : ℝ) (hat : a < t) (htS : t ≤ S) :
      Qn 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x t, abb F c i t x⟩ : Qq (𝓡 n) M)) := by
    rcases htS.eq_or_lt with rfl | htS
    · exact yP i
    · exact (hi.cG0 i).comp_contMDiff
        (contDiff_id.prodMk contDiff_const).contMDiff
        (fun _ => ⟨mem_univ _, by rw [interior_Icc]; exact ⟨hat, htS⟩⟩)
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
    czj e hemb he hinj
  obtain ⟨alpha, haa, eLw⟩ := exists_between haS
  have aal : alpha ∈ Icc a S := ⟨haa.le, eLw.le⟩
  obtain ⟨_hell, phi, _hformula, jw, aad, _hzero, hpos, ck6,
      hshift, c9c, _hperiod, _hregular, _himm, axB, _hprincipal⟩ :=
    grb F (fun x => c x alpha) alpha
      (hcS.periodic alpha aal) (hcS.wA_regular alpha aal)
      (hcS.immersed alpha aal)
  let d : ℝ → ℝ → M := fun x t => c (phi.symm x) t
  have hd : akG F d (Icc a T) :=
    epL F hc aad ck6 c9c
  have z5 (x : ℝ) : oc F d alpha x =
      (∫ y in (0 : ℝ)..c9, oc F (fun z _ => c z alpha) alpha y) /
        c9 := axB x
  obtain ⟨_Q, _hQvalue, _hQ, sO, _hjets⟩ :=
    jpY F hcS hi haa eLw
      (Icc_subset_Icc_left haa.le) aad ck6 c9c z5 he hU heU hρ hρe
  have hS : S ∈ Icc a T := ⟨haS.le, hST.le⟩
  let FS := bkh F S b (Icc_subset_Icc_left haS.le) (hST.trans_le hTb)
  obtain ⟨Tq, tHN, _hTqb, q, hq, grt, hqi, fcO⟩ :=
    ogB FS he hU heU hρ hρe (fun x => d x S)
      (hd.periodic S hS) (sO S ⟨eLw.le, le_rfl⟩) (hd.immersed S hS)
  let R : ℝ := min T Tq
  have hSR : S < R := lt_min hST tHN
  have hRT : R ≤ T := min_le_left _ _
  have kY6 : R ≤ Tq := min_le_right _ _
  have hright : Icc S R ⊆ Icc a T :=
    fun t ht => ⟨haS.le.trans ht.1, ht.2.trans hRT⟩
  have hqr := bsM hq.1 (Icc_subset_Icc_right kY6)
  have hqF : akG F q (Icc S R) :=
    { aIH := fun t ht => ⟨haS.le.trans ht.1, ht.2.trans (hRT.trans hTb)⟩
      periodic := hqr.periodic
      wA_regular := hqr.wA_regular
      bE3 := hqr.bE3
      immersed := hqr.immersed
      continuous := hqr.continuous
      bbX := hqr.bbX
      bdC := hqr.bdC
      equation := hqr.equation }
  have hXQ := tDA F haS hSR
    he hU heU hρ hρe hqF
    (fcO.mono (prod_mono Subset.rfl (Icc_subset_Icc_right kY6)))
  have hqd := fH5 F hcompact hqF (bsM hd hright)
    grt
  let f : ℝ → ℝ → M := fun x t => q (phi x) t
  have hf : akG F f (Icc S R) :=
    epL F hqF jw hpos hshift
  have hcf (t : ℝ) (ht : t ∈ Icc S R) (x : ℝ) : c x t = f x t := by
    change c x t = q (phi x) t
    rw [hqd t ht (phi x)]
    change c x t = c (phi.symm (phi x)) t
    rw [phi.symm_apply_apply]
  have kY7 (g : ℝ → ℝ → M) (i : ℕ) (t : ℝ) :
      (fun x => abb F g i t x) =
        (fun x => abb F (fun y _ => g y t) i t x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      funext x
      change arh F g t (fun y => abb F g i t y) x =
        arh F (fun y _ => g y t) t
          (fun y => abb F (fun z _ => g z t) i t y) x
      rw [ih]
      rfl
  have hY3 (g : ℝ → ℝ → M) (i : ℕ) (t x : ℝ) :
      (⟨g x t, abb F g i t x⟩ : Qq (𝓡 n) M) =
        (⟨g x t, abb F (fun y _ => g y t) i t x⟩ :
          TangentBundle (𝓡 n) M) := by rw [congrFun (kY7 g i t) x]
  have ohg (i : ℕ) (t : ℝ) (ht : t ∈ Icc S R) (x : ℝ) :
      (⟨c x t, abb F c i t x⟩ : Qq (𝓡 n) M) =
        (⟨f x t, abb F f i t x⟩ : Qq (𝓡 n) M) :=
    (hY3 c i t x).trans
      ((congrArg (fun gamma : ℝ → M =>
        (⟨gamma x, abb F (fun y _ => gamma y) i t x⟩ :
          Qq (𝓡 n) M)) (funext (hcf t ht))).trans
            (hY3 f i t x).symm)
  have aeF (i : ℕ) (t : ℝ) (ht : t ∈ Icc S R) (x : ℝ) :
      (⟨c x t, abb F c i t x⟩ : Qq (𝓡 n) M) =
        (⟨q (phi x) t, abb F q i t (phi x)⟩ :
          Qq (𝓡 n) M) := by
    rw [ohg i t ht x]
    have hj := jpX F q
      ((hqF.wA_regular t ht).mdifferentiable (by norm_num))
      (jw.differentiable (by norm_num)) hpos
      (fun y => (b9M F q (hqF.wA_regular t ht)
        (hqF.immersed t ht) (phi y)).mdifferentiableAt (by norm_num))
      (fun k y => (hXQ.1 k ⟨t, ht⟩ (phi y)).mdifferentiableAt (by norm_num)) i x
    change (⟨q (phi x) t, abb F (fun y s => q (phi y) s) i t x⟩ :
      Qq (𝓡 n) M) = _
    rw [hj]
  have tHO (i : ℕ) (t : ℝ) (ht : t ∈ Icc S R) :
      Qn 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x t, abb F c i t x⟩ : Qq (𝓡 n) M)) :=
    ((hXQ.1 i ⟨t, ht⟩).comp (jw.of_le (by norm_num)).contMDiff).congr
      (fun x => aeF i t ht x)
  have ohh (i : ℕ) : Qk
      (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : Qq (𝓡 n) M))
      (univ ×ˢ Icc S R) := by
    let B : ℝ × ℝ → ℝ × ℝ := fun z => (phi z.1, z.2)
    have hB : Qr B := (jw.continuous.comp continuous_fst).prodMk continuous_snd
    exact ((hXQ.2 i).comp (s := univ ×ˢ Icc S R) (f := B)
      hB.continuousOn (fun _ hz => ⟨mem_univ _, hz.2⟩)).congr
        (fun z hz => aeF i z.2 hz.2 z.1)
  have jpZ : Qd 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, adK F c z.2 z.1⟩ : Qq (𝓡 n) M))
      (univ ×ˢ interior (Icc S R)) := by
    have hqH : Qd 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun z : ℝ × ℝ =>
          (⟨q z.1 z.2, adK F q z.2 z.1⟩ : Qq (𝓡 n) M))
        (univ ×ˢ interior (Icc S R)) :=
      (hqi.cG0 0).mono
        (prod_mono Subset.rfl (interior_mono (Icc_subset_Icc_right kY6)))
    exact (ohi F hqF jw hpos hqH).congr
      (fun z hz => ohg 0 z.2 (interior_subset hz.2) z.1)
  have ag1 (i : ℕ) (t : ℝ) (hat : a < t) (htR : t ≤ R) :
      Qn 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x t, abb F c i t x⟩ : Qq (𝓡 n) M)) := by
    by_cases htS : t ≤ S
    · exact tHM i t hat htS
    · exact tHO i t ⟨(lt_of_not_ge htS).le, htR⟩
  have hclosed (r t : ℝ) (har : a < r) (hrt : r ≤ t) (htR : t ≤ R) (i : ℕ) :
      Qk
        (fun z : ℝ × ℝ =>
          (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : Qq (𝓡 n) M))
        (univ ×ˢ Icc r t) := by
    by_cases htS : t ≤ S
    · exact hi.dOp r t har hrt
        (fun u hu => ⟨har.le.trans hu.1, hu.2.trans htS⟩) i
    by_cases hSr : S ≤ r
    · exact (ohh i).mono (prod_mono Subset.rfl (Icc_subset_Icc hSr htR))
    have hrS : r ≤ S := (lt_of_not_ge hSr).le
    have hSt : S ≤ t := (lt_of_not_ge htS).le
    have hl := hi.dOp r S har hrS (Icc_subset_Icc_left har.le) i
    have hr := (ohh i).mono (prod_mono Subset.rfl (Icc_subset_Icc_right htR))
    have hu := hl.union_of_isClosed hr (isClosed_univ.prod isClosed_Icc)
      (isClosed_univ.prod isClosed_Icc)
    apply hu.mono
    intro z hz
    by_cases hzS : z.2 ≤ S
    · exact Or.inl ⟨mem_univ _, hz.2.1, hzS⟩
    · exact Or.inr ⟨mem_univ _, (lt_of_not_ge hzS).le, hz.2.2⟩
  have tHP := bsM hc hright
  have ohj (r t : ℝ) (har : a ≤ r) (hrt : r ≤ t) (htS : t ≤ S) (x : ℝ) :
      oc F c t x = oc F c r x * Real.exp
        (-∫ u in r..t, ajm F c u x + abB F c u x) :=
    kYn F hcS (hi.cG0 0) hrt
      (Icc_subset_Icc har htS) x
  have ohk (r t : ℝ) (hSr : S ≤ r) (hrt : r ≤ t) (htR : t ≤ R) (x : ℝ) :
      oc F c t x = oc F c r x * Real.exp
        (-∫ u in r..t, ajm F c u x + abB F c u x) :=
    kYn F tHP jpZ hrt
      (Icc_subset_Icc hSr htR) x
  have hcR := bsM hc (Icc_subset_Icc_right hRT)
  have oM (r t : ℝ) (har : a < r) (hrt : r ≤ t) (htR : t ≤ R) (x : ℝ) :
      oc F c t x = oc F c r x * Real.exp
        (-∫ u in r..t, ajm F c u x + abB F c u x) := by
    by_cases htS : t ≤ S
    · exact ohj r t har.le hrt htS x
    by_cases hSr : S ≤ r
    · exact ohk r t hSr hrt htR x
    have hrS : r ≤ S := (lt_of_not_ge hSr).le
    have hSt : S ≤ t := (lt_of_not_ge htS).le
    have hA := (jpK F hcR).2
    have tHQ : Qk
        (fun u => ajm F c u x + abB F c u x) (Icc r S) :=
      hA.comp (s := Icc r S) (f := fun u : ℝ => (x, u))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hu => ⟨mem_univ _, har.le.trans hu.1, hu.2.trans hSR.le⟩)
    have kY8 : Qk
        (fun u => ajm F c u x + abB F c u x) (Icc S t) :=
      hA.comp (s := Icc S t) (f := fun u : ℝ => (x, u))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hu => ⟨mem_univ _, haS.le.trans hu.1, hu.2.trans htR⟩)
    have hint := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (ContinuousOn.intervalIntegrable_of_Icc hrS tHQ)
      (ContinuousOn.intervalIntegrable_of_Icc hSt kY8)
    rw [ohk S t le_rfl hSt htR x, ohj r S har.le hrS le_rfl x,
      mul_assoc, ← Real.exp_add, ← neg_add, hint]
  exact ⟨R, hSR, hRT, og8 F
    (haS.trans hSR) hcR he hU heU hρ hρe ag1 hclosed oM⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {Z : Type w} [MetricSpace Z] [CompactSpace Z]
  {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle L, W)
local notation "J" => ((X × X) × X) × ℝ
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem tGn
    (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (gamma : Z → ℝ → M)
    (p8 : ∀ z, Function.Periodic (gamma z) L)
    (hC2 : ∀ z, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    (ajq : ∀ z x, jV (n := n) (gamma z) x ≠ 0)
    (Q : Z → J) (hQ : Continuous Q)
    (qO : ∀ z (x : ℝ),
      (Q z).1.1.1 (x : AddCircle L) = e (gamma z x) ∧
      (Q z).1.1.2 (x : AddCircle L) = deriv (fun y => e (gamma z y)) x ∧
      (Q z).1.2 (x : AddCircle L) = deriv (deriv (fun y => e (gamma z y))) x)
    (oM : ∀ z x, oc F (fun y _ => gamma z y) a x = (Q z).2)
    (z0 : Z) (hcenter : (Q z0).2 = 1)
    {a5n : ℝ} (bLs : 0 < a5n) (dlT : a5n < b - a)
    (eps : ℕ → ℝ) (oQ : ∀ j, 0 < eps j)
    (bfj : Tendsto eps atTop (𝓝 0)) :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    let jet := fun (z : S) (x : AddCircle L) =>
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) z x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) z x))
    ∃ (A : J →L[ℝ] S) (N : Set Z), IsClosed N ∧ z0 ∈ interior N ∧
      ∃ T : ℝ, ∃ hT : 0 < T, T ≤ a5n ∧ T ≤ 1 ∧
        ∃ (B : Set S) (u : S → aiB ((ℤ × Fin 2) × ι) T)
          (P : ℕ → Finset J) (R0 : ℝ),
          let K := Q '' N ∪ ⋃ j, (P j : Set J)
          let q := fun z => bOL (L := L) hT.le z (u z)
          IsOpen B ∧ A (Q z0) ∈ B ∧
          ContDiffOn ℝ ∞ (fun z => avR lambda z hT.le (u z)) B ∧
          IsCompact K ∧ A '' K ⊆ B ∧
          (∀ p ∈ K, (1 / 2 : ℝ) < p.2 ∧ p.2 < 3 / 2) ∧
          (∀ p ∈ K, ∀ x : ℝ,
            HasDerivAt (fun y : ℝ => p.1.1.1 (y : AddCircle L))
              (p.1.1.2 (x : AddCircle L)) x ∧
            HasDerivAt (fun y : ℝ => p.1.1.2 (y : AddCircle L))
              (p.1.2 (x : AddCircle L)) x) ∧
          (∀ p ∈ K, ∀ x : ℝ,
            p.1.1.1 (x : AddCircle L) ∈ U ∧
            e (ρ (p.1.1.1 (x : AddCircle L))) = p.1.1.1 (x : AddCircle L) ∧
            mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (p.1.1.1 (x : AddCircle L))
              (p.1.1.2 (x : AddCircle L)) ≠ 0) ∧
          (∀ p ∈ K, ∀ x : ℝ,
            oc F (fun y _ => ρ (p.1.1.1 (y : AddCircle L))) a x = p.2) ∧
          (∀ p ∈ K, ∀ x : AddCircle L,
            jet (A p) x = (p.1.1.1 x, p.1.1.2 x)) ∧
          (∀ j, (P j).Nonempty) ∧
          (∀ j p, p ∈ P j →
            ContDiff ℝ ∞ (fun x : ℝ => p.1.1.1 (x : AddCircle L)) ∧
            ContDiff ℝ ∞ (fun s : ℝ => arK (L := L) s (A p))) ∧
          (∀ j p, p ∈ P j → ∃ z ∈ N, dist p (Q z) < eps j) ∧
          (∀ j z, z ∈ N → ∃ p, p ∈ P j ∧ dist p (Q z) < eps j) ∧
          1 ≤ R0 ∧
          (∀ p ∈ K, ∀ κ : ℝ, 0 < κ → ∀ x : ℝ,
            abB F
              (fun y (_ : ℝ) => ρ (p.1.1.1 ((κ * y : ℝ) : AddCircle L))) a x ≤ R0) ∧
          ContinuousOn (fun z : S × (ℝ × ℝ) => q z.1 z.2.1 z.2.2) (B ×ˢ univ) ∧
          ContinuousOn (fun z : S × (ℝ × ℝ) => deriv (q z.1 z.2.1) z.2.2) (B ×ˢ univ) ∧
          (∀ z ∈ B, ∀ t, Function.Periodic (q z t) L) ∧
          (∀ z ∈ B, ∀ x : ℝ, q z 0 x = (jet z (x : AddCircle L)).1) ∧
          (∀ z ∈ B, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
            q z t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q z t x) (deriv (q z t) x) ≠ 0) ∧
          ∀ z ∈ B,
            ContDiffAt ℝ ∞ (fun s : ℝ => arK (L := L) s z) 0 →
            ContDiffOn ℝ ∞ (Function.uncurry (q z)) (Icc (0 : ℝ) T ×ˢ univ) ∧
            (∀ t : Icc (0 : ℝ) T, ContDiffAt ℝ ∞
              (fun s : ℝ => arK (L := L) s
                (avR lambda z hT.le (u z) t)) 0) ∧
            (∀ t ∈ Ioo (0 : ℝ) T, ∀ x, HasDerivAt (fun s => q z s x)
              (awC F ρ (a + t) (q z t x) (deriv (q z t) x) •
                  iteratedDeriv 2 (q z t) x +
                aHn F e ρ (a + t) (q z t x) (deriv (q z t) x)) t) ∧
            ((∀ x, q z 0 x = e (ρ (q z 0 x))) →
              ∀ t ∈ Icc (0 : ℝ) T, ∀ x, q z t x = e (ρ (q z t x))) := by
  classical
  dsimp only
  have hab : a < b := by linarith only [bLs, dlT]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  obtain ⟨A, hA⟩ := tGo (L := L) (ι := ι)
  let f : Z → ℝ → W := fun z x => e (gamma z x)
  have hf (z : Z) : ContDiff ℝ 2 (f z) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hC2 z)).contDiff
  have fH9 (z : Z) (x : ℝ) :
      HasDerivAt (fun y : ℝ => (Q z).1.1.1 (y : AddCircle L))
          ((Q z).1.1.2 (x : AddCircle L)) x ∧
        HasDerivAt (fun y : ℝ => (Q z).1.1.2 (y : AddCircle L))
          ((Q z).1.2 (x : AddCircle L)) x := by
    have h0 : (fun y : ℝ => (Q z).1.1.1 (y : AddCircle L)) = f z :=
      funext fun y => (qO z y).1
    have h1 : (fun y : ℝ => (Q z).1.1.2 (y : AddCircle L)) = deriv (f z) :=
      funext fun y => (qO z y).2.1
    constructor
    · rw [h0, (qO z x).2.1]
      exact ((hf z).differentiable (by norm_num) x).hasDerivAt
    · rw [h1, (qO z x).2.2]
      exact (((hf z).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt
  have aAt (z : Z) (x : ℝ) :
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f z x) (deriv (f z) x) =
        jV (n := n) (gamma z) x := by
    have hv : jV (n := n) (fun y => ρ (f z y)) x =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f z x) (deriv (f z) x) := by
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ f z) x) 1 = _
      erw [mfderiv_comp x
        ((hρ.contMDiffAt (hU.mem_nhds (heU (mem_range_self _)))).mdifferentiableAt (by simp))
        (((hf z).contMDiff x).mdifferentiableAt (by norm_num)),
        ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
      rfl
    have hid : (fun y => ρ (f z y)) = gamma z := funext fun y => hρe (gamma z y)
    rw [hid] at hv
    exact hv.symm
  have hT8 (z : Z) (x : ℝ) :
      (Q z).1.1.1 (x : AddCircle L) ∈ U ∧
        e (ρ ((Q z).1.1.1 (x : AddCircle L))) = (Q z).1.1.1 (x : AddCircle L) ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ ((Q z).1.1.1 (x : AddCircle L))
          ((Q z).1.1.2 (x : AddCircle L)) ≠ 0 := by
    rw [(qO z x).1, (qO z x).2.1]
    refine ⟨heU (mem_range_self _), by rw [hρe], ?_⟩
    rw [aAt]
    exact ajq z x
  have tGp (z : Z) (x : ℝ) :
      oc F (fun y _ => ρ ((Q z).1.1.1 (y : AddCircle L))) a x = (Q z).2 := by
    have heq : (fun (y : ℝ) (_ : ℝ) => ρ ((Q z).1.1.1 (y : AddCircle L))) =
        fun (y : ℝ) (_ : ℝ) => gamma z y := by
      funext y t
      rw [(qO z y).1, hρe]
    rw [heq]
    exact oM z x
  let E : (ι → ℝ) ≃L[ℝ] W := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let jet : S → AddCircle L → W × W := fun z x =>
    (E (akB (L := L) 1 0 (by omega) z x),
      E (akB (L := L) 1 1 (by omega) z x))
  have ogL (z : Z) (x : AddCircle L) :
      jet (A (Q z)) x = ((Q z).1.1.1 x, (Q z).1.1.2 x) :=
    Prod.ext ((hA (Q z) (fH9 z)).1 x).1 ((hA (Q z) (fH9 z)).1 x).2
  let K0 := range (jet (A (Q z0)))
  have hK0 : IsCompact K0 := isCompact_range
    ((E.continuous.comp (akB (L := L) 1 0 (by omega) (A (Q z0))).continuous).prodMk
      (E.continuous.comp (akB (L := L) 1 1 (by omega) (A (Q z0))).continuous))
  have hX5 : K0 ⊆ {z : W × W |
      z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [ogL]
    exact ⟨(hT8 z0 y).1, (hT8 z0 y).2.2⟩
  have aCM (x : AddCircle L) :
      awC F ρ a (jet (A (Q z0)) x).1 (jet (A (Q z0)) x).2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [ogL, (qO z0 y).1, (qO z0 y).2.1]
    unfold awC
    rw [aAt]
    change ((F.metric a).inner (ρ (e (gamma z0 y)))
      (jV (gamma z0) y) (jV (gamma z0) y))⁻¹ = 1
    rw [hρe, ← oY.cr6 F (fun x _ => gamma z0 x) a y, oM, hcenter]
    norm_num
  obtain ⟨T, hT, dOM, hT1, B, u, hB, hAB, abf,
      hqc, c81, hqp, ajO, cG6, kYz⟩ :=
    ogM F he hU heU hρ hρe hK0 hX5
      (A (Q z0)) bLs dlT (fun x => mem_range_self x) aCM
  let O : Set J := A ⁻¹' B ∩ (Prod.snd : J → ℝ) ⁻¹' Ioo (1 / 2) (3 / 2)
  have hO : IsOpen O := (hB.preimage A.continuous).inter (isOpen_Ioo.preimage continuous_snd)
  have hzO : Q z0 ∈ O := by
    refine ⟨hAB, ?_⟩
    change (1 / 2 : ℝ) < (Q z0).2 ∧ (Q z0).2 < 3 / 2
    rw [hcenter]
    constructor <;> norm_num
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp ((hO.preimage hQ).mem_nhds hzO)
  let N : Set Z := Metric.closedBall z0 (r / 2)
  have czr : IsClosed N := Metric.isClosed_closedBall
  have jpT : z0 ∈ interior N := Metric.ball_subset_interior_closedBall
    (Metric.mem_ball_self (half_pos hr))
  have hNO : ∀ z ∈ N, Q z ∈ O := fun z hz =>
    aQe ((Metric.closedBall_subset_ball (half_lt_self hr)) hz)
  let : CompactSpace N := isCompact_iff_compactSpace.mp czr.isCompact
  let : Nonempty N := ⟨⟨z0, interior_subset jpT⟩⟩
  let QN : N → J := fun z => Q z
  obtain ⟨P, bIh, fIa, tGq, a38, hKcompact, hKO⟩ :=
    tGr F ha he hU heU hρ hρe
      (fun z : N => gamma z) (fun z => p8 z) (fun z => hC2 z)
      (fun z => ajq z) QN (hQ.comp continuous_subtype_val)
      (fun z => qO z) (fun z => oM z) hO
      (by rintro _ ⟨z, rfl⟩; exact hNO z z.property) eps oQ bfj
  have hQN : range QN = Q '' N := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  rw [hQN] at hKcompact hKO
  let K : Set J := Q '' N ∪ ⋃ j, (P j : Set J)
  have fcV (p : J) (hp : p ∈ K) (x : ℝ) :
      HasDerivAt (fun y : ℝ => p.1.1.1 (y : AddCircle L))
          (p.1.1.2 (x : AddCircle L)) x ∧
        HasDerivAt (fun y : ℝ => p.1.1.2 (y : AddCircle L))
          (p.1.2 (x : AddCircle L)) x := by
    rcases hp with ⟨z, _hz, rfl⟩ | hp
    · exact fH9 z x
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      exact (fIa j p hj).2.2.2.2.2.1 x
  have grB (p : J) (hp : p ∈ K) (x : ℝ) :
      p.1.1.1 (x : AddCircle L) ∈ U ∧
        e (ρ (p.1.1.1 (x : AddCircle L))) = p.1.1.1 (x : AddCircle L) ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (p.1.1.1 (x : AddCircle L))
          (p.1.1.2 (x : AddCircle L)) ≠ 0 := by
    rcases hp with ⟨z, _hz, rfl⟩ | hp
    · exact hT8 z x
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      have hfix := (fIa j p hj).2.2.2.1 x
      have jpQ := (fIa j p hj).2.2.2.2.1 x
      rw [((fIa j p hj).2.2.2.2.2.1 x).1.deriv] at jpQ
      exact ⟨hfix.1, hfix.2, jpQ⟩
  have kYA (p : J) (hp : p ∈ K) (x : ℝ) :
      oc F (fun y _ => ρ (p.1.1.1 (y : AddCircle L))) a x = p.2 := by
    rcases hp with ⟨z, _hz, rfl⟩ | hp
    · exact tGp z x
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      exact (fIa j p hj).2.2.2.2.2.2 x
  obtain ⟨R0, hR0, hcap⟩ := tGs
    F ha he hU heU hρ hρe hKcompact fcV
      (fun p hp x => ⟨(grB p hp x).1, (grB p hp x).2.2⟩)
      (fun p hp x => (grB p hp x).2.1.symm)
  refine ⟨A, N, czr, jpT, T, hT, dOM, hT1, B, u, P, R0,
    hB, hAB, abf, hKcompact, ?_, ?_, fcV, grB, kYA, ?_,
    bIh, ?_, ?_, ?_, hR0, hcap, hqc, c81, hqp, ajO, cG6, kYz⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hKO hp).1
  · intro p hp
    exact (hKO hp).2
  · intro p hp x
    exact Prod.ext ((hA p (fcV p hp)).1 x).1 ((hA p (fcV p hp)).1 x).2
  · intro j p hp
    have hpK : p ∈ K := Or.inr (mem_iUnion.mpr ⟨j, hp⟩)
    exact ⟨(fIa j p hp).2.1, (hA p (fcV p hpK)).2 (fIa j p hp).2.1⟩
  · intro j p hp
    obtain ⟨z, hz⟩ := tGq j p hp
    exact ⟨z, z.property, hz⟩
  · intro j z hz
    exact a38 j ⟨z, hz⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tF9 [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qo (univ : Set M))
    {T : ℝ} (haT : a < T) (_hTb : T ≤ b) {J : Set ℝ}
    (hJ : J = Icc a T ∨ J = Ico a T) {c : ℝ → ℝ → M}
    (hc : akG F c J)
    (hi : bom F c J)
    (z5 : Qn 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c x a)) :
    bxP F c J := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Nonempty M := ⟨c 0 a⟩
  have haJ : a ∈ J := by
    rcases hJ with rfl | rfl
    · exact ⟨le_rfl, haT.le⟩
    · exact ⟨le_rfl, haT⟩
  have hint : interior J = Ioo a T := by
    rcases hJ with rfl | rfl
    · exact interior_Icc
    · exact interior_Ico
  have hsub {r s : ℝ} (har : a ≤ r) (hsT : s < T) : Icc r s ⊆ J := by
    rcases hJ with rfl | rfl
    · intro t ht
      exact ⟨har.trans ht.1, ht.2.trans hsT.le⟩
    · intro t ht
      exact ⟨har.trans ht.1, ht.2.trans_lt hsT⟩
  obtain ⟨T0, fHw, _hT0b, c0, hc0, fcG, _hi0, _hjoint0⟩ :=
    ogz F (fun x => c x a) (hc.periodic a haJ)
      z5 (hc.immersed a haJ)
  let L : ℝ := (a + min T T0) / 2
  have ham : a < min T T0 := lt_min haT fHw
  have haL : a < L := by dsimp only [L]; linarith
  have hLm : L < min T T0 := by dsimp only [L]; linarith
  have hLT : L < T := hLm.trans_le (min_le_left _ _)
  have ogA : L < T0 := hLm.trans_le (min_le_right _ _)
  have aap : ∀ t ∈ Icc a L, ∀ x, c x t = c0 x t :=
    fH5 F hcompact (bsM hc (hsub le_rfl hLT))
      (bsM hc0.1 (fun t ht => ⟨ht.1, ht.2.trans ogA.le⟩))
      (fun x => (fcG x).symm)
  have sO (tau : ℝ) (kB : tau ∈ Ioo a L) :
      Qn 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c x tau) := by
    have hs0 : Qn 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c0 x tau) :=
      hc0.2.comp_contMDiff (contDiff_id.prodMk contDiff_const).contMDiff
        (fun x => ⟨mem_univ x, by
          rw [interior_Icc]
          exact ⟨kB.1, kB.2.trans ogA⟩⟩)
    exact hs0.congr (fun x => aap tau ⟨kB.1.le, kB.2.le⟩ x)
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
    czj e hemb he hinj
  refine ⟨hc, ?_⟩
  intro z hz
  have ht : z.2 ∈ Ioo a T := by simpa only [hint] using hz.2
  let tau : ℝ := (a + min L z.2) / 2
  let s : ℝ := (z.2 + T) / 2
  have hamt : a < min L z.2 := lt_min haL ht.1
  have hat : a < tau := by dsimp only [tau]; linarith
  have htm : tau < min L z.2 := by dsimp only [tau]; linarith
  have htL : tau < L := htm.trans_le (min_le_left _ _)
  have htt : tau < z.2 := htm.trans_le (min_le_right _ _)
  have hts : z.2 < s := by dsimp only [s]; linarith [ht.2]
  have hsT : s < T := by dsimp only [s]; linarith [ht.2]
  have a0z : tau < s := htt.trans hts
  have abC : Icc tau s ⊆ J := hsub hat.le hsT
  obtain ⟨phi, d, jw, _hbij, _hpos, _hshift, hd, tGa, hrel⟩ :=
    jpR F hcompact hc hi hat a0z abC
  have axB : tau ∈ Icc tau s := ⟨le_rfl, a0z.le⟩
  obtain ⟨_hphis, hsmooth⟩ := tF2
    F he hU heU hρ hρe axB (bsM hc abC) hd
    (sO tau ⟨hat, htL⟩) (tGa tau axB) jw.continuous hrel
  have hlocal : Qd 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Ioo tau s) := by
    simpa only [interior_Icc] using hsmooth.2
  exact (hlocal.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨mem_univ _, htt, hts⟩)).contMDiffWithinAt
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space bY.aK7 bY.aK8
  bY.aK9 bY.bsl
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qp M] [Qw M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M] {K : oz n M}
theorem yDM (S : afq K)
    (P : agf K) (j : ℕ) (t : ℝ)
    (ht : t ∈ cia j) :
    ∀ x : (S.ar9 P j).apv.f9.carrier,
      ((S.ar9 P j).apv.m4.flow.connection t).aaO x := by
  apply (S.ar9 P j).apv.eSK t ht
  apply Eventually.of_forall
  intro k
  change ∀ x : (a4G (n := n) (M := M)).carrier,
    ((S.rescaling k).flow.shrink.connection (t + -1)).aaO x
  intro x
  rw [bY.fMl]
  exact (S.rescaling k).au2 (t + -1)
    (by have := jZP j; have := ht.2; change t < bUl j + 1 at this; linarith) _
theorem yDN (S : afq K)
    (P : agf K) (t : ℝ) (ht : t < 0)
    (x : (S.ar9 P 0).apv.f9.carrier) :
    ((S.jZ8 P).connection t).aaO x := by
  let j := fpu (t + 1)
  change ((S.cCQ P j).connection (t + 1)).aaO x
  rw [cCQ, bY.lhj]
  exact S.yDM P j (t + 1)
    (iCD (by linarith)) _
noncomputable def dee (S : afq K)
    (P : agf K) : ccf n where
  carrier := (S.ar9 P 0).apv.f9
  base := (S.ar9 P 0).apv.m4.base
  flow := S.jZ8 P
  complete := fun _ ht => S.yDO P ht
  au2 := S.yDN P
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
variable {m : ℕ} {M : Type} [Qb M] [T3Space M] [Qt M]
  [Qc (Qa ℝ (Fin (m + 1))) M] [Qe (𝓡 (m + 1)) ∞ M]
  (F : bY (m + 1) M (Iic 0))
theorem p57
    (m5 : ∀ t ≤ 0, ∀ x : M, ∀ v : Qh (𝓡 (m + 1)) x,
      0 ≤ (F.connection t).e4 x v v)
    {s : ℝ} (hs : s ≤ 0) (p x : M) :
    ((F.metric 0).edist p x).toReal ≤ ((F.metric s).edist p x).toReal := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hx : x ∈ (F.metric s).ball p r :=
    (ENNReal.lt_ofReal_iff_toReal_lt ((F.metric s).edist_ne_top p x)).mpr hr
  have hx' := F.ioW p r hs
    (fun t ht y _ v => m5 t ht y v) hx
  exact ((ENNReal.lt_ofReal_iff_toReal_lt ((F.metric 0).edist_ne_top p x)).mp hx').le
theorem yG4
    {a Λ r : ℝ} (ha : a < 0) (hΛ : 0 ≤ Λ) (hr : 0 < r) (O : M)
    (m5 : ∀ t ≤ 0, ∀ z : M, ∀ v : Qh (𝓡 (m + 1)) z,
      0 ≤ (F.connection t).e4 z v v)
    (j4 : ∀ t ∈ Icc a 0, ∀ z ∈ (F.metric 0).ball O (3 * r),
      ∀ v : Qh (𝓡 (m + 1)) z,
        (F.connection t).e4 z v v ≤ Λ * (F.metric t).inner z v v)
    (x y : M) (hx : x ∈ (F.metric 0).ball O r) (hy : y ∈ (F.metric 0).ball O r) :
    Tendsto (fun t => ((F.metric t).edist x y).toReal) (𝓝[<] 0)
      (𝓝 (((F.metric 0).edist x y).toReal)) := by
  have hu : Qr (fun t : ℝ => Real.exp (Λ * |t|) *
      ((F.metric 0).edist x y).toReal) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => Real.exp (Λ * |t|) *
      ((F.metric 0).edist x y).toReal) (𝓝[<] 0)
      (𝓝 (((F.metric 0).edist x y).toReal)) := by
    simpa only [abs_zero, mul_zero, Real.exp_zero, one_mul] using
      hu.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact F.p57 m5 ht.le x y
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds] with t ht hat
    have h := F.er3 (convex_Icc a 0)
      (fun s hs => hs.2) O r Λ hr ⟨ha.le, le_rfl⟩ ⟨hat.le, ht.le⟩
      (fun s hs z hz v => by
        rw [abs_of_nonneg (m5 s hs.2 z v)]
        exact j4 s hs z hz v) hx hy
    have hfinite : ENNReal.ofReal (Real.exp (Λ * |t - 0|)) *
        (F.metric 0).edist x y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((F.metric 0).edist_ne_top x y)
    simpa only [sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono hfinite h
theorem toReal_edist_le_add_on_closed_terminal_ball
    (hm : 0 < m) {a Λ scale r R : ℝ} (ha : a < 0)
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (m5 : ∀ t ≤ 0, ∀ x : M, ∀ v : Qh (𝓡 (m + 1)) x,
      0 ≤ (F.connection t).e4 x v v)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (hr : 0 < r)
    (aby : 4 * Real.exp (Λ * (0 - a)) * r ≤ R) (O : M)
    (j4 : ∀ t ∈ Icc a 0, ∀ z ∈ (F.metric 0).ball O R,
      ∀ v : Qh (𝓡 (m + 1)) z,
        (F.connection t).e4 z v v ≤ Λ * (F.metric t).inner z v v)
    (x y : M) (hx : x ∈ (F.metric 0).ball O r) (hy : y ∈ (F.metric 0).ball O r) :
    ((F.metric a).edist x y).toReal ≤ ((F.metric 0).edist x y).toReal +
      (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * (0 - a) := by
  let E := Real.exp (Λ * (0 - a))
  have hE : 0 < E := Real.exp_pos _
  have fTX : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg hΛ (by linarith))
  have aGy : 3 * r ≤ R := by
    change 4 * E * r ≤ R at aby
    nlinarith [mul_le_mul_of_nonneg_right fTX hr.le]
  have hxy : ((F.metric 0).edist x y).toReal < 2 * r := by
    let := (F.metric 0).toMetricSpace
    have hx' : dist x O < r := by
      simpa only [← (F.metric 0).toMetricSpace_ball, Metric.mem_ball] using hx
    have hy' : dist O y < r := by
      simpa only [← (F.metric 0).toMetricSpace_ball, Metric.mem_ball, dist_comm] using hy
    change dist x y < 2 * r
    linarith [dist_triangle x O y]
  have hlocal (t : ℝ) (ht : t ∈ Icc a 0) :
      ∃ ρ : ℝ, y ∈ (F.metric t).ball x ρ ∧
        ∀ z ∈ (F.metric t).ball x ρ, ∀ v : Qh (𝓡 (m + 1)) z,
          (F.connection t).e4 z v v ≤ Λ * (F.metric t).inner z v v := by
    have acM := F.er3 (convex_Icc a 0)
      (fun s hs => hs.2) O r Λ hr ⟨ha.le, le_rfl⟩ ht (fun s hs z hz v => by
        rw [abs_of_nonneg (m5 s hs.2 z v)]
        exact j4 s hs z (hz.trans_le (ENNReal.ofReal_le_ofReal aGy)) v) hx hy
    have hfinite : ENNReal.ofReal (Real.exp (Λ * |t - 0|)) *
        (F.metric 0).edist x y ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((F.metric 0).edist_ne_top x y)
    have hdist : ((F.metric t).edist x y).toReal ≤
        Real.exp (Λ * |t - 0|) * ((F.metric 0).edist x y).toReal := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
        ENNReal.toReal_mono hfinite acM
    have hexp : Real.exp (Λ * |t - 0|) ≤ E := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hΛ
      rw [sub_zero, abs_of_nonpos ht.2]
      linarith [ht.1]
    have be0 : ((F.metric t).edist x y).toReal < 3 * E * r := by
      have hle := hdist.trans (mul_le_mul_of_nonneg_right hexp ENNReal.toReal_nonneg)
      have hlt := mul_lt_mul_of_pos_left hxy hE
      nlinarith
    refine ⟨3 * E * r, ?_, ?_⟩
    · change (F.metric t).edist x y < ENNReal.ofReal (3 * E * r)
      rw [← ENNReal.ofReal_toReal ((F.metric t).edist_ne_top x y)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr be0
    · intro z hz v
      have lJf := F.ioW
        x (3 * E * r) ht.2 (fun s hs w _ wv => m5 s hs w wv) hz
      have lJg : z ∈ (F.metric 0).ball O R := by
        let := (F.metric 0).toMetricSpace
        have hx' : dist x O < r := by
          simpa only [← (F.metric 0).toMetricSpace_ball, Metric.mem_ball] using hx
        have hz' : dist z x < 3 * E * r := by
          simpa only [← (F.metric 0).toMetricSpace_ball, Metric.mem_ball] using lJf
        rw [← (F.metric 0).toMetricSpace_ball, Metric.mem_ball]
        have cQ : r + 3 * E * r ≤ R := by
          change 4 * E * r ≤ R at aby
          nlinarith [mul_le_mul_of_nonneg_right fTX hr.le]
        linarith [dist_triangle z x O]
      exact j4 t ht z lJg v
  have yG5 := F.yG4 ha hΛ hr O m5
    (fun t ht z hz v => j4 t ht z (hz.trans_le (ENNReal.ofReal_le_ofReal aGy)) v)
    x y hx hy
  have htime : Tendsto (fun b : ℝ =>
      (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * (b - a))
      (𝓝[<] 0) (𝓝 ((4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * (0 - a))) :=
    (by fun_prop : Continuous (fun b : ℝ =>
      (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * (b - a))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  apply ge_of_tendsto (yG5.add htime)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds] with b hb hab
  exact F.toReal_edist_le_add_of_ricci_upper_on_balls_intrinsic hm hab.le
    (fun t ht => by simpa only [interior_Iic, mem_Iio] using ht.2.trans_lt hb)
    (fun t ht => hc t (ht.2.trans hb.le))
    (fun t ht z v => m5 t (ht.2.trans hb.le) z v) hΛ jg x y
    (fun t ht => hlocal t ⟨ht.1, ht.2.trans hb.le⟩)
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoE (D : d5 3) : Qt D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem p6l
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ t ≤ 0,
      ((F k).connection t).aah m (p k) ≤ D := by
  obtain ⟨D, hD, axL⟩ := P.bfE m 4 4 1
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1] with k hk t ht
  have hshift : (fun s : ℝ => s + (t - 1)) '' Icc 0 1 ⊆ Iic 0 := by
    rintro _ ⟨s, hs, rfl⟩
    change s + (t - 1) ≤ 0
    linarith [hs.2]
  let Ft := (F k).translate (t - 1) hshift ordConnected_Icc
    (show (Icc (0 : ℝ) 1).Nontrivial from
      ⟨0, by norm_num, 1, by norm_num, by norm_num⟩)
  have hcompact : Qo (closure ((Ft.metric 0).ball (p k) 1)) := by
    change IsCompact (closure (((F k).metric (0 + (t - 1))).ball (p k) 1))
    exact ((F k).metric (0 + (t - 1))).aLd
      (hc k _ (by linarith)) (p k) 1
  have kq : ∀ s ∈ Icc 0 1, ∀ y ∈ (Ft.metric 0).ball (p k) 1,
      (Ft.connection s).iQ y ≤ 4 := by
    intro s hs y hy
    have aZ5 : y ∈ ((F k).metric (t - 1)).ball (p k) 1 := by
      simpa only [Ft, bY.translate, zero_add] using hy
    have hy0 := fpy C F P hop k (t - 1) (by linarith) (p k) 1 aZ5
    exact (le_abs_self _).trans (hbound k (s + (t - 1)) (by linarith [hs.2]) y
      (hy0.trans_le (ENNReal.ofReal_le_ofReal hk)))
  have lsz : p k ∈ (Ft.metric 0).ball (p k) (1 / 2) := by
    change (Ft.metric 0).edist (p k) (p k) < ENNReal.ofReal (1 / 2)
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    positivity
  have hder := axL (C k).carrier 1 (by norm_num) (by norm_num)
    Ft (p k) hcompact kq 1 (by norm_num) (p k) lsz
  change ((F k).connection (1 + (t - 1))).aah m (p k) ≤
    D / (1 : ℝ) ^ ((m : ℝ) / 2) at hder
  rw [show 1 + (t - 1) = t by ring, Real.one_rpow, div_one] at hder
  exact hder
private theorem p6m
    (P : auG) (k : ℕ) {D : ℝ}
    (hderiv : ∀ s ≤ 0, ((F k).connection s).aah 2 (p k) ≤ D)
    (hscalar : ∀ s ≤ 0, 0 ≤ ((F k).connection s).aF (p k) ∧
      ((F k).connection s).aF (p k) ≤ 1)
    (hop : ∀ s ≤ 0, ((F k).connection s).aaO (p k))
    {t : ℝ} (ht : t ≤ 0) :
    ((F k).connection 0).aF (p k) -
      ((F k).connection t).aF (p k) ≤ (3 ^ 3 * D + 2) * (0 - t) := by
  have hreg : Qk (fun s => ((F k).connection s).aF (p k))
      (Icc t 0) :=
    (P.azp (C k).carrier (Iic 0) (F k)).continuousOn.comp
      (f := fun s : ℝ => (s, p k))
      (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs.2, mem_univ _⟩)
  have aoC (s : ℝ) (hs : s ∈ interior (Icc t 0)) :
      Qs (fun u => ((F k).connection u).aF (p k))
        (((F k).connection s).laplacian ((F k).connection s).aF (p k) +
          2 * ((F k).connection s).z6 (p k)) s := by
    have hs0 : s < 0 := (show s ∈ Ioo t 0 from by simpa only [interior_Icc] using hs).2
    exact (P.ay4 (C k).carrier (Iic 0) (F k) s hs0.le (p k)).hasDerivAt
      (Iic_mem_nhds hs0)
  have hslope (s : ℝ) (hs : s ∈ interior (Icc t 0)) :
      deriv (fun u => ((F k).connection u).aF (p k)) s ≤ 3 ^ 3 * D + 2 := by
    have hs0 : s ≤ 0 := (interior_subset hs).2
    have aJ9 := P.acO 3 (C k).carrier ((F k).metric s) ((F k).connection s)
    have hnonneg := (hscalar s hs0).1
    have j4 := (hscalar s hs0).2
    have m5 : ∀ v, 0 ≤ ((F k).connection s).e4 (p k) v v := fun v =>
      (((F k).connection s).aH9 aJ9 (p k)
        (hop s hs0) v).1
    have aQ9 := ((F k).connection s).dDg
      aJ9 (p k) m5
    have ab7 := (((F k).connection s).fS2
      aJ9 (p k)).trans (mul_le_mul_of_nonneg_left (hderiv s hs0) (by positivity))
    have hsq : ((F k).connection s).aF (p k) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnonneg j4 2
    rw [(aoC s hs).deriv]
    norm_num at ab7 hsq ⊢
    nlinarith [le_abs_self (((F k).connection s).laplacian
      ((F k).connection s).aF (p k))]
  exact (convex_Icc t 0).image_sub_le_mul_sub_of_deriv_le hreg
    (fun s hs => (aoC s hs).differentiableAt.differentiableWithinAt)
    hslope t ⟨le_rfl, ht⟩ 0 ⟨ht, le_rfl⟩ ht
theorem j0g
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    (aiA : ∀ k, ((F k).connection 0).aF (p k) = 1)
    (hbase : ∀ k t, t ≤ 0 → ((F k).connection t).aF (p k) ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ k in atTop, ∀ t ∈ Icc (-δ) 0,
      (1 : ℝ) / 2 ≤ ((F k).connection t).aF (p k) := by
  obtain ⟨D, hD, hderiv⟩ := p6l C F p
    P hc hop L hL hbound 2
  let B := 3 ^ 3 * D + 2
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := min (1 / 2 : ℝ) (1 / (2 * B))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have aqE : δ ≤ 1 / 2 := min_le_left _ _
  have hδB : B * δ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp
      (show δ ≤ 1 / (2 * B) from min_le_right _ _)
    nlinarith
  refine ⟨δ, hδ, by linarith, ?_⟩
  filter_upwards [hderiv] with k hk t ht
  have hscalar (s : ℝ) (hs : s ≤ 0) :
      0 ≤ ((F k).connection s).aF (p k) ∧
        ((F k).connection s).aF (p k) ≤ 1 := by
    refine ⟨?_, hbase k s hs⟩
    exact (Real.sqrt_nonneg _).trans
      (((F k).connection s).cq0
        (P.acO 3 (C k).carrier ((F k).metric s) ((F k).connection s))
        (p k) (hop k s hs (p k)))
  have h := p6m C F p P k hk hscalar (fun s hs => hop k s hs (p k)) ht.2
  rw [aiA] at h
  have htime : B * (0 - t) ≤ B * δ :=
    mul_le_mul_of_nonneg_left (by linarith [ht.1]) hB.le
  change 1 - ((F k).connection t).aF (p k) ≤ B * (0 - t) at h
  linarith
theorem yGR
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    (aiA : ∀ k, ((F k).connection 0).aF (p k) = 1)
    (hbase : ∀ k t, t ≤ 0 → ((F k).connection t).aF (p k) ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ t ≤ 0,
      1 - ((F k).connection t).aF (p k) ≤ B * (0 - t) := by
  obtain ⟨D, hD, hderiv⟩ := p6l C F p
    P hc hop L hL hbound 2
  refine ⟨3 ^ 3 * D + 2, by positivity, ?_⟩
  filter_upwards [hderiv] with k hk t ht
  have hscalar (s : ℝ) (hs : s ≤ 0) :
      0 ≤ ((F k).connection s).aF (p k) ∧
        ((F k).connection s).aF (p k) ≤ 1 := by
    refine ⟨?_, hbase k s hs⟩
    exact (Real.sqrt_nonneg _).trans
      (((F k).connection s).cq0
        (P.acO 3 (C k).carrier ((F k).metric s) ((F k).connection s))
        (p k) (hop k s hs (p k)))
  have h := p6m C F p P k hk hscalar (fun s hs => hop k s hs (p k)) ht
  rwa [aiA] at h
end PoincareMT.bGs
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.aaI
theorem yFK
    {E : Type*} [Qj E] [Qu ℝ E]
    {f : ℝ → E} {a b τ C K D : ℝ}
    (hcont : Qk f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, Qm ℝ f t)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hτ : τ ∈ Icc a b) (oC : ‖f τ‖ ≤ D)
    (hbound : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ C + K * ‖f t‖)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖f t‖ ≤ max D 1 * Real.exp ((C + K) * |t - τ|) := by
  have hab : a ≤ b := ht.1.trans ht.2
  rcases hab.eq_or_lt with hab | hab
  · have htτ : t = τ := by linarith [ht.1, ht.2, hτ.1, hτ.2]
    simpa [htτ] using oC.trans (le_max_left D 1)
  have aAb {s v : ℝ} (hs : s ∈ Ioo a b) (hv : v ∈ Ioo a b) :
      ‖f s‖ ≤ max ‖f v‖ 1 * Real.exp ((C + K) * |s - v|) := by
    let g : ℝ → E := fun w => f (w + v)
    have hmem {w : ℝ} (hw : w ∈ Ioo (a - v) (b - v)) : w + v ∈ Ioo a b := by
      constructor <;> linarith [hw.1, hw.2]
    have hg {w : ℝ} (hw : w ∈ Ioo (a - v) (b - v)) :
        Qs g (deriv f (w + v)) w := by
      simpa only [g, Function.comp_def, id_eq, one_smul] using
        (hf _ (hmem hw)).hasDerivAt.scomp w ((hasDerivAt_id w).add_const v)
    have h := fgB
      (convex_Ioo (a - v) (b - v))
      (show (0 : ℝ) ∈ Ioo (a - v) (b - v) by constructor <;> linarith [hv.1, hv.2])
      (fun w hw => (hg hw).differentiableAt) hC hK
      (show ‖g 0‖ ≤ ‖f v‖ by simp [g])
      (fun w hw => (hg hw).deriv ▸ hbound _ (hmem hw))
      (show s - v ∈ Ioo (a - v) (b - v) by constructor <;> linarith [hs.1, hs.2])
    simpa [g] using h
  have hinterior {s : ℝ} (hs : s ∈ Ioo a b) :
      ‖f s‖ ≤ max D 1 * Real.exp ((C + K) * |s - τ|) := by
    have yFL : τ ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    have hright : ContinuousWithinAt
        (fun v => max ‖f v‖ 1 * Real.exp ((C + K) * |s - v|)) (Ioo a b) τ := by
      have hc := (hcont τ hτ).mono Ioo_subset_Icc_self
      fun_prop
    have h := ContinuousWithinAt.closure_le yFL continuousWithinAt_const hright
      (fun v hv => aAb hs hv)
    exact h.trans
      (mul_le_mul_of_nonneg_right (max_le_max oC le_rfl) (Real.exp_nonneg _))
  have bWK : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  apply ContinuousWithinAt.closure_le bWK
    ((hcont t ht).norm.mono Ioo_subset_Icc_self) (by fun_prop)
  exact fun s hs => hinterior hs
end PoincareMT.aaI
end
section
open Set
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.M30
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem yLt
    (n d : ℕ) (K Z : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {M : Type u} [Qb M] [T2Space M]
        [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ (F : bY n M (Icc (-T) 0))
        {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qd (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        ∀ {τ : ℝ}, τ ∈ Ioo (-T) 0 →
        ∀ {x : Qa ℝ (Fin n)}, x ∈ U →
        (∀ t ∈ Icc (-T) 0, ∀ v,
          a * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v ∧
          (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ j ≤ d, ∀ t ∈ Icc (-T) 0,
          (F.connection t).aah j (e x) ≤ K j) →
        (∀ j ≤ d, ‖iteratedFDeriv ℝ j ((F.metric τ).c7 e) x‖ ≤ Z j) →
        ∀ j ≤ d,
          (∀ t ∈ Icc (-T) 0,
            ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B) ∧
          (∀ s ∈ Icc (-T) 0, ∀ t ∈ Icc (-T) 0,
            ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x -
              iteratedFDeriv ℝ j ((F.metric s).c7 e) x‖ ≤ B * |t - s|) := by
  obtain ⟨B, hB, hbound⟩ :=
    aaI.jL0.{u} n d K Z hK ha hb
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ T hT hT1 F U hU e he hi τ hτ x hx hell kq oC
  have htime : -T < (0 : ℝ) := neg_neg_of_pos hT
  have hne : (Ioo (-T) 0).Nontrivial := by
    refine ⟨-T / 2, ⟨by linarith, by linarith⟩,
      -T / 4, ⟨by linarith, by linarith⟩, by linarith⟩
  let Fint := Poincare.Geometry.bY.ad8.asr F
    Ioo_subset_Icc_self ordConnected_Ioo hne
  have hinterior {s t : ℝ} (hs : s ∈ Ioo (-T) 0) (ht : t ∈ Ioo (-T) 0)
      (j : ℕ) (hj : j ≤ d) :
      ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B ∧
      ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x -
        iteratedFDeriv ℝ j ((F.metric s).c7 e) x‖ ≤ B * |t - s| := by
    let l := min τ (min s t)
    let r := max τ (max s t)
    have hl : l ∈ Ioo (-T) 0 :=
      ⟨lt_min hτ.1 (lt_min hs.1 ht.1), (min_le_left _ _).trans_lt hτ.2⟩
    have hr : r ∈ Ioo (-T) 0 :=
      ⟨hτ.1.trans_le (le_max_left _ _), max_lt hτ.2 (max_lt hs.2 ht.2)⟩
    have hsub : Icc l r ⊆ Ioo (-T) 0 :=
      fun _ hv => ⟨hl.1.trans_le hv.1, hv.2.trans_lt hr.2⟩
    have hlen : r - l ≤ 1 := by linarith [hl.1, hr.2]
    have yLu : τ ∈ Icc l r := ⟨min_le_left _ _, le_max_left _ _⟩
    have lu4 : s ∈ Icc l r :=
      ⟨(min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _)⟩
    have eO7 : t ∈ Icc l r :=
      ⟨(min_le_right _ _).trans (min_le_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    have h := hbound Fint isOpen_Ioo hU he hi hsub hlen yLu hx
      (fun v hv => hell v (Ioo_subset_Icc_self (hsub hv)))
      (fun q hq v hv => kq q hq v (Ioo_subset_Icc_self (hsub hv))) oC j hj
    exact ⟨h.1 t eO7, h.2 s lu4 t eO7⟩
  intro j hj
  let f := fun t => iteratedFDeriv ℝ j ((F.metric t).c7 e) x
  have hcont : Qk f (Icc (-T) 0) := by
    have nQ := aaI.cSA
      (F.bdY hU he) (uniqueDiffOn_Icc htime) hU j
    intro t ht
    exact ((nQ (t, x) ⟨ht, hx⟩).comp t
      (show ContDiffWithinAt ℝ ∞ (fun s : ℝ => (s, x)) (Icc (-T) 0) t from
        contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      (show MapsTo (fun s : ℝ => (s, x)) (Icc (-T) 0) (Icc (-T) 0 ×ˢ U) from
        fun _ hs => ⟨hs, hx⟩)).continuousWithinAt
  have hclosure {t : ℝ} (ht : t ∈ Icc (-T) 0) : t ∈ closure (Ioo (-T) 0) := by
    rwa [closure_Ioo htime.ne]
  change (∀ t ∈ Icc (-T) 0, ‖f t‖ ≤ B) ∧
    (∀ s ∈ Icc (-T) 0, ∀ t ∈ Icc (-T) 0, ‖f t - f s‖ ≤ B * |t - s|)
  constructor
  · intro t ht
    apply ContinuousWithinAt.closure_le (hclosure ht)
      ((hcont t ht).norm.mono Ioo_subset_Icc_self) continuousWithinAt_const
    exact fun s hs => (hinterior hs hs j hj).1
  · have hone {s : ℝ} (hs : s ∈ Ioo (-T) 0) {t : ℝ} (ht : t ∈ Icc (-T) 0) :
        ‖f t - f s‖ ≤ B * |t - s| := by
      apply ContinuousWithinAt.closure_le (hclosure ht)
        (((hcont t ht).sub continuousWithinAt_const).norm.mono Ioo_subset_Icc_self)
        (by fun_prop)
      exact fun v hv => (hinterior hs hv j hj).2
    intro s hs t ht
    apply ContinuousWithinAt.closure_le (hclosure hs)
      ((continuousWithinAt_const.sub (hcont s hs)).norm.mono Ioo_subset_Icc_self)
      (by fun_prop)
    exact fun v hv => hone hv ht
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem yLw
    {n : ℕ} {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T)
    {S : auw n (-T / 2) (T / 2)}
    (G : adL S)
    (F : ∀ k, bY n (S.carrier k).carrier (Icc (-T) 0))
    (d7 : ∀ k t, (F k).metric t = (S.flow k).flow.metric (t + T / 2))
    (q : G.f9.carrier) (x₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ (extChartAt (𝓡 n) q).target)
    (α : ℝ) :
    let Ω := Icc (-τ) 0 ×ˢ Metric.closedBall x₀ r
    let f := fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
      ((F (G.subsequence k)).metric z.1).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
          (extChartAt (𝓡 n) q).symm) z.2
    let g := fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
      (G.m4.flow.metric (z.1 + T / 2)).c7
        (extChartAt (𝓡 n) q).symm z.2
    (∀ᶠ k : ℕ in atTop, ∀ z ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      α * ‖v‖ ^ 2 ≤ f k z v v) →
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ z ∈ Ω,
      ‖iteratedFDerivWithin ℝ m (f k) Ω z‖ ≤ C) →
    ∃ B : (ℝ × EuclideanSpace ℝ (Fin n)) →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ B Ω ∧ EqOn B g (interior Ω) ∧
      (∀ z ∈ Ω, ∀ v w : EuclideanSpace ℝ (Fin n), B z v w = B z w v) ∧
      (∀ z ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
        α * ‖v‖ ^ 2 ≤ B z v v) ∧
      ∀ m : ℕ, TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ m (f k) Ω)
        (iteratedFDerivWithin ℝ m B Ω) atTop Ω := by
  classical
  intro Ω f g f0Y hbounds
  have hzero : -T / 2 < 0 ∧ 0 < T / 2 := by constructor <;> linarith
  let c := extChartAt (𝓡 n) q
  have hcompact : IsCompact Ω := isCompact_Icc.prod (isCompact_closedBall x₀ r)
  have hconvex : Convex ℝ Ω := (convex_Icc (-τ) 0).prod (convex_closedBall x₀ r)
  have hinterior : interior Ω = Ioo (-τ) 0 ×ˢ Metric.ball x₀ r := by
    simp only [Ω, interior_prod_eq, interior_Icc, interior_closedBall x₀ hr.ne']
  have hne : (interior Ω).Nonempty := by
    rw [hinterior]
    refine ⟨(-τ / 2, x₀), ⟨by linarith, by linarith⟩, Metric.mem_ball_self hr⟩
  have hc : ContinuousOn c.symm (Metric.closedBall x₀ r) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hball
  obtain ⟨N, hN⟩ := G.aoZ
    ((isCompact_closedBall x₀ r).image_of_continuousOn hc)
  have hsource : ∀ᶠ k : ℕ in atTop, ContDiffOn ℝ ∞ (f k) Ω := by
    filter_upwards [eventually_ge_atTop N] with k hk
    intro z hz
    have agz := G.auQ hk (hN (mem_image_of_mem _ hz.2))
    have hψ := (G.embedding k).aVQ (G.ae9 k) hzero agz
    have lC := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q
      (hball hz.2)).contMDiffAt (extChartAt_target_mem_nhds' (hball hz.2))
    have ht : z.1 ∈ Icc (-T) 0 := ⟨by linarith [hz.1.1], hz.1.2⟩
    exact ((F (G.subsequence k)).smooth.gDJ
      (hψ.comp z.2 lC) ht).mono (fun y hy =>
        ⟨⟨by linarith [hy.1.1], hy.1.2⟩, mem_univ _⟩)
  have hpoint : ∀ z ∈ interior Ω, Tendsto (fun k => f k z) atTop (𝓝 (g z)) := by
    intro z hz
    rw [hinterior] at hz
    have ht : z.1 + T / 2 ∈ Ioo (-T / 2) (T / 2) :=
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hx := hball (Metric.ball_subset_closedBall hz.2)
    simpa only [f, g, d7] using
      yLx G hzero q ht hx
  obtain ⟨B, hB, hBg, qO⟩ :=
    yLy
      hcompact.isClosed hconvex hne f g hsource (by
        intro K _ hKΩ m
        obtain ⟨C, hC, ae3⟩ := hbounds m
        exact ⟨C, hC, ae3.mono fun k hk x hx => hk x (hKΩ hx)⟩) hpoint
  have hconv (m : ℕ) := qO m Ω hcompact (Subset.refl Ω)
  have ae5 (z : ℝ × EuclideanSpace ℝ (Fin n)) (hz : z ∈ Ω) :
      Tendsto (fun k => f k z) atTop (𝓝 (B z)) := by
    simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → ℝ × EuclideanSpace ℝ (Fin n))).continuousAt.tendsto.comp
        ((hconv 0).tendsto_at hz)
  have heval (z : ℝ × EuclideanSpace ℝ (Fin n)) (hz : z ∈ Ω)
      (v w : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k => f k z v w) atTop (𝓝 (B z v w)) :=
    (continuous_eval_const w).continuousAt.tendsto.comp
      ((continuous_eval_const v).continuousAt.tendsto.comp (ae5 z hz))
  refine ⟨B, hB, hBg, ?_, ?_, hconv⟩
  · intro z hz v w
    apply tendsto_nhds_unique (heval z hz v w)
    apply (heval z hz w v).congr'
    exact Eventually.of_forall fun k => ((F (G.subsequence k)).metric z.1).symm _ _ _
  · intro z hz v
    exact ge_of_tendsto (heval z hz v v) (f0Y.mono fun k hk => hk z hz v)
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 600000 in
theorem yLO
    (bFE : c3z.{0, 0, 0, 0, 0})
    {n : ℕ} {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T)
    {S : auw n (-T / 2) (T / 2)}
    (G : adL S)
    (axR : ∀ k, bY n (S.carrier k).carrier (Icc (-T) 0))
    (F : bY n G.f9.carrier (Icc (-τ) 0)) :
    let f := fun (q : G.f9.carrier) k
        (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
      ((axR (G.subsequence k)).metric z.1).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
          (extChartAt (𝓡 n) q).symm) z.2
    let g := fun (q : G.f9.carrier)
        (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
      (F.metric z.1).c7 (extChartAt (𝓡 n) q).symm z.2
    (∀ (q : G.f9.carrier) (m : ℕ)
        (K : Set (ℝ × EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ Icc (-τ) 0 ×ˢ (extChartAt (𝓡 n) q).target →
      TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ m (f q k)
          (Icc (-τ) 0 ×ˢ (extChartAt (𝓡 n) q).target))
        (iteratedFDerivWithin ℝ m (g q)
          (Icc (-τ) 0 ×ˢ (extChartAt (𝓡 n) q).target)) atTop K) →
    ∀ (q : G.f9.carrier) (p : EuclideanSpace ℝ (Fin n)),
      p ∈ (extChartAt (𝓡 n) q).target →
      ∀ t ∈ Icc (-τ) 0, ∀ (r : ℕ) (a b : Fin n),
        Tendsto (fun k => iteratedFDeriv ℝ r
          (fun y => f q k (t, y)
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) p) atTop
          (𝓝 (iteratedFDeriv ℝ r
            (fun y => g q (t, y)
              (EuclideanSpace.basisFun (Fin n) ℝ a)
              (EuclideanSpace.basisFun (Fin n) ℝ b)) p)) := by
  classical
  intro f g qO q p hp t ht r a b
  let E := EuclideanSpace ℝ (Fin n)
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let B := E →L[ℝ] E →L[ℝ] ℝ
  let c := extChartAt (𝓡 n) q
  have hT : 0 < T := hτ.trans hτT
  have hzero : -T / 2 < 0 ∧ 0 < T / 2 := ⟨by linarith, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := 𝓡 n) q) p hp
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  let U := Metric.ball p ρ
  let iC5 := Metric.closedBall p ρ
  have hU : IsOpen U := Metric.isOpen_ball
  have mfs : IsCompact iC5 := isCompact_closedBall p ρ
  have hKc : iC5 ⊆ c.target :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hUc : U ⊆ c.target := Metric.ball_subset_closedBall.trans hKc
  have hpU : p ∈ U := Metric.mem_ball_self hρ
  have lC {y : E} (hy : y ∈ c.target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  obtain ⟨N, hN⟩ := G.aoZ
    (mfs.image_of_continuousOn
      ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc))
  let ψ (k : ℕ) : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun y => ((G.embedding k).toFun (0, y)).2
  have hmaps : ∀ᶠ k : ℕ in atTop,
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (ψ k ∘ c.symm) U := by
    filter_upwards [eventually_ge_atTop N] with k hk y hy
    have hx : c.symm y ∈ G.exhaustion k := G.auQ hk
      (hN (mem_image_of_mem c.symm (Metric.ball_subset_closedBall hy)))
    exact (((G.embedding k).aVQ (G.ae9 k)
      hzero hx).comp y (lC (hUc hy))).contMDiffWithinAt
  have cQ : Icc (-τ) (0 : ℝ) ⊆ Icc (-T) 0 := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  let D := Icc (-τ) (0 : ℝ) ×ˢ c.target
  let cTY := Icc (-τ) (0 : ℝ) ×ˢ U
  have hsource : ∀ᶠ k : ℕ in atTop, ContDiffOn ℝ ∞ (f q k) cTY := by
    filter_upwards [hmaps] with k hk
    exact ((axR (G.subsequence k)).bdY hU hk).mono
      (prod_mono cQ (Subset.refl _))
  have htarget : ContDiffOn ℝ ∞ (g q) cTY :=
    F.bdY hU
      ((contMDiffOn_extChartAt_symm (n := ∞) q).mono hUc)
  have hinter : D ∩ ((univ : Set ℝ) ×ˢ U) = cTY := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨hz.1.1, hz.2.2⟩
    · intro z hz
      exact ⟨⟨hz.1, hUc hz.2⟩, ⟨mem_univ _, hz.2⟩⟩
  have arT (v : ℝ × E → B) {z : ℝ × E} (hz : z ∈ cTY) :
      iteratedFDerivWithin ℝ r v cTY z = iteratedFDerivWithin ℝ r v D z := by
    rw [← hinter]
    exact iteratedFDerivWithin_inter_open (isOpen_univ.prod hU) ⟨mem_univ _, hz.2⟩
  have af9 : ({(t, p)} : Set (ℝ × E)) ⊆ cTY :=
    singleton_subset_iff.mpr ⟨ht, hpU⟩
  have hlocal : TendstoUniformlyOn
      (fun k => iteratedFDerivWithin ℝ r (f q k) cTY)
      (iteratedFDerivWithin ℝ r (g q) cTY) atTop ({(t, p)} : Set (ℝ × E)) := by
    refine ((qO q r {(t, p)} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, hp⟩)).congr ?_).congr_right ?_
    · exact Eventually.of_forall fun k z hz => (arT (f q k) (af9 hz)).symm
    · intro z hz
      exact (arT (g q) (af9 hz)).symm
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have ag1 := bFE hlocal (uniqueDiffOn_Icc (by linarith : -τ < (0 : ℝ)))
    hU af9 hsource htarget hr
  let L : B →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ b)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin n) ℝ a))
  let Lr := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin r => E) B ℝ L
  have heval := (Lr.uniformContinuous.comp_tendstoUniformlyOn ag1).tendsto_at
    (mem_singleton (t, p))
  have abE : ContDiffAt ℝ ∞ (fun y => g q (t, y)) p :=
    (F.metric t).aii (lC hp)
  change Tendsto (fun k => iteratedFDeriv ℝ r (L ∘ fun y => f q k (t, y)) p)
    atTop (𝓝 (iteratedFDeriv ℝ r (L ∘ fun y => g q (t, y)) p))
  rw [L.iteratedFDeriv_comp_left abE hr]
  refine heval.congr' ?_
  filter_upwards [hmaps] with k hk
  exact (L.iteratedFDeriv_comp_left
    (((axR (G.subsequence k)).metric t).aii
      (hk.contMDiffAt (hU.mem_nhds hpU))) hr).symm
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.oz
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qp M] [Qw M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
theorem waN
    (P : dS3.{u})
    (K : oz 3 M) (x : M) (v w : Qh (𝓡 3) x)
    (hv : (K.flow.metric 0).inner x v v = 1)
    (hw : (K.flow.metric 0).inner x w w = 1)
    (hvw : (K.flow.metric 0).inner x v w = 0)
    (hzero : (K.flow.connection 0).jW x v w v w = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ (F : bvZ) (q : aZ × ℝ → M),
      Function.Surjective q ∧ IsCoveringMap q ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q ∧
      (∀ t ≤ 0, ∀ (z : aZ × ℝ)
        (a b : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
        (K.flow.metric t).inner (q z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q z a)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q z b) = F.bmR t z a b) ∧
      (∀ t ≤ 0, ∀ z (a b : Qh (𝓡 2) z),
        (F.metric t).inner z a b =
          (c - 2 * t) * (ady 2).inner z a b) ∧
      ∀ (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) (l : ℝ),
        (∀ z, q (av0 L z.1, z.2 + l) = q z) → l = 0 := by
  obtain ⟨U, hU, hUT, hUc, hUm, hUb, juw, ae5s, hUs, hUsc,
    B, p, _, hsurj, hcover, hp, d7⟩ := K.pck
  obtain ⟨y, rfl⟩ := hsurj x
  let D := hp.mfderivToContinuousLinearEquiv (by simp) y
  let v' := D.symm v
  let w' := D.symm w
  have hv' : mfderiv (𝓡 3) (𝓡 3) p y v' = v := D.apply_symm_apply v
  have hw' : mfderiv (𝓡 3) (𝓡 3) p y w' = w := D.apply_symm_apply w
  have fSO : (B.flow.metric 0).inner y v' v' = 1 := by rw [d7, hv']; exact hv
  have lDQ : (B.flow.metric 0).inner y w' w' = 1 := by rw [d7, hw']; exact hw
  have horth : (B.flow.metric 0).inner y v' w' = 0 := by rw [d7, hv', hw']; exact hvw
  have aag : (B.flow.connection 0).jW y v' w' v' w' = 0 := by
    rw [(B.flow.connection 0).bdj (K.flow.connection 0)
      isOpen_univ hp.contMDiff.contMDiffOn (fun z _ => d7 0 z) (mem_univ y), hv', hw']
    exact hzero
  obtain ⟨N, hN, hT, hconn, hm, hb, lC, cj2, kJ, A, ⟨R⟩, e, he⟩ :=
    B.pcv P y v' w' fSO lDQ horth aag
  let : CompactSpace N := R.compact
  let : SimplyConnectedSpace N :=
    Poincare.Topology.wa1 e.toHomeomorph
  obtain ⟨c, hc, F, s, hs, jg⟩ := R.wa2
  let d := s.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let E := d.trans e
  have hE : ∀ t ≤ 0, ∀ (z : aZ × ℝ)
      (a b : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (B.flow.metric t).inner (E z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) E z a)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) E z b) = F.bmR t z a b := by
    intro t ht z a b
    have hd (c : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d z c =
          (mfderiv (𝓡 2) (𝓡 2) s z.1 c.1, c.2) := by
      change mfderiv _ _ (Prod.map s id) z c = _
      rw [mfderiv_prodMap (s.mdifferentiable (by simp) _)
        (mdifferentiableAt_id : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id z.2)]
      rw [mfderiv_id]
      rfl
    change (B.flow.metric t).inner (e (d z))
      (mfderiv _ _ (e ∘ d) z a) (mfderiv _ _ (e ∘ d) z b) = _
    rw [mfderiv_comp z (e.mdifferentiable (by simp) _) (d.mdifferentiable (by simp) _)]
    change (B.flow.metric t).inner (e (d z))
      (mfderiv _ _ e (d z) (mfderiv _ _ d z a))
      (mfderiv _ _ e (d z) (mfderiv _ _ d z b)) = _
    rw [he t ht, hd, hd]
    exact congrArg (fun r : ℝ => r + a.2 * b.2) (hs t ht z.1 a.1 b.1)
  let q := p ∘ E
  have hq : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q := by
    intro z
    exact (E.isLocalDiffeomorph z).comp (𝓡 3) M (hp _)
  refine ⟨c, hc, F, q, hsurj.comp E.surjective,
    hcover.comp_homeomorph E.toHomeomorph, hq, ?_, jg, ?_⟩
  · intro t ht z a b
    change (K.flow.metric t).inner (p (E z))
      (mfderiv _ _ (p ∘ E) z a) (mfderiv _ _ (p ∘ E) z b) = _
    rw [mfderiv_comp z (hp.mdifferentiable (by simp) _) (E.mdifferentiable (by simp) _)]
    change (K.flow.metric t).inner (p (E z))
      (mfderiv _ _ p (E z) (mfderiv _ _ E z a))
      (mfderiv _ _ p (E z) (mfderiv _ _ E z b)) = _
    rw [← d7]
    exact hE t ht z a b
  · intro L l av3
    let δ : Equiv.Perm (N × ℝ) :=
      ((s.toEquiv.symm.trans (av0 L).toEquiv).trans s.toEquiv).prodCongr
        (Equiv.addRight l)
    apply gC4.wa3
      K B.flow A.flow R.cSs e he hp.contMDiff hsurj
      (fun t _ => d7 t) δ l (fun _ => rfl)
    intro z
    change p (e (s (av0 L (s.symm z.1)), z.2 + l)) = p (e z)
    have h := av3 (s.symm z.1, z.2)
    change p (e (s (av0 L (s.symm z.1)), z.2 + l)) =
      p (e (s (s.symm z.1), z.2)) at h
    simpa only [s.apply_symm_apply] using h
end PoincareMT.oz
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.oz
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qp M] [Qw M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
theorem waF
    (P : dS3.{u})
    (K : oz 3 M) {b : ℝ} (hb : b ≤ 0)
    (x : M) (v w : Qh (𝓡 3) x)
    (hv : (K.flow.metric b).inner x v v = 1)
    (hw : (K.flow.metric b).inner x w w = 1)
    (hvw : (K.flow.metric b).inner x v w = 0)
    (hzero : (K.flow.connection b).jW x v w v w = 0) :
    ∃ (y : M) (a c : Qh (𝓡 3) y),
      (K.flow.metric 0).inner y a a = 1 ∧ (K.flow.metric 0).inner y c c = 1 ∧
      (K.flow.metric 0).inner y a c = 0 ∧
      (K.flow.connection 0).jW y a c a c = 0 := by
  obtain ⟨N, hN, hT, hconn, hm, ae5q, lC, cj2, kJ, bFs,
    L, p, _, hsurj, _, hp, d7⟩ := K.pck
  obtain ⟨y, rfl⟩ := hsurj x
  let D := hp.mfderivToContinuousLinearEquiv (by simp) y
  let v' := D.symm v
  let w' := D.symm w
  have hv' : mfderiv (𝓡 3) (𝓡 3) p y v' = v := D.apply_symm_apply v
  have hw' : mfderiv (𝓡 3) (𝓡 3) p y w' = w := D.apply_symm_apply w
  have fSO : (L.flow.metric b).inner y v' v' = 1 := by rw [d7, hv']; exact hv
  have lDQ : (L.flow.metric b).inner y w' w' = 1 := by rw [d7, hw']; exact hw
  have horth : (L.flow.metric b).inner y v' w' = 0 := by rw [d7, hv', hw']; exact hvw
  have aag : (L.flow.connection b).jW y v' w' v' w' = 0 := by
    rw [(L.flow.connection b).bdj (K.flow.connection b)
      isOpen_univ hp.contMDiff.contMDiffOn (fun z _ => d7 b z) (mem_univ y), hv', hw']
    exact hzero
  obtain ⟨A⟩ := P.normalization N L y b hb
  let a := (Real.sqrt A.scale)⁻¹ • v'
  let c := (Real.sqrt A.scale)⁻¹ • w'
  have ha : (A.target.flow.metric 0).inner y a a = 1 :=
    (A.dS4 y v' v').trans fSO
  have hc : (A.target.flow.metric 0).inner y c c = 1 :=
    (A.dS4 y w' w').trans lDQ
  have hac : (A.target.flow.metric 0).inner y a c = 0 :=
    (A.dS4 y v' w').trans horth
  have hz : (A.target.flow.connection 0).jW y a c a c = 0 := by
    have heq := A.jJQ y v' w'
    change (A.target.flow.connection 0).oH y a c = _ at heq
    simpa only [aO.oH, ha, hc, hac, aag,
      zero_div, one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] using heq
  obtain ⟨S, hS, hST, b6w, hSm, hSb, pcu, ae5r, oR1, B, ⟨R⟩, e, _⟩ :=
    A.target.pcv P y a c ha hc hac hz
  let : CompactSpace S := R.compact
  exact (L.flow.metric 0).waE
    e.toHomeomorph (L.flow.connection 0) (L.complete 0 le_rfl)
    (K.flow.metric 0) (K.flow.connection 0) hp.contMDiff (d7 0)
    (fun z v w => (K.flow.connection 0).aLF
      z (K.au2 0 le_rfl z) v w)
end PoincareMT.oz
end
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 500000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem we8
    (F : bY n M (Iic 0))
    {U : Set E} (hU : IsOpen U) {f : E → M}
    (hf : Qd (𝓡 n) (𝓡 n) ∞ f U)
    {K : Set E} (hK : Qo K) (hKU : K ⊆ U)
    {r : ℝ} (hr : 0 < r) {ι : Type*} {l : Filter ι}
    {s : ι → ℝ} (hs : Tendsto s l (𝓝 r)) (m : ℕ) :
    Qv
      (fun k (z : ℝ × E) => iteratedFDeriv ℝ m
        (fun x => s k • (F.metric (z.1 / s k)).c7 f x) z.2)
      (fun z => iteratedFDeriv ℝ m
        (fun x => r • (F.metric (z.1 / r)).c7 f x) z.2)
      l (Icc (-1 : ℝ) 0 ×ˢ K) := by
  let A : Set ℝ := Icc (r / 2) (2 * r)
  let V : Set (ℝ × E) := Icc (-1 : ℝ) 0 ×ˢ K
  let B := fun (a : ℝ) (z : ℝ × E) => a •
    iteratedFDeriv ℝ m ((F.metric (z.1 / a)).c7 f) z.2
  have hapos {a : ℝ} (ha : a ∈ A) : 0 < a := (half_pos hr).trans_le ha.1
  have aox : Qk
      (fun z : ℝ × E => iteratedFDeriv ℝ m
        ((F.metric z.1).c7 f) z.2) (Iic 0 ×ˢ U) :=
    (aaI.cSA
      (F.bdY hU hf) (uniqueDiffOn_Iic 0) hU m).continuousOn
  have afe : Qk (fun p : ℝ × (ℝ × E) => B p.1 p.2) (A ×ˢ V) := by
    have jg : Qk (fun p : ℝ × (ℝ × E) => p.1) (A ×ˢ V) :=
      continuous_fst.continuousOn
    have htime : Qk (fun p : ℝ × (ℝ × E) => (p.2.1 / p.1, p.2.2))
        (A ×ˢ V) :=
      ((continuousOn_snd.fst.div continuousOn_fst
        (fun p hp => (hapos hp.1).ne')).prodMk continuousOn_snd.snd)
    have hcomp := aox.comp htime (fun p hp =>
      ⟨div_nonpos_of_nonpos_of_nonneg hp.2.1.2 (hapos hp.1).le, hKU hp.2.2⟩)
    exact jg.smul hcomp
  have hcompact : Qo (A ×ˢ V) := isCompact_Icc.prod (isCompact_Icc.prod hK)
  have hrA : r ∈ A := by constructor <;> linarith
  have hAn : A ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have huniform : Qv B (B r) (𝓝[A] r) V :=
    UniformContinuousOn.tendstoUniformlyOn (F := B)
      (hcompact.uniformContinuousOn_of_continuous afe) hrA
  rw [nhdsWithin_eq_nhds.mpr hAn] at huniform
  have z8 : Qv (fun k => B (s k)) (B r) l V :=
    fun W hW => hs.eventually (huniform W hW)
  have nQ (a : ℝ) (z : ℝ × E) (hz : z ∈ V) :
      iteratedFDeriv ℝ m
        (fun x => a • (F.metric (z.1 / a)).c7 f x) z.2 = B a z := by
    exact iteratedFDeriv_const_smul_apply'
      (((F.metric (z.1 / a)).aii
        (hf.contMDiffAt (hU.mem_nhds (hKU hz.2)))).of_le
          (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
  exact (z8.congr (Eventually.of_forall fun k z hz => (nQ (s k) z hz).symm)).congr_right
    (fun z hz => (nQ r z hz).symm)
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aGJ
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae5b (C : d5.{0} 3) :
    Qt C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {kappa : ℝ} {source target : awl kappa}
  {U : Set target.carrier.carrier}
  (e : aGJ (source := source) (target := target)
    (Iic 0 ×ˢ U))
theorem fj0 {t : ℝ} (ht : t ≤ 0) :
    Qd (𝓡 3) (𝓡 3) ∞ (fun x => (e.toFun (t, x)).2) U := by
  exact contMDiff_snd.comp_contMDiffOn
    (e.cuy.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x hx => ⟨ht, hx⟩))
theorem lDk
    (hU : IsOpen U)
    (nT : ∀ s t : ℝ, ∀ x ∈ U, s ≤ 0 → t ≤ 0 →
      (e.toFun (s, x)).2 = (e.toFun (t, x)).2)
    (q : target.carrier.carrier) (a b : Fin 3) {t : ℝ} (ht : t ≤ 0)
    {x : Qa ℝ (Fin 3)}
    (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (hxU : (extChartAt (𝓡 3) q).symm x ∈ U) :
    dDn e q a b (t, x) =
      (source.flow.flow.metric t).c7
        ((fun y => (e.toFun (0, y)).2) ∘ (extChartAt (𝓡 3) q).symm) x
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  let ψ := fun y => (e.toFun (0, y)).2
  have heq : (fun y => (e.toFun (t, y)).2) =ᶠ[𝓝 ((extChartAt (𝓡 3) q).symm x)] ψ :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) (fun y hy => nT t 0 y hy ht le_rfl)
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx).contMDiffAt
    (extChartAt_target_mem_nhds' hx)
  have he := (e.fj0 (t := 0) le_rfl).contMDiffAt
    (hU.mem_nhds hxU)
  have hd : mfderiv (𝓡 3) (𝓡 3) (ψ ∘ (extChartAt (𝓡 3) q).symm) x =
      (mfderiv (𝓡 3) (𝓡 3) ψ ((extChartAt (𝓡 3) q).symm x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm x) :=
    mfderiv_comp x (he.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  unfold dDn dDo
  dsimp only
  rw [heq.eq_of_nhds, heq.mfderiv_eq]
  unfold RiemannianMetric.c7
  erw [hd]
  rfl
theorem v84
    (hU : IsOpen U)
    (nT : ∀ s t : ℝ, ∀ x ∈ U, s ≤ 0 → t ≤ 0 →
      (e.toFun (s, x)).2 = (e.toFun (t, x)).2)
    (q : target.carrier.carrier) (a b : Fin 3) :
    Qf ℝ ∞ (dDn e q a b)
      (Iic 0 ×ˢ ((extChartAt (𝓡 3) q).target ∩
        (extChartAt (𝓡 3) q).symm ⁻¹' U)) := by
  let V := (extChartAt (𝓡 3) q).target ∩ (extChartAt (𝓡 3) q).symm ⁻¹' U
  have hV : IsOpen V :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  have he : Qd (𝓡 3) (𝓡 3) ∞
      ((fun y => (e.toFun (0, y)).2) ∘ (extChartAt (𝓡 3) q).symm) V :=
    (e.fj0 (t := 0) le_rfl).comp
      ((contMDiffOn_extChartAt_symm (n := ∞) q).mono inter_subset_left)
      (fun x hx => hx.2)
  have hs := (source.flow.flow.bdY hV he)
    |>.clm_apply (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))
    |>.clm_apply (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
  apply hs.congr
  intro p hp
  exact e.lDk hU nT q a b hp.1 hp.2.1 hp.2.2
end PoincareMT.aGJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem jLX
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (hzero : 0 ∈ Ioo T' T)
    {c : ℝ}
    (hscalar : ∀ᶠ k in atTop,
      c ≤ ((S.flow k).flow.connection 0).aF (S.flow k).base) :
    c ≤ (n : ℝ) ^ 2 *
      (G.m4.flow.connection 0).iQ G.m4.base := by
  apply ge_of_tendsto (tendsto_const_nhds.mul
    (G.gDE 0 hzero G.m4.base) (a := (n : ℝ) ^ 2))
  filter_upwards [G.ahP.tendsto_atTop.eventually hscalar] with k hk
  rw [congrArg Prod.snd (G.ay7 k)]
  exact hk.trans ((le_abs_self _).trans
    (((S.flow (G.subsequence k)).flow.connection 0).bkD
      (S.flow (G.subsequence k)).base))
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qp M] [Qw M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem u92
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) [PreconnectedSpace U]
    (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (R : M → ℝ) (hR : ContinuousOn R T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        R y ≤ 2 * R z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < R x)
    (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (D : aO (ag0 g U))
    (hsec : D.ahW) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ),
      E ∉ range ((↑) : U → UniformSpace.Completion U) → 0 < alpha →
      (∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
        ∀ x : U, c < (A.inverse x).2 →
          dist (x : UniformSpace.Completion U) E < eta) →
      (∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x) →
      (∀ p q : U, 0 < f p → 0 < f q →
        ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (mu s) (mu t) =
              ENNReal.ofReal |s - t| * (ag0 g U).edist p q) →
      ∃ m : PseudoMetricSpace (au1 E alpha),
        letI := m
        TotallyBounded (univ : Set (au1 E alpha)) ∧
        CompactSpace (UniformSpace.Completion (au1 E alpha)) ∧
        (∀ P Q : au1 E alpha, dist P Q ≤ 2) ∧
        (∀ P Q : au1 E alpha, Tendsto
          (fun p : ℝ × ℝ => bhn (fun s t => dist (P.point s) (Q.point t)) p.1 p.2)
          ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (dist P Q ^ 2))) ∧
        (∀ P Q : au1 E alpha, Tendsto
          (fun h : ℝ => dist (P.point h) (Q.point h) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (dist P Q))) ∧
        (∀ P Q : au1 E alpha, ∀ r s : ℝ, 0 < r → 0 < s → Tendsto
          (fun h : ℝ => dist (P.point (h * r)) (Q.point (h * s)) / h)
          (𝓝[>] (0 : ℝ))
          (𝓝 (Real.sqrt ((r - s) ^ 2 + r * s * dist P Q ^ 2)))) ∧
        (∀ P Q : au1 E alpha, ∀ s ∈ Ioo (0 : ℝ) P.length,
          ∀ t ∈ Ioo (0 : ℝ) Q.length,
            bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ dist P Q ^ 2) ∧
        ∀ P Q : au1 E alpha,
          dist P Q = 0 ↔ au1.idY P Q := by
  let := aD6 g U hfinite
  intro E alpha abY aal htail avZ aDQ
  obtain ⟨K, hK, j4, abE⟩ := oPZ
    T A U hU f hfinite D hsec E alpha aal htail avZ aDQ
  obtain ⟨m, hm⟩ := oP0 E alpha K hK j4 abE
  refine ⟨m, ?_⟩
  let := m
  obtain ⟨hdiam, aox, ayt, nT, hstrict, hzero⟩ := hm
  have oP1 := u93 T A U hU hA R hR hratio
    bjc f hfinite E alpha abY aal htail avZ aDQ m aox
  exact ⟨oP1, UniformSpace.Completion.u94 oP1,
    hdiam, aox, ayt, nT, hstrict, hzero⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nF
def vaj
    {M : Type*} [Qb M] [T2Space M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {X : Set M}
    {S : Type*}
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (gxP : S → S → ℝ≥0∞) : Prop :=
    letI c0Z : MetricSpace U := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ), 0 < alpha →
      E ∉ range ((↑) : U → UniformSpace.Completion U) →
      let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
      (∀ p : U, r p < alpha → 0 < f p) →
      (∀ p : U, 0 < f p → ∃ gamma : ℝ → U,
        gamma 0 = p ∧ Isometry (fun t : Ico (0 : ℝ) (r p) => gamma t.1) ∧
        (∀ s ∈ Ico (0 : ℝ) (r p), ∀ t ∈ Ico (0 : ℝ) (r p),
          dist (gamma s) (gamma t) = |s - t|) ∧
        (∀ t ∈ Ico (0 : ℝ) (r p), r (gamma t) = r p - t) ∧
        ∀ t ∈ Ico (0 : ℝ) (r p), (3 / 4 : ℝ) ≤ (A.inverse (gamma t)).2) →
      ∀ cRt : PseudoMetricSpace (au1 E alpha),
        letI := cRt
        CompactSpace (UniformSpace.Completion (au1 E alpha)) →
        (∀ P Q : au1 E alpha,
          ∀ s ∈ Ioo (0 : ℝ) P.length, ∀ t ∈ Ioo (0 : ℝ) Q.length,
            bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ dist P Q ^ 2) →
        (∀ P Q : au1 E alpha, ∀ r s : ℝ, 0 < r → 0 < s → Tendsto
          (fun h : ℝ => dist (P.point (h * r)) (Q.point (h * s)) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (aYZ r s (dist P Q)))) →
        ∀ (x : ℕ → S → U) (q : ℕ → U) (R : ℕ → ℝ)
          (aja : ∀ i, 0 < R i) (dRf : Tendsto R atTop atTop)
          (a m : ℝ) (hm : 0 < m) (ham : a ≤ m)
          (hcenter : Tendsto (fun i => Real.sqrt (R i) * r (q i)) atTop (𝓝 m))
          (tO : ∀ᶠ i in atTop, ∀ u : S,
            Real.sqrt (R i) * dist (x i u) (q i) ≤ 3 * a / 64)
          (jBv : ∀ u v : S, gxP u v ≠ ⊤)
          (hsource : ∀ u v : S, Tendsto
            (fun i => Real.sqrt (R i) * dist (x i u) (x i v))
            atTop (𝓝 (gxP u v).toReal))
          (adp : ∀ z w v : UniformSpace.Completion (au1 E alpha),
            ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
              aYZ r t (dist z v) ≤
                aYZ r s (dist z w) + aYZ s t (dist w v)),
          letI := caZ (half_pos hm)
            ((half_le_self hm.le).trans
              (le_mul_of_one_le_left hm.le (by norm_num : (1 : ℝ) ≤ 2))) adp
          ∃ j : S → b1g
              (UniformSpace.Completion (au1 E alpha)) (m / 2) (2 * m),
            (∀ u v : S, edist (j u) (j v) = gxP u v) ∧
            ∀ u : S, ((j u).2 : ℝ) ∈ Icc (3 * m / 4) (5 * m / 4)
theorem u9I
    {M : Type*} [Qb M] [T2Space M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {X : Set M} {S : Type*}
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (gxP : S → S → ℝ≥0∞) :
    vaj T A U f hfinite gxP := by
  let c0Z : MetricSpace U := aD6 g U hfinite
  intro E alpha aal abY
  dsimp only
  intro avZ dAv cRt
  let := cRt
  intro hcompact j4 abK x q R aja dRf a m hm ham hcenter tO
    jBv hsource adp
  let := hcompact
  have hab : m / 2 ≤ 2 * m := by linarith only [hm]
  let := caZ (half_pos hm) hab adp
  obtain ⟨F, ll1, ll2⟩ :=
    vak T A U f hfinite
      E alpha aal abY avZ dAv cRt hcompact j4 abK
        (m / 2) (2 * m) (half_pos hm) hab adp
  obtain ⟨j, _hcommon, ll3, gxO⟩ :=
    u9q (S := S) (X := U)
      (L := UniformSpace.Completion (au1 E alpha))
      E x q R aja dRf (a := a) (m := m) hm ham hcenter tO
      gxP jBv hsource adp
        F ll1 ll2
  exact ⟨j, ll3, gxO⟩
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem u7o :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T3Space M]
        (g : RiemannianMetric 3 M) (D : aO g) (X : Set M)
        (T : auu g X) (A : ae2 T.carrier)
        (U : TopologicalSpace.Opens M) [PreconnectedSpace U],
        (U : Set M) = A.tail true (1 / 2) → IsCompact (frontier (U : Set M)) →
        at2 T.carrier A.asu T.cylinder.asu →
        ∀ C0 : axp g, (U : Set M) ⊆ C0.X → C0.epsilon ≤ oB →
        (∀ i ∈ T.chain.shape.active,
          ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
            D.aF y ≤ 2 * D.aF z) →
        (∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
          ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < D.aF x) →
        (∀ x : U, 0 < D.aF x) →
        ∀ (f : M → ℝ)
          (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
          (DU : aO (ag0 g U)),
        DU.ahW →
        letI := aD6 g U hfinite
        ∀ (E : UniformSpace.Completion U) (alpha : ℝ),
          E ∉ range ((↑) : U → UniformSpace.Completion U) → 0 < alpha →
          (∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
            ∀ x : U, c < (A.inverse x).2 →
              dist (x : UniformSpace.Completion U) E < eta) →
          (∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x) →
          (∀ p q : U, 0 < f p → 0 < f q →
            ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
              (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
                (ag0 g U).edist (mu s) (mu t) =
                  ENNReal.ofReal |s - t| * (ag0 g U).edist p q) →
          ∀ P Q : au1 E alpha, ¬au1.idY P Q →
            ∃ (eta B rho : ℝ) (phi : ℕ → ℕ),
              0 < eta ∧ eta ≤ P.length ∧ 0 < B ∧ 0 < rho ∧
              rho ∈ Icc (1 / 16 : ℝ) B ∧ StrictMono phi ∧
              let d : ℕ → ℝ := fun i => eta / ((phi i : ℝ) + 2)
              let x : ℕ → U := fun i => P.point (d i)
              let R : ℕ → ℝ := fun i => D.aF (x i)
              (∀ i : ℕ, d i ∈ Ioo (0 : ℝ) eta ∧ d i < P.length ∧
                dist (x i : UniformSpace.Completion U) E = d i ∧
                (3 / 4 : ℝ) ≤ (A.inverse (x i)).2 ∧ 0 < R i ∧
                (1 / 16 : ℝ) < R i * d i ^ 2 ∧ R i * d i ^ 2 ≤ B) ∧
              Tendsto d atTop (𝓝[>] (0 : ℝ)) ∧
              Tendsto (fun i => (x i : UniformSpace.Completion U)) atTop (𝓝 E) ∧
              Tendsto R atTop atTop ∧
              Tendsto (fun i => R i * d i ^ 2) atTop (𝓝 rho) ∧
              Tendsto (fun i => Real.sqrt (R i) * d i) atTop (𝓝 (Real.sqrt rho)) ∧
              Tendsto (fun i => 1 / Real.sqrt (R i)) atTop (𝓝[>] (0 : ℝ)) ∧
              Tendsto (fun i => dist (x i : UniformSpace.Completion U) E /
                (1 / Real.sqrt (R i))) atTop (𝓝 (Real.sqrt rho)) := by
  obtain ⟨oB, aQs, b50, vab⟩ :=
    u9N.{u}
  refine ⟨oB, aQs, b50, ?_⟩
  intro M _ _ _ _ _ _ _ g D X T A U _ hU cW hA C0 vac hC0
    hratio bjc mo f hfinite DU hsec
  let := aD6 g U hfinite
  intro E alpha abY aal htail avZ aDQ P Q aDj
  have ju : ∀ x : U, dist (x : UniformSpace.Completion U) E < alpha →
      (3 / 4 : ℝ) ≤ (A.inverse x).2 :=
    oP2 T A U f hfinite
      E alpha avZ aDQ
  have jBA (S : au1 E alpha) (s : ℝ)
      (hs : s ∈ Ioc (0 : ℝ) S.length) :
      (3 / 4 : ℝ) ≤ (A.inverse (S.point s)).2 := by
    apply ju
    rw [S.radius s hs]
    have uj := S.length_lt
    linarith only [hs.2, uj, aal]
  obtain ⟨K, hK, hstrict, abE⟩ :=
    oPZ T A U hU f hfinite DU hsec
      E alpha aal htail avZ aDQ
  obtain ⟨m, hm⟩ := oP0 E alpha K hK hstrict abE
  let := m
  obtain ⟨_hdiam, aox, _hequal, _hfixed, _hupper, hzero⟩ := hm
  have hnonzero : dist P Q ≠ 0 := fun h => aDj ((hzero P Q).mp h)
  have vad : 0 < dist P Q := lt_of_le_of_ne dist_nonneg hnonzero.symm
  obtain ⟨vae, B, jBB, jBC, hB, j4⟩ :=
    vaf T A U hU hA D hratio bjc
      mo hfinite E abY alpha P Q (dist P Q ^ 2)
      (sq_pos_of_pos vad) (aox P Q) (jBA P) (jBA Q)
  obtain ⟨oP5, vag, hfloor⟩ :=
    vab M g D X T A U hU cW C0 vac hC0 bjc hfinite E abY
  let eta : ℝ := min vae oP5
  have jh : 0 < eta := lt_min jBB vag
  have dAm : eta ≤ P.length := (min_le_left _ _).trans jBC
  have ad7 (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) eta) :
      (1 / 16 : ℝ) < D.aF (P.point s) * s ^ 2 ∧
        D.aF (P.point s) * s ^ 2 ≤ B := by
    have hsP : s ∈ Ioc (0 : ℝ) P.length := ⟨hs.1, hs.2.le.trans dAm⟩
    have cQ : dist (P.point s : UniformSpace.Completion U) E < oP5 := by
      rw [P.radius s hsP]
      exact hs.2.trans_le (min_le_right _ _)
    have hlo := hfloor (P.point s) (jBA P s hsP) cQ
    rw [P.radius s hsP] at hlo
    exact ⟨hlo, j4 s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩⟩
  obtain ⟨rho, jD, phi, jw, z4⟩ :=
    Real.vah
      (fun s => D.aF (P.point s)) jh
      (by norm_num : (0 : ℝ) < 1 / 16) ad7
  let d : ℕ → ℝ := fun i => eta / ((phi i : ℝ) + 2)
  let x : ℕ → U := fun i => P.point (d i)
  let R : ℕ → ℝ := fun i => D.aF (x i)
  obtain ⟨hpoint, hd, hR, hprod, aiA, lB⟩ := z4
  have hdP (i : ℕ) : d i ∈ Ioc (0 : ℝ) P.length :=
    ⟨(hpoint i).1.1, (hpoint i).1.2.le.trans dAm⟩
  have aao (i : ℕ) : dist (x i : UniformSpace.Completion U) E = d i :=
    P.radius (d i) (hdP i)
  have jBD : Tendsto (fun i => (x i : UniformSpace.Completion U)) atTop (𝓝 E) := by
    apply Metric.tendsto_nhds.mpr
    intro zeta axi
    filter_upwards [((tendsto_nhdsWithin_iff.mp hd).1).eventually
      (Iio_mem_nhds axi)] with i hi
    rw [aao i]
    exact hi
  have vai : Tendsto
      (fun i => dist (x i : UniformSpace.Completion U) E / (1 / Real.sqrt (R i)))
      atTop (𝓝 (Real.sqrt rho)) := by
    apply aiA.congr'
    apply Eventually.of_forall
    intro i
    change Real.sqrt (R i) * d i =
      dist (x i : UniformSpace.Completion U) E / (1 / Real.sqrt (R i))
    rw [aao i]
    simp only [one_div, div_inv_eq_mul, mul_comm]
  refine ⟨eta, B, rho, phi, jh, dAm, hB,
    (by linarith only [jD.1]), jD, jw, ?_, hd, jBD,
    hR, hprod, aiA, lB, vai⟩
  intro i
  exact ⟨(hpoint i).1, (hpoint i).1.2.trans_le dAm, aao i,
    jBA P (d i) (hdP i), (hpoint i).2⟩
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
structure a70 {epsilon C A D₀ D : ℝ}
    (E : amR.{u} epsilon C A D₀ D) where
  path : ℝ → (E.flow.slice E.time).carrier
  lower : ℝ
  upper : ℝ
  cRH : 0 < lower
  lower_lt_upper : lower < upper
  cRI : upper < 1
  byp : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 path (Icc (0 : ℝ) 1)
  aGk : lqT E path
  length_lt : (E.flow.metric E.time).pathELength path lower upper <
    ENNReal.ofReal ((A + 2 * bhq epsilon C) *
      E.flow.scalar ⟨E.time, E.basepoint⟩ ^ (-1 / 2 : ℝ))
  ctV : E.flow.scalar ⟨E.time, path lower⟩ =
    16 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, E.basepoint⟩
  fOS : D * E.flow.scalar ⟨E.time, E.basepoint⟩ <
    2 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, path upper⟩
  jDI : E.flow.scalar ⟨E.time, path upper⟩ =
    E.flow.scalar ⟨E.time, path 1⟩ / (2 * max C 2)
  gyC : ∀ v ∈ Icc lower upper, E.flow.scalar ⟨E.time, path v⟩ ∈
    Icc (16 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, E.basepoint⟩)
      (E.flow.scalar ⟨E.time, path upper⟩)
  aiJ : epsilon < 1 / 2
  cover : axp (E.flow.metric E.time)
  cgA : cover.X = path '' Icc lower upper
  byi : cover.epsilon = epsilon
  lqQ : cover.X ⊆ aGk.cover.X
  provenance : ∀ N ∈ cover.vP,
    ∃ J : zS E.flow E.time epsilon,
      N = bPt J aiJ ∧ J.center ∈ cover.X
  oVm : ∀ v, v ∈ Icc lower upper → zS E.flow E.time epsilon
  voC : ∀ v (hv : v ∈ Icc lower upper), (oVm v hv).center = path v
theorem voD
    (P : kD.{u}) (T : aKf.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (epsilon C A D₀ D : ℝ), 0 < epsilon → epsilon ≤ l8 →
        0 < C → 0 < D₀ → 32 * (max C 2) ^ 4 ≤ D →
        ∀ E : amR.{u} epsilon C A D₀ D,
          Nonempty (a70 E) := by
  classical
  obtain ⟨l8, hpos, cQ, ao3⟩ :=
    voE P T
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A D₀ D hepsilon hbound hC hD₀ hD E
  obtain ⟨γ, R, s, t, hs, hst, ht, hγ, uj, hlo, hhi, voF, sW,
    kF, K, hK, igl, fPh, gy2, akf⟩ :=
    ao3 epsilon C A D₀ D hepsilon hbound hC hD₀ hD E
  exact ⟨{
    path := γ
    lower := s
    upper := t
    cRH := hs
    lower_lt_upper := hst
    cRI := ht
    byp := hγ
    aGk := R
    length_lt := uj
    ctV := hlo
    fOS := hhi
    jDI := voF
    gyC := sW
    aiJ := kF
    cover := K
    cgA := hK
    byi := igl
    lqQ := fPh
    provenance := gy2
    oVm := fun v hv => Classical.choose (akf v hv)
    voC := fun v hv => Classical.choose_spec (akf v hv) }⟩
structure adv {epsilon C A : ℝ}
    (E : ∀ n : ℕ, amR.{u} epsilon C A
      ((n : ℝ) + 1) ((n : ℝ) + 1)) where
  shift : ℕ
  segment : ∀ k : ℕ, a70 (E (k + shift))
theorem u7d
    (P : kD.{u}) (T : aKf.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (epsilon C A : ℝ), 0 < epsilon → epsilon ≤ l8 → 0 < C →
        ∀ E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1),
          Nonempty (adv E) := by
  classical
  obtain ⟨l8, hpos, cQ, ao3⟩ :=
    voD P T
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A hepsilon hbound hC E
  obtain ⟨N, hN⟩ := exists_nat_ge (32 * (max C 2) ^ 4)
  have aDQ : ∀ k : ℕ, Nonempty (a70 (E (k + N))) := by
    intro k
    apply ao3 epsilon C A ((k + N : ℕ) + 1) ((k + N : ℕ) + 1)
      hepsilon hbound hC (by positivity)
    exact hN.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
  exact ⟨{ shift := N, segment := fun k => Classical.choice (aDQ k) }⟩
namespace adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
def bfP (H : adv E) (k : ℕ) : ℕ := k + H.shift
theorem vn7 (H : adv E) :
    StrictMono H.bfP := by
  intro i j hij
  exact Nat.add_lt_add_right hij H.shift
end adv
end PoincareMT.nF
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
  {E : Type*} [Qj E] [Qu ℝ E]
set_option maxHeartbeats 800000 in
theorem vFT
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) {T a r d : ℝ} (ha : 0 ≤ a) (har : a < r) (hrd : r < d)
    {x : G.Point} (ζ : E → G.Horizontal x) {U : Set E} (hU : IsOpen U)
    {z₀ : E} (hz₀ : z₀ ∈ U)
    (hγ : Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z => aNV G T x (ζ z.1) z.2) (U ×ˢ Icc 0 r))
    (akt : ∀ z ∈ U, (ζ z, r) ∈ aXj G T x)
    {N : Set G.Point} (hN : IsOpen N) (agO : aNV G T x (ζ z₀) r ∈ N)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (hlift : Qd (gI n) (gI n) ∞ lift N)
    (hrec : ∀ p ∈ N, (G.jN.cylinder b).tol9 (lift p) = p)
    (hβ : Qd (𝓘(ℝ, ℝ)) (gI n) ∞
      (fun s => lift (aNV G T x (ζ z₀) s)) (Icc a d))
    (htime : ∀ s ∈ Icc a d, T - s ^ 2 ∈ (G.jN.interval b).domain)
    {A : Set (Qa ℝ (Fin n) × Qa ℝ (Fin n))} (hA : IsOpen A)
    (hcenter : ((lift (aNV G T x (ζ z₀) r)).2.val,
      M08.aPc (M08.ac9 W.flow T x₀
        (r, (lift (aNV G T x (ζ z₀) r)).2.val))
        (derivWithin (fun s => (lift (aNV G T x (ζ z₀) s)).2.val)
          (Icc a d) r)) ∈ A)
    (Ψ : (Qa ℝ (Fin n) × Qa ℝ (Fin n)) × ℝ →
      Qa ℝ (Fin n) × Qa ℝ (Fin n))
    (hΨ : Qf ℝ ∞ Ψ (A ×ˢ Icc a d))
    (z4 : ∀ y ∈ A, Ψ (y, r) = y ∧ ∀ s ∈ Icc a d,
      (Ψ (y, s)).1 ∈ (extChartAt (𝓡 n) x₀).target ∧
        Jc (fun t => Ψ (y, t))
          (M08.aSd W.flow T x₀ (Icc a d) s (Ψ (y, s))) (Icc a d) s) :
    ∃ V : Set E, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      (∀ z ∈ V ×ˢ Icc 0 d, (ζ z.1, z.2) ∈ aXj G T x) ∧
      Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
        (fun z => aNV G T x (ζ z.1) z.2) (V ×ˢ Icc 0 d) := by
  let γ : E × ℝ → G.Point := fun z => aNV G T x (ζ z.1) z.2
  have cQ := hγ.mono (prod_mono (Subset.refl U) (Icc_subset_Icc ha le_rfl))
  have iJ : γ ⁻¹' N ∈ 𝓝[U ×ˢ Icc a r] (z₀, r) :=
    (cQ.continuousOn (z₀, r) ⟨hz₀, har.le, le_rfl⟩).preimage_mem_nhdsWithin
      (hN.mem_nhds agO)
  obtain ⟨V, hV, hzV, hVU, l, c, hal, hlr, hrc, hcr, hmap, _⟩ :=
    iid hU hz₀ har le_rfl iJ
  have hc : c = r := le_antisymm hcr hrc
  subst c
  let β₀ := lift ∘ γ
  have hβ₀ : Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β₀
      (V ×ˢ Icc l r) := hlift.comp
    (hγ.mono (prod_mono hVU (Icc_subset_Icc (ha.trans hal.le) le_rfl))) hmap
  have hval : Qn (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → Qa ℝ (Fin n)) :=
    contMDiff_subtype_val
  have hq : Qf ℝ ∞ (fun z => (β₀ z).2.val) (V ×ˢ Icc l r) := by
    have h := hval.comp_contMDiffOn (fun z hz => (hβ₀ z hz).snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  have hsrc (z : E × ℝ) : (β₀ z).2.val ∈ (extChartAt (𝓡 n) x₀).target := by
    have heq : extChartAt (𝓡 n) x₀ (β₀ z).2 = (β₀ z).2.val := by
      rw [extChartAt_coe]
      rfl
    rw [← heq]
    apply (extChartAt (𝓡 n) x₀).map_source
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  let Φ := fun z => ((β₀ (z, r)).2.val,
    M08.aPc (M08.ac9 W.flow T x₀ (r, (β₀ (z, r)).2.val))
      (derivWithin (fun s => (β₀ (z, s)).2.val) (Icc l r) r))
  have hsub : Icc l r ⊆ Icc a d := Icc_subset_Icc hal.le hrd.le
  have hΦ : Qf ℝ ∞ Φ V := vFQ W.flow T x₀
    hV (uniqueDiffOn_Icc hlr) (fun s hs => htime s (hsub hs)) _ hq
    (fun z _ => hsrc z) ⟨hlr.le, le_rfl⟩
  have jF4 := dou b hβ
  have hdq := derivWithin_subset hsub (uniqueDiffOn_Icc hlr r ⟨hlr.le, le_rfl⟩)
    ((jF4 r ⟨har.le, hrd.le⟩).differentiableWithinAt (by simp))
  have vFU : Φ z₀ ∈ A := by
    dsimp only [Φ, β₀, γ, Function.comp_def]
    rw [hdq]
    exact hcenter
  have htail : Icc l d ⊆ Icc a d := Icc_subset_Icc hal.le le_rfl
  obtain ⟨V', hV', lwE, hV'V, jEW, hsmooth⟩ := vFV
    jo j5 b W t₀ x₀ (ha.trans hal.le) hlr hrd ζ hV hzV
    (hγ.mono (prod_mono hVU (Subset.refl _))) (fun z hz => akt z (hVU hz))
    β₀ hβ₀ (fun z hz => hrec (γ z) (hmap hz)) (fun s hs => htime s (htail hs))
    Φ hΦ (fun _ _ => rfl) hA vFU Ψ (hΨ.mono (prod_mono (Subset.refl _) htail))
    (by
      intro y hy
      refine ⟨(z4 y hy).1, ?_⟩
      intro s hs
      obtain ⟨lC, hderiv⟩ := (z4 y hy).2 s (htail hs)
      refine ⟨lC, ?_⟩
      rw [gAl W.flow jo T x₀ htime htail hs lC]
      exact hderiv.mono htail)
  exact ⟨V', hV', lwE, hV'V.trans hVU, jEW, hsmooth⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vGq
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T s : ℝ} {x y : G.Point} {Z : G.Horizontal x} (hs : 0 < s)
    (P : aIj G T (s ^ 2) x y Z) :
    Jc (doF G T x Z)
      ((1 / 2 : ℝ) * G.e9.q8.inner (P.adZ.curve s)
        (P.adZ.zP s) (P.adZ.zP s) +
          2 * s ^ 2 * afA G.wC (P.adZ.curve s))
      {r | (Z, r) ∈ aXj G T x} s := by
  obtain ⟨d, hsd, iJ, z, Q, hQP⟩ :=
    lwM jo j5 P
  rw [Real.sqrt_sq hs.le] at hsd iJ
  have hd : 0 < d := hs.trans_le hsd
  have hC : nU 0 (s ^ 2) = Icc 0 s := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hs.le]
  have hD : nU 0 (d ^ 2) = Icc 0 d := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hd.le]
  have hcont : Qk (bI0 Q.adZ) (Icc 0 d) := by
    simpa only [hD] using (lud j5 Q.adZ).continuousOn
  have hint : IntervalIntegrable (bI0 Q.adZ) volume 0 s :=
    (hcont.mono (Icc_subset_Icc le_rfl hsd)).intervalIntegrable_of_Icc hs.le
  let : Fact (s ∈ Icc 0 d) := ⟨⟨hs.le, hsd⟩⟩
  have hderiv := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc 0 d) (t := Icc 0 d) hint
    (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hcont s ⟨hs.le, hsd⟩)
  have anz : ∀ r ∈ Icc 0 d,
      doF G T x Z r = ∫ t in 0..r, bI0 Q.adZ t := by
    intro r hr
    exact lwI jo j5 Q
      (by simpa only [Real.sqrt_sq hd.le] using hr)
  have afT := hderiv.congr_of_mem anz ⟨hs.le, hsd⟩
  have hbase : G.e9.rW x = T := by
    simpa only [ald.rW, sub_zero] using P.path.a0H
  have fI7 : Icc 0 d ∈ 𝓝[{r | (Z, r) ∈ aXj G T x}] s :=
    nhdsWithin_mono s (fun _ hr => fQB hbase hr) iJ
  have kL := afT.mono_of_mem_nhdsWithin fI7
  have heq : EqOn Q.adZ.curve P.adZ.curve (Icc 0 s) := by
    simpa only [hC] using hQP
  have gtx : Icc 0 s ⊆ nU 0 (d ^ 2) :=
    hD ▸ Icc_subset_Icc le_rfl hsd
  have bPB : Icc 0 s ⊆ nU 0 (s ^ 2) := hC ▸ Subset.refl _
  have hdensity := vGr Q.adZ P.adZ
    gtx bPB heq ⟨hs.le, le_rfl⟩ (uniqueDiffOn_Icc hs s ⟨hs.le, le_rfl⟩)
  rw [hdensity] at kL
  simpa only [bI0, add_comm] using kL
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
set_option maxHeartbeats 800000 in
theorem vFY
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {bIT : ℝ} (aJh : 0 < bIT)
    (htime : ∀ s ∈ Icc 0 bIT, t₀.val - s ^ 2 ∈ (G.jN.interval b).domain) :
    ∃ d : ℝ, 0 < d ∧ d ≤ bIT ∧
      ∃ U : Set (G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀))),
        IsOpen U ∧ Z ∈ U ∧
        U ×ˢ Icc 0 d ⊆ aXj G t₀.val
          ((G.jN.cylinder b).tol9 (t₀, x₀)) ∧
        et6 G
          (aNV G t₀.val ((G.jN.cylinder b).tol9 (t₀, x₀)))
          (U ×ˢ Icc 0 d) := by
  let base := (G.jN.cylinder b).tol9 (t₀, x₀)
  let metric := G.e9.q8.toRiemannianMetric
  let : Qj (G.Horizontal base) :=
    (metric.toCore base).toNormedAddCommGroupOfTopology
      (metric.continuousAt base) (metric.isVonNBounded base)
  let : InnerProductSpace ℝ (G.Horizontal base) :=
    .ofCoreOfTopology (metric.toCore base) (metric.continuousAt base) (metric.isVonNBounded base)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨metric⟩
  let j := (G.jN.metric b).abS t₀ x₀
  let L : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)) →L[ℝ]
      Qa ℝ (Fin n) := j.symm.toContinuousLinearMap
  let B := M08.aGl W.flow t₀.val x₀ (0, x₀.val)
  let z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)) →
      Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
    fun V => (x₀.val, B ((2 : ℝ) • j.symm V))
  have hz : Ql ℝ ∞ z := contDiff_const.prodMk
    (B.contDiff.comp (L.contDiff.const_smul (2 : ℝ)))
  have hx₀ : x₀.val ∈ (extChartAt (𝓡 n) x₀).target := by
    have hval : extChartAt (𝓡 n) x₀ x₀ = x₀.val := by rw [extChartAt_coe]; rfl
    rw [← hval]
    exact mem_extChartAt_target x₀
  obtain ⟨c, d, s₁, hcd, h0c, o0x, hi, _, ρ, hρ, α, hα, z4⟩ :=
    oYW W.flow jo t₀.val x₀ aJh htime
      ⟨0, le_rfl, aJh.le⟩ (z₀ := z Z) hx₀
  have hs₁ : s₁.val = 0 := hi
  have hc : c = 0 := le_antisymm (by simpa only [hs₁] using s₁.property.1) h0c
  subst c
  let U := z ⁻¹' ball (z Z) ρ
  have hU : IsOpen U := isOpen_ball.preimage hz.continuous
  have hZU : Z ∈ U := mem_ball_self hρ
  have zW : Qf ℝ ∞ (fun w => α (z w.1, w.2)) (U ×ˢ Icc 0 d) :=
    hα.comp ((hz.contDiffOn.comp contDiffOn_fst (fun _ _ => mem_univ _)).prodMk
      contDiffOn_snd) (fun _ hw => hw)
  have hC : nU 0 (d ^ 2) = Icc 0 d := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hcd.le]
  have lB : ∀ w ∈ U ×ˢ Icc 0 d,
      t₀.val - w.2 ^ 2 ∈ (G.jN.interval b).domain :=
    fun w hw => htime w.2 ⟨hw.2.1, hw.2.2.trans o0x⟩
  obtain ⟨β, hβ, cbh, c1r⟩ := o0t
    ((𝓘(ℝ, G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))).prod (𝓘(ℝ, ℝ)))
    b t₀ x₀ ((contMDiffOn_const.sub (contMDiffOn_snd.pow 2))) lB
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact zW.fst.contMDiffOn)
    (fun w hw => ((z4 (z w.1) hw.1).2 w.2 hw.2).1)
  have arf (V : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀))) (hV : V ∈ U) :
      ∃ y : G.Point, ∃ Q : aIj G t₀.val (d ^ 2)
          ((G.jN.cylinder b).tol9 (t₀, x₀)) y V,
        EqOn Q.adZ.curve (fun s => (G.jN.cylinder b).tol9 (β (V, s)))
          (Icc 0 d) := by
    have hq := zW.fst.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun s hs => ⟨hV, hs⟩)
    have hp : ∀ s ∈ Icc 0 d, Jc (fun r => α (z V, r))
        (M08.aSd W.flow t₀.val x₀ (Icc 0 d) s (α (z V, s)))
        (Icc 0 d) s := fun s hs => ((z4 (z V) hV).2 s hs).2
    have lwH : α (z V, 0) = z V := by simpa only [hs₁] using (z4 (z V) hV).1
    have h := vF0 jo j5 b W t₀ x₀ V
      (sq_pos_of_pos hcd) (q := fun s => (α (z V, s)).1) (P := fun s => (α (z V, s)).2)
      (by simpa only [hC] using fun s hs => lB (V, s) ⟨hV, hs⟩)
      (by simpa only [hC, Function.comp_def, id_eq] using hq)
      (by rw [hC]; exact fun s hs => ((z4 (z V) hV).2 s hs).1)
      (by simpa only [hC, Prod.eta] using hp) lwH (fun s => β (V, s))
      (by simpa only [hC] using fun s hs => cbh (V, s) ⟨hV, hs⟩)
      (by simpa only [hC] using fun s hs => c1r (V, s) ⟨hV, hs⟩)
    simpa only [hC] using h
  refine ⟨d, hcd, o0x, U, hU, hZU, ?_, ?_⟩
  · intro w hw
    obtain ⟨y, Q, _⟩ := arf w.1 hw.1
    exact fiy (Or.inr ⟨hcd, y, ⟨Q⟩⟩) hw.2.1 hw.2.2
  · have hsm := (G.jN.cylinder b).smooth.comp_contMDiffOn hβ
    apply hsm.congr
    intro w hw
    obtain ⟨_, Q, hQ⟩ := arf w.1 hw.1
    have heq := doD jo j5 Q
    rw [hC] at heq
    exact (heq hw.2).trans (hQ hw.2)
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
theorem o0B (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (aeH : ∃ a ∈ (G.jN.interval b).domain, a < t₀.val) :
    ∃ bIT : ℝ, 0 < bIT ∧
      ∀ s ∈ Icc 0 bIT, t₀.val - s ^ 2 ∈ (G.jN.interval b).domain := by
  obtain ⟨a, ha, hat⟩ := aeH
  refine ⟨Real.sqrt (t₀.val - a), Real.sqrt_pos.mpr (sub_pos.mpr hat), ?_⟩
  intro s hs
  apply (G.jN.interval b).ordConnected.out ha t₀.property
  have hsq := (sq_le_sq₀ hs.1 (Real.sqrt_nonneg (t₀.val - a))).mpr hs.2
  rw [Real.sq_sqrt (sub_nonneg.mpr hat.le)] at hsq
  exact ⟨by linarith, sub_le_self _ (sq_nonneg s)⟩
theorem vF9
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {bIT : ℝ} (aJh : 0 < bIT)
    (htime : ∀ s ∈ Icc 0 bIT, t₀.val - s ^ 2 ∈ (G.jN.interval b).domain) :
    ∃ c : ℝ, 0 < c ∧ c ≤ bIT ∧
      ∃ U : Set (G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀))),
        IsOpen U ∧ Z ∈ U ∧ U ×ˢ Icc 0 c ⊆
          aXj G t₀.val ((G.jN.cylinder b).tol9 (t₀, x₀)) := by
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  obtain ⟨W⟩ := cmy b v8
  obtain ⟨c, hc, aNQ, U, hU, hZU, abf⟩ :=
    vGc jo j5 b W t₀ x₀ Z aJh htime
  refine ⟨c, hc, aNQ, U, hU, hZU, ?_⟩
  intro z hz
  exact fiy
    ((doE hc).mpr (abf z.1 hz.1)) hz.2.1 hz.2.2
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
  {T a b c : ℝ} {x y : G.Point}
private theorem vFg
    (jo : kD.{0}) (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (q : zH G T a b x y) (hq : ajV q)
    (hac : a < c) (hcb : c < b) {z : G.Point} (hz : q.curve c = z) :
    ∃ p : zH G T a c x z, EqOn p.curve q.curve (Icc a c) ∧
      ajV p ∧ ∀ r : zH G T a c x z,
        ajV r → EqOn r.curve p.curve (Icc a c) := by
  subst z
  refine ⟨cmv q c hac hcb.le, fun _ _ => rfl,
    jER j5 q hq ⟨hac, hcb⟩, ?_⟩
  intro r hr
  exact vFh jo v8 j5 q hq r hr hcb
theorem vFi
    (jo : kD.{0}) (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (E : acB G T x)
    (Z : G.Horizontal x) (q : zH G T 0 b x y) (hq : ajV q)
    (hc : 0 < c) (hcb : c < b) (hD : (Z, Real.sqrt c) ∈ E.domain)
    (aak : EqOn q.curve (fun t => E.gamma Z (Real.sqrt t)) (Icc 0 b)) :
    caV G T c x E Z := by
  obtain ⟨p, d7R, hpmin, vFj⟩ := vFg jo v8 j5
    q hq hc hcb (aak ⟨hc.le, hcb.le⟩)
  refine ⟨hD, p, ?_, hpmin, vFj⟩
  intro t ht
  exact (d7R ht).trans (aak ⟨ht.1, ht.2.trans hcb.le⟩)
theorem oXS
    (jo : kD.{0}) (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (E : acB G T x)
    {Z : G.Horizontal x} (hc : 0 < c) (hcb : c < b)
    (ajQ : caV G T b x E Z) :
    caV G T c x E Z := by
  obtain ⟨hDb, q, aak, hmin, _⟩ := ajQ
  have hDc : (Z, Real.sqrt c) ∈ E.domain :=
    (E.bIZ Z).out (E.bkW Z) hDb
      ⟨Real.sqrt_nonneg c, Real.sqrt_le_sqrt hcb.le⟩
  exact vFi jo v8 j5
    E Z q hmin hc hcb hDc aak
end PoincareMT.k6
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
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem vxt (V : aoo G p R)
    (hfix : V.cms) :
    EqOn (V.wJ (Real.sqrt a)) (fun _ => V.wJ (Real.sqrt a) 0)
      V.afZ := by
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hpoint (v : ℝ) (hv : v ∈ V.afZ) :
      V.wJ (Real.sqrt a) v = p.curve a := by
    rw [V.azL _ ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩ v hv,
      Real.sq_sqrt p.akW]
    exact (V.dbI.mp hfix) v hv
  exact fun v hv => (hpoint v hv).trans (hpoint 0 hzero).symm
theorem ltW (V : aoo G p R)
    (D : a0L V) (hfix : V.cms) :
    eQz V D =
      G.e9.q8.inner (R.curve (Real.sqrt b))
        (R.zP (Real.sqrt b))
        (d8Z V D (Real.sqrt b)
          ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩) := by
  have hleft := gzF V D
    ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩ (vxt V hfix)
  simp only [eQz, hleft, map_zero, sub_zero, cAy]
private theorem ltX {T τ σ : ℝ} (h : τ = σ) (q : G.Point)
    (hq : G.e9.rW q = T - τ) (hq' : G.e9.rW q = T - σ)
    (f : G.Point → ℝ) (Y : G.Horizontal q) :
    baM G ⟨q, hq⟩ f Y Y =
      baM G ⟨q, hq'⟩ f Y Y := by
  subst σ
  rfl
theorem oXJ
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (hmin : ajV p) (hfix : V.cms)
    (f : G.Point → ℝ) (O : Set G.Point) (hO : IsOpen O)
    (hp : R.curve (Real.sqrt b) ∈ O)
    (hf : Qd (gI n) (𝓘(ℝ, ℝ)) ∞ f O)
    (o8 : IsLocalMin (fun v => a5G V v -
      (2 * Real.sqrt b) * f (V.wJ (Real.sqrt b) v)) 0)
    (hdf : ∀ W : G.Horizontal (R.curve (Real.sqrt b)),
      mvfderiv (gI n) f (R.curve (Real.sqrt b)) W.val =
        G.e9.q8.inner (R.curve (Real.sqrt b))
          (R.zP (Real.sqrt b)) W / (2 * Real.sqrt b))
    (hq : G.e9.rW (R.curve (Real.sqrt b)) = T - b) :
    baM G ⟨R.curve (Real.sqrt b), hq⟩ f
      (axO V (Real.sqrt b)) (axO V (Real.sqrt b)) ≤
        ct7 V D / (2 * Real.sqrt b) := by
  have hb : 0 < b := p.akW.trans_lt p.ad4
  have hc : 0 < 2 * Real.sqrt b := mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)
  have hs : Real.sqrt b ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hS := (ltY j5 V).contDiffAt (hP.mem_nhds hzero)
  have hg : Qg ℝ ∞ (fun v => f (V.wJ (Real.sqrt b) v)) 0 := by
    apply ContMDiffAt.contDiffAt
    apply (hf.contMDiffAt (hO.mem_nhds (V.a0M (Real.sqrt b) ▸ hp))).comp
    exact (ltZ V hs).contMDiffAt (hP.mem_nhds hzero)
  have kJ := Proofs.M09.lt0
    (a5G V) (fun v => f (V.wJ (Real.sqrt b) v))
      (2 * Real.sqrt b) 0 hS hg o8
  have hchain := oXK
    (j5.bjb X time I G.e9 G.slices G.oZ G.jN G.wC)
    V D hs f O hO hp hf
  rw [ltX (Real.sq_sqrt hb.le) _ _ hq f _, hdf] at hchain
  obtain ⟨_, d, hd, heq⟩ := gzG v8 jo j5 V D
    (fun _ hs W => dR0 v8 j5 hmin
      D.bXf hs W)
  rw [hchain, hd.deriv, heq, ltW V D hfix] at kJ
  apply (le_div_iff₀ hc).mpr
  have hcancel := mul_div_cancel₀
    (G.e9.q8.inner (R.curve (Real.sqrt b))
      (R.zP (Real.sqrt b))
      (d8Z V D (Real.sqrt b) hs)) hc.ne'
  nlinarith
theorem vxf
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hmin : ajV p) (f : G.Point → ℝ) (O : Set G.Point) (hO : IsOpen O)
    (hp : R.curve (Real.sqrt b) ∈ O)
    (hf : Qd (gI n) (𝓘(ℝ, ℝ)) ∞ f O)
    (hvalue : f (R.curve (Real.sqrt b)) = ag5 G p / (2 * Real.sqrt b))
    (kS : ∀ᶠ q in 𝓝 (R.curve (Real.sqrt b)), f q ≤ azw G T a x q)
    (hfinite : ∀ᶠ q in 𝓝 (R.curve (Real.sqrt b)),
      btD G T a (T - G.e9.rW q) x q)
    (hdf : ∀ W : G.Horizontal (R.curve (Real.sqrt b)),
      mvfderiv (gI n) f (R.curve (Real.sqrt b)) W.val =
        G.e9.q8.inner (R.curve (Real.sqrt b))
          (R.zP (Real.sqrt b)) W / (2 * Real.sqrt b))
    (hq : G.e9.rW (R.curve (Real.sqrt b)) = T - b)
    {Y : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU a b) Y)
    (hleft : Y (Real.sqrt a) = 0) :
    baM G ⟨R.curve (Real.sqrt b), hq⟩ f
        (Y (Real.sqrt b)) (Y (Real.sqrt b)) ≤
      (∫ s in Real.sqrt a..Real.sqrt b, aIn R EY EY s) /
        (2 * Real.sqrt b) := by
  have hY := dR1 EY (R.smooth.mono R.adn)
  obtain ⟨V, hfix, aaL, _⟩ :=
    jEM R j5 Y hY hleft
  obtain ⟨D⟩ := cgG V
  have o8 := vxu j5 V hfix f hvalue kS hfinite
  have h := oXJ v8 jo j5 V D hmin hfix f O hO hp hf o8 hdf hq
  rwa [jEN V D EY aaL,
    aaL _ ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩] at h
end PoincareMT.k6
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
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem vyp
    (j5 : aaM.{u} n) (hp : ajV p)
    (U : Set G.Point) (hU : IsOpen U) (hy : y ∈ U)
    (hf : Qd (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T a x) U) :
    ∃ N : Set G.Point, IsOpen N ∧ y ∈ N ∧
      ∀ q ∈ N, BddBelow (c0P G T a b x q) := by
  obtain ⟨N, hN, hyN, _, hfinite⟩ := vyf j5 p hp
  refine ⟨N ∩ U, hN.inter hU, ⟨hyN, hy⟩, ?_⟩
  intro q hq
  exact vyi (p.akW.trans_lt p.ad4)
    (hN.mem_nhds hq.1) ((hf q hq.2).contMDiffAt (hU.mem_nhds hq.2)).continuousAt hfinite
theorem oX1
    (j5 : aaM.{u} n) (V : aoo G p R)
    (hp : ajV p) (hfix : V.cms)
    (U : Set G.Point) (hU : IsOpen U) (hy : y ∈ U)
    (hf : Qd (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T a x) U) :
    IsLocalMin (fun v => a5G V v -
      (2 * Real.sqrt b) * azw G T a x
        (V.wJ (Real.sqrt b) v)) 0 := by
  have hb : 0 < b := p.akW.trans_lt p.ad4
  have hc : 0 < 2 * Real.sqrt b := mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)
  have hs : Real.sqrt b ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hpoint : R.curve (Real.sqrt b) = y := by
    rw [R.agrees (Real.sqrt b) hs, Real.sq_sqrt hb.le, p.aQy]
  obtain ⟨N, hN, hyN, hbound⟩ := vyp j5 hp U hU hy hf
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hη := ((ltZ V hs).contMDiffAt
    (hP.mem_nhds hzero)).continuousAt
  have iJ : ∀ᶠ v in 𝓝 (0 : ℝ), V.wJ (Real.sqrt b) v ∈ N :=
    hη.preimage_mem_nhds (hN.mem_nhds (by rw [V.a0M, hpoint]; exact hyN))
  have o8 : a5G V 0 - (2 * Real.sqrt b) *
      azw G T a x (V.wJ (Real.sqrt b) 0) = 0 := by
    rw [fh4 V, V.a0M, hpoint, azw,
      p.bhl, sub_sub_cancel, gzH p hp,
      mul_div_cancel₀ _ hc.ne', sub_self]
  filter_upwards [hP.mem_nhds hzero, iJ] with v hv hvN
  change a5G V 0 - (2 * Real.sqrt b) *
    azw G T a x (V.wJ (Real.sqrt b) 0) ≤ _
  rw [o8]
  obtain ⟨q, _⟩ := lug j5 V hfix hv
  have hfinite : btD G T a b x (V.wJ (Real.sqrt b) v) :=
    ⟨⟨_, jEX q⟩, hbound _ hvN⟩
  have hle := oX2 j5 V hfix hv hfinite
  exact sub_nonneg.mpr (by simpa only [mul_comm] using (le_div_iff₀ hc).mp hle)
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
private theorem o05 {S : wN n X time I}
    {T b τ : ℝ} {x y : S.Point} {Z : S.Horizontal x} (hb : b = 0) :
    Nonempty (aIj S T τ x y Z) ↔
      ∃ p : zH S T b τ x y,
        ∃ R : agU S p,
        ∃ E : ahK S R.curve (nU b τ)
            R.zP,
          (∀ s ∈ nU b τ, ∀ W,
            aCy S R E s W = 0) ∧
          ∃ h : R.curve 0 = x, h ▸ R.zP 0 = (2 : ℝ) • Z := by
  subst b
  constructor
  · rintro ⟨P⟩
    exact ⟨P.path, P.adZ, P.extension, P.euler, P.bSZ⟩
  · rintro ⟨p, R, E, he, hv⟩
    exact ⟨{ path := p, adZ := R, extension := E, euler := he, bSZ := hv }⟩
include v8 in
theorem o06
    {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
    (P : aIj G T τ x y Z) :
    Nonempty (aIj (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x y (aX8 G.e9 Q hQ a x Z)) := by
  let p := bTs j5 acC G Q hQ a P.path
  let R := vHl j5 acC G Q hQ a P.adZ
  obtain ⟨F⟩ := jGd P.adZ
  have hF := lw1 j5 P.adZ P.extension P.euler F
  let F' := ijB j5 acC G Q hQ a P.path F
  have hF' := vHm j5 acC G Q hQ a P.path F hF
  obtain ⟨E⟩ := dCl R
  have he : ∀ s ∈ nU (Q * 0) (Q * τ), ∀ W,
      aCy (atR j5 acC G Q hQ a) R E s W = 0 :=
    fun _ hs W => lva p v8 j5 F' hF' R E hs W
  have hv := vHn j5 acC G Q hQ a P R
  have z4 : ∃ p' : zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * 0) (Q * τ) x y,
      ∃ R' : agU (atR j5 acC G Q hQ a) p',
      ∃ E' : ahK (atR j5 acC G Q hQ a) R'.curve
        (nU (Q * 0) (Q * τ)) R'.zP,
        (∀ s ∈ nU (Q * 0) (Q * τ), ∀ W,
          aCy (atR j5 acC G Q hQ a) R' E' s W = 0) ∧
        ∃ h : R'.curve 0 = x,
          h ▸ R'.zP 0 = (2 : ℝ) • aX8 G.e9 Q hQ a x Z :=
    ⟨p, R, E, he, hv⟩
  exact (o05 (mul_zero Q)).mpr z4
include v8 in
theorem vHo
    {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
    (P : aIj (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x y (aX8 G.e9 Q hQ a x Z)) :
    Nonempty (aIj G T τ x y Z) := by
  have z4 : ∃ p : zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * 0) (Q * τ) x y,
      ∃ R : agU (atR j5 acC G Q hQ a) p,
      ∃ E : ahK (atR j5 acC G Q hQ a) R.curve
        (nU (Q * 0) (Q * τ)) R.zP,
        (∀ s ∈ nU (Q * 0) (Q * τ), ∀ W,
          aCy (atR j5 acC G Q hQ a) R E s W = 0) ∧
        ∃ h : R.curve 0 = x,
          h ▸ R.zP 0 = (2 : ℝ) • aX8 G.e9 Q hQ a x Z := by
    exact (o05 (mul_zero Q)).mp ⟨P⟩
  obtain ⟨p, R, E, he, hv⟩ := z4
  let p' := doG j5 acC G Q hQ a p
  let R' := vHp j5 acC G Q hQ a R
  obtain ⟨F'⟩ := jGd R'
  obtain ⟨F⟩ := jGd R
  have hF := lw1 j5 R E he F
  have htarget : ∃ F : ahK (atR j5 acC G Q hQ a)
      p.curve (Ioo (Q * 0) (Q * τ)) p.zP,
      b6c (atR j5 acC G Q hQ a) p F := ⟨F, hF⟩
  rw [← fQE j5 acC G Q hQ a p] at htarget
  obtain ⟨vHq, daR⟩ := htarget
  have he' := vHr j5 acC G Q hQ a p' F' vHq daR
  obtain ⟨E'⟩ := dCl R'
  exact ⟨{
    path := p'
    adZ := R'
    extension := E'
    euler := fun _ hs W => lva p' v8 j5
      F' he' R' E' hs W
    bSZ := vHs j5 acC G Q hQ a R hv R' }⟩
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
theorem vJh (j5 : aaM.{u} n)
    (E : acB G T x) {B : Set (G.Horizontal x)} (hB : Qo B)
    (b : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    {O : Set G.Point} (hO : IsOpen O) (xQ : x ∈ O)
    (hlift : Qd (gI n) (gI n) ∞ lift O)
    {δ : ℝ} (hδ : 0 < δ) (ko : Icc (T - δ) T ⊆ I.domain) :
    ∃ (N : Set (G.Horizontal x)) (η M A : ℝ), IsOpen N ∧ B ⊆ N ∧
      0 < η ∧ η ≤ δ ∧ 0 ≤ M ∧ 0 ≤ A ∧
      (∀ W ∈ N, ∀ σ ∈ Icc 0 η,
        (W, Real.sqrt σ) ∈ E.domain ∧ E.gamma W (Real.sqrt σ) ∈ O) ∧
      (∀ W ∈ N, ∀ (τ : ℝ) (hτ : τ ∈ Ioc 0 η)
        (hD : (W, Real.sqrt τ) ∈ E.domain), ∀ r ∈ Icc 0 (Real.sqrt τ),
          ‖derivWithin
            (fun v => (lift ((E.path W (Real.sqrt τ) hD (Real.sqrt_pos.mpr hτ.1)).curve
              (v ^ 2))).2.val) (Icc 0 (Real.sqrt τ)) r‖ ≤ M) ∧
      (∀ W ∈ N, ∀ (τ : ℝ) (hτ : τ ∈ Ioc 0 η)
        (hD : (W, Real.sqrt τ) ∈ E.domain),
          ag5 G (E.path W (Real.sqrt τ) hD (Real.sqrt_pos.mpr hτ.1)) ≤
            A * Real.sqrt τ) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qj (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  obtain ⟨N, K, U, hN, hBN, hNK, hK, hKU, hU, η, hη, hηδ, w7⟩ :=
    vJe E hB hO xQ hδ ko
  obtain ⟨jU, M, hM, oM⟩ := vJc E b lift
    hU hK hKU hlift hη w7
  obtain ⟨A, hA, hdensity⟩ := vJd j5 E
    hU hK hKU hη w7
  obtain ⟨hγ, hmap⟩ := lxM E hη.le w7
  refine ⟨N, η, M, A, hN, hBN, hη, hηδ, hM, hA,
    fun W hW => w7 W (hKU (hNK hW)), ?_, ?_⟩
  · intro W hW τ hτ hD
    have hCW : Qf ℝ ∞ (fun r => (lift (E.gamma W r)).2.val)
        (Icc 0 (Real.sqrt η)) :=
      jU.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hr => ⟨hr, hKU (hNK hW)⟩)
    exact vJi E b lift W (Real.sqrt_pos.mpr hτ.1)
      (Real.sqrt_le_sqrt hτ.2) hD hCW (oM W (hNK hW))
  · intro W hW τ hτ hD
    have hγW : Qd (𝓘(ℝ, ℝ)) (gI n) ∞ (E.gamma W)
        (Icc 0 (Real.sqrt η)) :=
      hγ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun _ hr => ⟨hr, hKU (hNK hW)⟩)
    exact vJg j5 E W (Real.sqrt_pos.mpr hτ.1)
      (Real.sqrt_le_sqrt hτ.2) hD hγW
      (fun r hr => (hmap W (hKU (hNK hW)) r hr).1) (hdensity W (hNK hW))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
variable (v8 : ao8.{0} n)
  (jo : kD.{0}) (j5 : aaM.{u} n)
  (V : aoo G p R) (D : a0L V)
  (hmin : ajV p) (hfix : b1C V)
  (hzero : ct7 V D = 0)
include v8 jo j5 hmin hfix hzero
theorem vBE
    (b : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b) (η : ℝ → EuclideanSpace ℝ (Fin n))
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : ContDiff ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U)
    (Z : aoo G p R)
    (hZ : ∀ s v, Z.wJ s v = bI1 R b lift η (s, v))
    (EZ : ahK G R.curve (nU τ₁ τ₂)
      (axO Z)) :
    let Q := dbH
      (j5.bjb X time I G.e9 G.slices
        G.oZ G.jN G.wC) D.aD9
    ∀ s ∈ nU τ₁ τ₂,
      bAC G R Q s (axO Z s) = 0 := by
  dsimp only
  let Q := dbH
    (j5.bjb X time I G.e9 G.slices
      G.oZ G.jN G.wC) D.aD9
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hcont := (gz4 R Q EZ jo j5).continuousOn
  apply hcont.lvg hab
  intro ψ hψ _ _
  let ξ := fun s => ψ s • η s
  have hξ : ContDiff ℝ ∞ ξ := hψ.smul hη
  have hξη : tsupport ξ ⊆ tsupport η := tsupport_smul_subset_right ψ η
  obtain ⟨Zξ, lvk, hZξ⟩ := jE5 R b lift ξ j5 hU hlift
    hright hξ (hξη.trans hsupport) (fun s hs => hsrc s (hξη hs))
  obtain ⟨Dξ⟩ := cgG Zξ
  have aaL (s : ℝ) (hs : s ∈ nU τ₁ τ₂) :
      axO Zξ s = ψ s • axO Z s := by
    apply Subtype.ext
    have gz6 := fQa R b lift ξ Zξ hZξ
      (fun t ht => hright _ (hsrc t (hξη ht))) hs
    have dCr := fQa R b lift η Z hZ
      (fun t ht => hright _ (hsrc t ht)) hs
    have aj7 := congrArg Subtype.val (((G.jN.metric b).abS
      (lift (R.curve s)).1 (lift (R.curve s)).2).map_smul (ψ s) (η s))
    exact gz6.trans (aj7.trans
      (congrArg (fun w : ahC n => ψ s • w) dCr.symm))
  have hz := vBv v8 jo j5 V D
    hmin hfix hzero b lift ξ hU hlift hright hξ (hξη.trans hsupport)
      (fun s hs => hsrc s (hξη hs)) Zξ hZξ Dξ.aD9 lvk
  rw [← hz]
  apply intervalIntegral.integral_congr_Ioo_of_le hab.le
  intro s hs
  change ψ s • bAC G R Q s (axO Z s) =
    bAC G R Q s (axO Zξ s)
  rw [aaL s (Ioo_subset_Icc_self hs)]
  exact (oZc R jo j5 (Ioo_subset_Icc_self hs)
    (Q.field s) (bjg Q s) (gzy Q s)
      (axO Z s) (ψ s)).symm
theorem vBB
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (W : G.Horizontal (R.curve s)) :
    let Q := dbH
      (j5.bjb X time I G.e9 G.slices
        G.oZ G.jN G.wC) D.aD9
    bAC G R Q s W = 0 := by
  obtain ⟨b, U, lift, hU, hlift, hright, η, hη, hsupport, hsrc, hvalue⟩ :=
    oYA R hs W
  obtain ⟨Z, _, hZ⟩ := jE5 R b lift η j5 hU hlift hright hη
    hsupport hsrc
  obtain ⟨DZ⟩ := cgG Z
  have hz := vBE v8 jo j5 V D hmin hfix
    hzero b lift η hU hlift hright hη hsupport hsrc Z hZ DZ.aD9
      s (Ioo_subset_Icc_self hs)
  have aaL : axO Z s = W := Subtype.ext
    ((fQa R b lift η Z hZ
      (fun t ht => hright _ (hsrc t ht)) (Ioo_subset_Icc_self hs)).trans hvalue)
  rwa [aaL] at hz
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
private theorem pi2
    (Φ : Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (U : Opens (Qa ℝ (Fin n)))
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ Φ.source) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fun x : U => Φ x) := by
  intro x
  exact (Poincare.auM (𝓡 n) U x).comp (𝓡 n) M
    ⟨Φ, hU x.property, Set.eqOn_refl _ _⟩
def io0 {J : Set ℝ} (F : bY n M J)
    (Φ : Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (U : Opens (Qa ℝ (Fin n)))
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ Φ.source) : bY n U J :=
  F.caM (fun x : U => Φ x) (pi2 Φ U hU)
    (fun t => ((F.metric t).atF (fun x : U => Φ x)
      (pi2 Φ U hU)).fFD U)
theorem jL8 {J : Set ℝ} (F : bY n M J)
    (Φ : Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (U : Opens (Qa ℝ (Fin n)))
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ Φ.source)
    (t : ℝ) (x : U) (v w : Qh (𝓡 n) x) :
    ((F.io0 Φ U hU).metric t).inner x v w =
      (F.metric t).c7 Φ x v w := by
  have hid : mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → Qa ℝ (Fin n)) x =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
    change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) x = _
    exact mfderiv_extChartAt_self
  have hΦ := (Φ.contMDiffOn_toFun x (hU x.property)).contMDiffAt
    (Φ.open_source.mem_nhds (hU x.property))
  have hc := mfderiv_comp x (hΦ.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡 n) (U := U) (n := ∞) x).mdifferentiableAt (by simp))
  have hc' : mfderiv (𝓡 n) (𝓡 n) (fun y : U => Φ y) x =
      mfderiv (𝓡 n) (𝓡 n) Φ (x : Qa ℝ (Fin n)) := by
    ext a
    have ha := congrArg (fun A => A a) hc
    change mfderiv (𝓡 n) (𝓡 n) (fun y : U => Φ y) x a =
      mfderiv (𝓡 n) (𝓡 n) Φ (x : Qa ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → Qa ℝ (Fin n)) x a) at ha
    rw [hid] at ha
    exact ha
  change (F.metric t).inner (Φ x)
    (mfderiv (𝓡 n) (𝓡 n) (fun y : U => Φ y) x v)
    (mfderiv (𝓡 n) (𝓡 n) (fun y : U => Φ y) x w) = _
  rw [hc']
  rfl
theorem wqz
    {ρ : ℝ} (hρ : 0 < ρ) (aeN : ℕ → bY n M (Iic 0))
    (Φ : ℕ → Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hsource : ∀ k, closedBall (0 : Qa ℝ (Fin n)) ρ ⊆ (Φ k).source)
    (U : Opens (Qa ℝ (Fin n)))
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ ball 0 ρ)
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qf ℝ ∞ B (Iic 0 ×ˢ closedBall 0 ρ))
    (hsymm : ∀ t ≤ 0, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v)
    (jG : ∀ t ≤ 0, ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v)
    (nQ : ∀ r K, Qo K → K ⊆ Iic 0 ×ˢ closedBall (0 : Qa ℝ (Fin n)) ρ →
      Qv
        (fun k => iteratedFDerivWithin ℝ r
          (fun z : ℝ × Qa ℝ (Fin n) =>
            ((aeN k).metric z.1).c7 (Φ k) z.2)
          (Iic 0 ×ˢ closedBall 0 ρ))
        (iteratedFDerivWithin ℝ r B (Iic 0 ×ˢ closedBall 0 ρ)) atTop K) :
    ∃ F : bY n U (Iic 0), ∀ t ≤ 0, ∀ (x : U) (v w : Qh (𝓡 n) x),
      (F.metric t).inner x v w = B (t, x) v w := by
  have hUΦ (k : ℕ) : (U : Set (Qa ℝ (Fin n))) ⊆ (Φ k).source :=
    (hU.trans ball_subset_closedBall).trans (hsource k)
  let aGh (k : ℕ) := (aeN k).io0 (Φ k) U (hUΦ k)
  apply wqy hρ U hU aGh
    (fun k z => ((aeN k).metric z.1).c7 (Φ k) z.2)
    B ?_ hB ?_ hsymm jG nQ
  · intro k
    exact ((aeN k).bdY (Φ k).open_source
      (Φ k).contMDiffOn_toFun).mono (prod_mono subset_rfl (hsource k))
  · intro k t _ x v w
    exact jL8 (aeN k) (Φ k) U (hUΦ k) t x v w
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Topology Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem wqw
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
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    (hd : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    {A C L : ℝ} (hA : 0 < A) (bdI : 0 ≤ C)
    (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A))
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    ∃ B S : ℝ, 0 < B ∧ 0 < S ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg
        ((F.connection t₀).aF (q (σ k))) (hQ (σ k)) t₀ ht₀
      (∀ k s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ B) ∧
      (∀ k, ((G k).connection 0).aF (q (σ k)) = 1) ∧
      (∀ k, (Φ k).source = Metric.ball 0 S ∧
        (Φ k).target = ((G k).metric 0).ball (q (σ k)) S ∧ Φ k 0 = q (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q (σ k))).symm (extChartAt (𝓡 n) (q (σ k)) (q (σ k)))
            (L₀ k v) (L₀ k w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q (σ k)) (Φ k w))
          (L₀ k).toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S, ((G k).metric 0).og
          (fun t => Φ k (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q (σ k)) (Φ k w) = ENNReal.ofReal ‖w‖) ∧
      ∃ (ayB : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (_D : aO ayB) (V : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen V ∧ 0 ∈ V ∧ V ⊆ Metric.ball 0 (S / 4) ∧
        (∀ v w, ayB.inner 0 v w = inner ℝ v w) ∧
        (∀ m E, IsCompact E → E ⊆ V → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k)))
          (iteratedFDeriv ℝ m ayB.jd) atTop E) := by
  obtain ⟨B, S, hB, hS, ae3⟩ :=
    F.wqv hC hcomplete
      yZ hK hbound hκ ark hn t₀ ht₀ p q hQ hd hA bdI hratio avF
  obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
  let H := fun k => F.aCg
    ((F.connection t₀).aF (q (k + N))) (hQ (k + N)) t₀ ht₀
  have adX (k : ℕ) := hN (k + N) (by omega)
  choose L₀ Φ hsource htarget hzero horth hderiv ow hdist using
    (fun k => (adX k).2)
  have cBz : ∀ k t, t ≤ 0 → mC ((H k).metric t) := by
    intro k t ht
    apply F.dDO
    exact hcomplete _ ((add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg ht (hQ (k + N)).le)).trans ht₀)
  have cuG : ∀ k t, t ≤ 0 → ∀ x,
      ((H k).connection t).aaO x := by
    intro k t ht x
    apply F.cJk
    exact yZ _ ((add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg ht (hQ (k + N)).le)).trans ht₀) x
  have ioY : ∀ k t, t ≤ 0 → ∀ x ∈ ((H k).metric 0).ball (q (k + N)) (2 * S),
      ((H k).connection t).iQ x ≤ B := fun k => (adX k).1
  obtain ⟨τ, hτ, ayB, D, V, hVo, aNU, hVS, hnorm, qO⟩ :=
    pi0 hC hB hS
      (by positivity : 0 < S / 4) (by linarith : S / 4 < S / 2)
      H cBz cuG (fun k => q (k + N)) ioY
      L₀ Φ hsource hzero horth hderiv ow hdist
  refine ⟨B, S, hB, hS, fun k => τ k + N, ?_,
    fun k => L₀ (τ k), fun k => Φ (τ k), ?_, ?_, ?_,
    ayB, D, V, hVo, aNU, hVS, hnorm, qO⟩
  · exact fun i j hij => Nat.add_lt_add_right (hτ hij) N
  · exact fun k => ioY (τ k)
  · intro k
    exact F.wp2 _ (hQ (τ k + N)) t₀ ht₀ _ rfl
  · exact fun k => ⟨hsource (τ k), htarget (τ k), hzero (τ k), horth (τ k),
      hderiv (τ k), ow (τ k), hdist (τ k)⟩
end PoincareMT.bY
end
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.bY
theorem wqp
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [Qt M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : ai0.{u}) {K S : ℝ} (hK : 0 < K) (hS : 0 < S)
    (F : ℕ → bY n M (Iic 0))
    (hcomplete : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (yZ : ∀ k t, t ≤ 0 → ∀ x,
      ((F k).connection t).aaO x)
    (p : ℕ → M)
    (kq : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (2 * S),
      ((F k).connection t).iQ x ≤ K)
    (L : ℕ → Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (Φ : ℕ → Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (hzero : ∀ k, Φ k 0 = p k)
    (hL : ∀ k v w, ((F k).metric 0).c7
      (extChartAt (𝓡 n) (p k)).symm (extChartAt (𝓡 n) (p k) (p k))
        (L k v) (L k w) = inner ℝ v w)
    (hderiv : ∀ k, Qx (fun w => extChartAt (𝓡 n) (p k) (Φ k w))
      (L k).toContinuousLinearMap 0)
    (ow : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).og (fun t => Φ k (t • w))
        {t : ℝ | t • w ∈ Metric.ball 0 S})
    (hdist : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).edist (p k) (Φ k w) = ENNReal.ofReal ‖w‖) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < S / 2 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ B : ℝ × Qa ℝ (Fin n) →
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ,
        Qf ℝ ∞ B (Iic 0 ×ˢ Metric.closedBall 0 ρ) ∧
        ∀ m C, Qo C → C ⊆ Iic 0 ×ˢ Metric.closedBall 0 ρ → Qv
          (fun k => iteratedFDerivWithin ℝ m
            (fun z : ℝ × Qa ℝ (Fin n) =>
              ((F (σ k)).metric z.1).c7 (Φ (σ k)) z.2)
            (Iic 0 ×ˢ Metric.closedBall 0 ρ))
          (iteratedFDerivWithin ℝ m B (Iic 0 ×ˢ Metric.closedBall 0 ρ)) atTop C := by
  obtain ⟨ρ, hρ, hρS, hbounds⟩ := wqg
    hC hK hS F hcomplete yZ p kq L Φ hsource hzero hL hderiv ow hdist
  have hsmooth (k : ℕ) : Qf ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) =>
        ((F k).metric z.1).c7 (Φ k) z.2) (Iic 0 ×ˢ Metric.ball 0 S) := by
    apply (F k).bdY Metric.isOpen_ball
    simpa only [hsource k] using (Φ k).contMDiffOn
  obtain ⟨σ, hσ, B, hB, qO⟩ :=
    Poincare.air.wqq
      hρ (by linarith : ρ < S)
      (fun k (z : ℝ × Qa ℝ (Fin n)) =>
        ((F k).metric z.1).c7 (Φ k) z.2) hsmooth hbounds
  exact ⟨ρ, hρ, hρS, σ, hσ, B, hB, qO⟩
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wu8
    {n : ℕ} {M : ℕ → Type u} [∀ i, Qb (M i)] [∀ i, T3Space (M i)]
    [∀ i, SecondCountableTopology (M i)] [∀ i, Qt (M i)]
    [∀ i, NoncompactSpace (M i)]
    [∀ i, Qc (Qa ℝ (Fin n)) (M i)]
    [∀ i, Qe (𝓡 n) ∞ (M i)]
    (hC : ai0.{u}) (F : ∀ i, bY n (M i) (Iic 0))
    (hcomplete : ∀ i t, t ≤ 0 → mC ((F i).metric t))
    (yZ : ∀ i t, t ≤ 0 → ∀ x, ((F i).connection t).aaO x)
    (hbounded : ∀ i, ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ≤ 0, ∀ x, ((F i).connection t).iQ x ≤ K)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0)
    (y : ∀ i, M i)
    (hscalar : Tendsto (fun i => ((F i).connection b).aF (y i)) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ s ≤ a, ∀ x ∈ ((F i).metric a).ball (y i) r,
        ((F i).connection s).iQ x < ε := by
  let B := fun i => ((F i).metric a).ball (y i) r
  have azo : ∀ᶠ i in atTop, ∀ x ∈ B i,
      (((F i).metric a).edist x (y i)).toReal ≤ r := by
    apply Eventually.of_forall
    intro i x hx
    let : Bundle.RiemannianBundle (Qh (𝓡 n) : M i → Type _) :=
      ⟨((F i).metric a).toRiemannianMetric⟩
    have hcomm : ((F i).metric a).edist x (y i) =
        ((F i).metric a).edist (y i) x := Manifold.riemannianEDist_comm
    rw [hcomm]
    exact (ENNReal.toReal_lt_of_lt_ofReal hx).le
  have yP := wvi
    hC F hcomplete yZ hbounded hab hb y B hscalar azo
  intro ε hε
  let C : ℝ := (n : ℝ) ^ 2 * (n : ℝ) ^ 2
  have bdI : 0 ≤ C := by dsimp [C]; positivity
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have jg : (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * δ) < ε := by
    calc
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * δ) = C * ε / (C + 1) := by
        dsimp [C, δ]
        ring
      _ < ε := (div_lt_iff₀ (by positivity : 0 < C + 1)).mpr (by nlinarith)
  filter_upwards [yP δ hδ] with i hi
  obtain ⟨K, hK, hbound⟩ := hbounded i
  have gDK : ∀ x ∈ B i, ((F i).connection a).aF x ≤ (n : ℝ) ^ 2 * δ := by
    intro x hx
    exact (le_abs_self _).trans
      ((((F i).connection a).bkD x).trans
        (mul_le_mul_of_nonneg_left (hi x hx).le (sq_nonneg _)))
  intro s hs x hx
  exact ((F i).jL4
    hC (hcomplete i) (yZ i) hK hbound (hab.le.trans hb) gDK s hs x hx).trans_lt
      jg
end PoincareMT.bY
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Topology Manifold ContDiff Bundle
universe u
namespace Poincare.Analysis.Calculus
theorem wvs
    {n : ℕ} {E T : Type*} [Qj E] [Qu ℝ E]
    [FiniteDimensional ℝ E] {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (J : Set T) (f : ℕ → T → Qa ℝ (Fin n) → E)
    (g : Qa ℝ (Fin n) → E)
    (hsmooth : ∀ i t, t ∈ J → Qf ℝ ∞ (f i t) U)
    (hpoint : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ t ∈ J, dist (f i t x) (g x) < ε)
    (hbound : ∀ C, Qo C → C ⊆ U → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ i in atTop, ∀ t ∈ J, ∀ x ∈ C, ‖iteratedFDeriv ℝ m (f i t) x‖ ≤ B)
    (m : ℕ) {C : Set (Qa ℝ (Fin n))} (hC : Qo C) (hCU : C ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ J, ∀ x ∈ C,
      dist (iteratedFDeriv ℝ m (f i t) x) (iteratedFDeriv ℝ m g x) < ε := by
  classical
  by_contra hnot
  simp only [eventually_atTop] at hnot
  push Not at hnot
  choose σ hσ τ hτ x hx hbad using hnot
  have pkU : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  have ae5 (y : Qa ℝ (Fin n)) (hy : y ∈ U) :
      Tendsto (fun k => f (σ k) (τ k) y) atTop (𝓝 (g y)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [pkU.eventually (hpoint y hy δ hδ)] with k hk
    exact hk (τ k) (hτ k)
  have hbounded : ax4 U (fun k => f (σ k) (τ k)) := by
    intro A hA hAU j
    obtain ⟨B, hB⟩ := hbound A hA hAU j
    refine ⟨B, ?_⟩
    filter_upwards [pkU.eventually hB] with k hk
    exact hk (τ k) (hτ k)
  have qO := fTP hU ae5
    (Eventually.of_forall (fun k => hsmooth (σ k) (τ k) (hτ k))) hbounded m hC hCU
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp qO ε hε).exists
  exact (not_lt_of_ge (hbad k)) (by simpa only [dist_comm] using hk (x k) (hx k))
end Poincare.Analysis.Calculus
namespace PoincareMT.bY
theorem wvt
    {n : ℕ} {M : Type u} [Qb M] [T2Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (F : bY n M (Iic 0))
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qd (𝓡 n) (𝓡 n) ∞ e U)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U)
    {a K b : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (kq : ∀ s ∈ Icc (-a) 0, (F.connection s).iQ (e x) ≤ K)
    (hcoeff : ∀ s ∈ Icc (-a) 0, ‖(F.metric s).c7 e x‖ ≤ b)
    {t : ℝ} (ht : t ∈ Icc (-a) 0) :
    ‖(F.metric t).c7 e x - (F.metric 0).c7 e x‖ ≤
      2 * (n : ℝ) ^ 3 * K * b * a := by
  have hderiv (s : ℝ) (hs : s ∈ Icc (-a) 0) :
      Jc (fun t => (F.metric t).c7 e x)
        (derivWithin (fun t => (F.metric t).c7 e x) (Iic 0) s)
        (Icc (-a) 0) s := by
    have hd := F.lHE hU he hs.2 hx
    have hd' : Jc (fun t => (F.metric t).c7 e x)
        (derivWithin (fun t => (F.metric t).c7 e x) (Iic 0) s)
        (Iic 0) s := hd.hasDerivWithinAt
    exact hd'.mono (show Icc (-a) 0 ⊆ Iic 0 from fun _ hu => hu.2)
  have hnorm (s : ℝ) (hs : s ∈ Icc (-a) 0) :
      ‖derivWithin (fun t => (F.metric t).c7 e x) (Iic 0) s‖ ≤
        2 * (n : ℝ) ^ 3 * K * b := by
    apply F.piO (uniqueDiffOn_Iic 0) hU he hs.2 hx
      hb hK ?_ (kq s hs)
    intro v
    have h := ((F.metric s).c7 e x).le_opNorm₂ v v
    have hle := (le_abs_self ((F.metric s).c7 e x v v)).trans h
    calc
      _ ≤ ‖(F.metric s).c7 e x‖ * ‖v‖ * ‖v‖ := hle
      _ ≤ b * ‖v‖ ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right (hcoeff s hs) (sq_nonneg ‖v‖)]
  have aJx := (convex_Icc (-a) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hnorm (show (0 : ℝ) ∈ Icc (-a) 0 by constructor <;> linarith) ht
  apply aJx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonpos ht.2]
  linarith [ht.1]
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wu0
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
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q atTop (𝓝 0)) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧ ∀ᶠ i in atTop,
      let G := F.aCg (Q i) (hQ i) t₀ ht₀
      ∀ q : M, 3 / 4 ≤ ((G.metric 0).edist p q).toReal →
        (∀ s ≤ 0, ∀ x ∈ (G.metric 0).ball q (2 * S),
          (G.connection s).iQ x ≤ 5) ∧
        ∃ L₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
          Φ.source = Metric.ball 0 S ∧ Φ.target = (G.metric 0).ball q S ∧ Φ 0 = q ∧
          (∀ a b, (G.metric 0).c7 (extChartAt (𝓡 n) q).symm
            (extChartAt (𝓡 n) q q) (L₀ a) (L₀ b) = inner ℝ a b) ∧
          HasFDerivAt (fun w => extChartAt (𝓡 n) q (Φ w)) L₀.toContinuousLinearMap 0 ∧
          (∀ w ∈ Metric.ball 0 S,
            (G.metric 0).og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
          ∀ w ∈ Metric.ball 0 S, (G.metric 0).edist q (Φ w) = ENNReal.ofReal ‖w‖ := by
  let A : ℝ := 1 / ((n : ℝ) ^ 2 + 1)
  let B : ℝ := (n : ℝ) ^ 2 * (A / (1 / 2) ^ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB4 : B ≤ 4 := by
    have heq : B = 4 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1) := by
      dsimp [B, A]
      ring
    rw [heq]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2 + 1)).mpr
    nlinarith
  obtain ⟨L, avF⟩ := hzero A hA
  let S := RiemannianMetric.bz2 n B (1 / 8) (κ * (1 / 8) ^ n)
  have hS : 0 < S := RiemannianMetric.dyU _ _ (by norm_num) _
  have hSr : S < 1 / 8 := RiemannianMetric.dOe _ _ (by norm_num) _
  have cQ : Tendsto (fun i => Real.sqrt (Q i) * L) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hQzero).mul_const L
  refine ⟨S, hS, hSr, ?_⟩
  filter_upwards [cQ.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with i jg
  dsimp only
  intro q hrad
  let G := F.aCg (Q i) (hQ i) t₀ ht₀
  have aby : 1 / 2 + 2 * (1 / 8) ≤ ((G.metric 0).edist p q).toReal := by
    change 3 / 4 ≤ ((G.metric 0).edist p q).toReal at hrad
    linarith
  have dDL : B ≤ ((1 / 8 : ℝ)⁻¹) ^ 2 := hB4.trans (by norm_num)
  obtain ⟨_, _, L₀, Φ, hsource, htarget, dcE, horth, hderiv, ow, hdist⟩ :=
    F.lHD hC hcomplete yZ
      hK hbound hκ ark hn (Q i) (hQ i) t₀ ht₀ p q hA.le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 8)
      avF jg.le aby dDL
  refine ⟨?_, L₀, Φ, hsource, htarget, dcE, horth, hderiv, ?_, hdist⟩
  · intro s hs x hx
    have lIF : 1 / 2 + 2 * S ≤ ((G.metric 0).edist p q).toReal := by
      linarith
    exact (F.ioU hC hcomplete
      yZ hK hbound (Q i) (hQ i) t₀ ht₀ p (by norm_num : (0 : ℝ) < 1 / 2)
      avF jg.le s hs x
      ((G.metric 0).fkD p q lIF x hx).le).trans
        (hB4.trans (by norm_num))
  · intro w hw t ht
    exact ow w ((Metric.ball_subset_ball hSr.le) hw) t
      ((Metric.ball_subset_ball hSr.le) ht)
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
noncomputable abbrev gDF
    {n : ℕ} {M : Type u} [Qb M] [Qp M] [Qw M]
    [T3Space M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (p : M) : d5.{u} n where
  carrier := Poincare.atD (Qa ℝ (Fin n)) p
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
  connected := isConnected_univ
abbrev jLW
    {n : ℕ} {M : Type u} [Qb M] [Qp M] [Qw M]
    [T3Space M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (p : M) : (gDF (n := n) p).carrier :=
  ⟨p, mem_connectedComponent⟩
end PoincareMT.bY
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance aK7 (M : Type u) [Qb M] [T3Space M]
    [SecondCountableTopology M] : Small.{0} M :=
  Poincare.Topology.SecondCountable.small M
noncomputable local instance aK8 {n : ℕ} (M : Type u)
    [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin n)) M] :
    Qc (Qa ℝ (Fin n)) (Shrink.{0} M) :=
  Poincare.Manifold.emu _ M
local instance aK9 {n : ℕ} (M : Type u) [Qb M]
    [T3Space M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] :
    Qe (𝓡 n) ∞ (Shrink.{0} M) :=
  Poincare.Manifold.gkr (𝓡 n) M
local instance bsl (M : Type u) [Qb M] [T3Space M]
    [SecondCountableTopology M] : T3Space (Shrink.{0} M) :=
  (Poincare.Topology.SecondCountable.bBI M).t3Space
noncomputable local instance bZx (M : Type u)
    [Qb M] [T3Space M] [SecondCountableTopology M] :
    Qp (Shrink.{0} M) := borel (Shrink.{0} M)
local instance bZy (M : Type u) [Qb M] [T3Space M]
    [SecondCountableTopology M] : Qw (Shrink.{0} M) := ⟨rfl⟩
noncomputable def d5.shrink {n : ℕ} (C : d5.{u} n) :
    d5.{0} n where
  carrier := Shrink.{0} C.carrier
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd :=
    (Poincare.Topology.SecondCountable.bBI C.carrier).symm.isEmbedding.secondCountableTopology
  connected := by
    simpa only [image_univ, EquivLike.range_eq_univ] using
      C.connected.image (Poincare.Topology.SecondCountable.bBI C.carrier)
        (Poincare.Topology.SecondCountable.bBI C.carrier).continuous.continuousOn
namespace bY
noncomputable def jLU
    {n : ℕ} (C : ℕ → d5.{u} n) (J : ℕ → Set ℝ)
    (F : ∀ k, bY n (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (a δ : ℝ) (ha : a < 0)
    (hJ : ∀ k, Icc a 0 ⊆ interior (J k)) : auw n (a + δ) δ :=
  jLT (fun k => (C k).shrink) J (fun k => (F k).shrink)
    (fun k => equivShrink (C k).carrier (p k)) a δ ha hJ
private theorem woV
    {n : ℕ} (C : d5.{0} n) (g : C.metric) (s : Set C.carrier)
    {ν : ℝ} (hν : ENNReal.ofReal ν ≤ g.e6 s) :
    ENNReal.ofReal (ν /
      (Measure.addHaarScalarFactor (volume : Measure (Qa ℝ (Fin n)))
        (Measure.hausdorffMeasure (n : ℝ)) : ℝ)) ≤ C.cg9 g s := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor
    (volume : Measure (Qa ℝ (Fin n))) (Measure.hausdorffMeasure (n : ℝ))
  have hc : 0 < c := pos_iff_ne_zero.mpr
    (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n)
  rw [C.piy] at hν
  change ENNReal.ofReal ν ≤ (c : ℝ≥0∞) * C.cg9 g s at hν
  change ENNReal.ofReal (ν / (c : ℝ)) ≤ C.cg9 g s
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hc), ENNReal.ofReal_coe_nnreal,
    ENNReal.div_le_iff (by exact_mod_cast hc.ne') ENNReal.coe_ne_top]
  simpa only [mul_comm] using hν
set_option maxHeartbeats 800000 in
theorem piz
    {m : ℕ} (hC : ai0.{u}) (hm : 0 < m)
    (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
    (F : ∀ k, bY (m + 1) (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) {a δ ν : ℝ}
    (ha : a ≤ -1) (hδ : 0 < δ) (aBe : δ ≤ 1) (dOG : a + δ < 0)
    (hJ : ∀ k, Icc a 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc a 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc a 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hscalar : ∀ k, ∀ t ∈ Icc a 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    (hν : 0 < ν)
    (z9 : ∀ᶠ k in atTop, ENNReal.ofReal ν ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) 1)) :
    ∃ H : axa (m + 1) (a + δ) δ,
      H.sequence = jLU C J F p a δ (by linarith) hJ := by
  let S := jLU C J F p a δ (by linarith) hJ
  have hshift {t : ℝ} (ht : t ∈ Ioo (a + δ) δ) : t - δ ∈ Icc a 0 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hzero : -δ ∈ Icc a 0 := ⟨by linarith, by linarith⟩
  have kq (A : ℝ) : ∀ᶠ k in atTop,
      ∀ s ∈ Ioo (a + δ) δ, ∀ t ∈ Ioo (a + δ) δ,
        ∀ x ∈ (S.flow k).awj s A,
          ((S.flow k).flow.connection t).iQ x ≤
            ((m + 1 : ℕ) : ℝ) ^ 2 * 4 := by
    filter_upwards [hL.eventually_ge_atTop A] with k hk
    intro s hs t ht x hx
    change ((F k).shrink.connection (t - δ)).iQ x ≤ _
    rw [cQ5]
    apply (F k).piw
      hC (hJ k) (yZ k) (p k) (hscalar k) (hshift hs) (hshift ht) hk
    change ((F k).shrink.metric (s - δ)).edist
      (equivShrink (C k).carrier (p k)) x < ENNReal.ofReal A at hx
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, cj6,
      Equiv.symm_apply_apply] using hx
  have ark : ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal (κ * r ^ (m + 1)) ≤ (S.flow k).c2e r := by
    let r : ℝ := 4 * ((m + 1 : ℕ) : ℝ) + 34
    let c : ℝ≥0 := Measure.addHaarScalarFactor
      (volume : Measure (Qa ℝ (Fin (m + 1))))
      (Measure.hausdorffMeasure ((m + 1 : ℕ) : ℝ))
    have hr : 0 < r := by dsimp only [r]; positivity
    have hc : 0 < c := pos_iff_ne_zero.mpr
      (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (m + 1))
    have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
    refine ⟨r, ν / (c * r ^ (m + 1)), hr, by positivity, ?_⟩
    filter_upwards [z9,
      hL.eventually_ge_atTop (64 * (((m + 1 : ℕ) : ℝ) + 8))] with k hk hLk
    have hsub : Icc (-1 : ℝ) 0 ⊆ Icc a 0 := Icc_subset_Icc ha le_rfl
    have aE3 := (F k).woW
      hC hm (fun _ ht => hJ k (hsub ht))
      (fun t ht => hcomplete k t (hsub ht))
      (fun t ht => yZ k t (hsub ht)) (p k)
      (fun t ht x hx => hscalar k t (hsub ht) x
        (hx.trans_le (ENNReal.ofReal_le_ofReal hLk)))
      (show -δ ∈ Icc (-1 : ℝ) 0 from ⟨by linarith, by linarith⟩)
    have cQ : ENNReal.ofReal ν ≤ ((F k).shrink.metric (-δ)).e6
        (((F k).shrink.metric (-δ)).ball (equivShrink (C k).carrier (p k)) r) := by
      rw [eOf, Equiv.symm_apply_apply]
      exact hk.trans aE3
    have dDH := woV (C k).shrink
      ((F k).shrink.metric (-δ))
      (((F k).shrink.metric (-δ)).ball (equivShrink (C k).carrier (p k)) r) cQ
    have heq : ν / ((c : ℝ) * r ^ (m + 1)) * r ^ (m + 1) = ν / (c : ℝ) := by
      field_simp
    dsimp only [S, jLU, anZ.c2e,
      jLT, anZ.azx, d5.bXB, bY.translate]
    rw [zero_add, heq]
    exact dDH
  refine ⟨{
    aTF := ⟨dOG, hδ⟩
    sequence := S
    dTu := ?_
    dpo := ?_
    evx := ?_
    cmZ := ?_
    cSE := ark }, rfl⟩
  · intro k
    change (C k).shrink.cg9 ((F k).shrink.metric (-δ)) =
      (C k).shrink.cg9 ((F k).shrink.metric (0 + -δ))
    rw [zero_add]
  · intro A _
    exact Eventually.of_forall (fun k =>
      ((F k).shrink.metric (0 + -δ)).aLd
        (by simpa only [zero_add, e8C] using hcomplete k (-δ) hzero)
        (equivShrink (C k).carrier (p k)) A)
  · intro A _ I _ _ _ hI
    refine ⟨((m + 1 : ℕ) : ℝ) ^ 2 * 4, by positivity, ?_⟩
    filter_upwards [kq A] with k hk
    refine ⟨aNa.refl (S.flow k)
      (I ×ˢ (S.flow k).azx A), fun _ _ => rfl, ?_⟩
    exact ⟨by positivity, fun t ht x hx => hk 0 ⟨dOG, hδ⟩ t (hI ht) x hx⟩
  · intro A _
    exact ⟨((m + 1 : ℕ) : ℝ) ^ 2 * 4, by positivity, kq A⟩
end bY
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem wng (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M] [Qp M] [Qw M]
        [T3Space M] [Qc (Qa ℝ (Fin n)) M]
        [Qe (𝓡 n) ∞ M]
        (J : Set ℝ) (F : bY n M J) (a b : ℝ),
        a ≤ b → Icc a b ⊆ interior J →
        (∀ t ∈ Icc a b, (F.connection t).adt) →
        (∀ t ∈ Icc a b, mC (F.metric t)) →
        (∀ t ∈ Icc a b, ∀ x : M, (F.connection t).aaO x) →
        ∀ p : M,
          ((F.metric a).e6 ((F.metric a).ball p 1)).toReal - C * (b - a) ≤
            ((F.metric b).e6 ((F.metric b).ball p 1)).toReal := by
  obtain ⟨C, hC, hbound⟩ := srG.{u} n
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ J F a b hab hJ hD hcomplete yZ p
  apply F.wnD
    hab hJ hD hcomplete yZ p 1
  intro t ht
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  apply hbound M (F.metric t) (F.connection t) (hcomplete t ht')
  intro x v w
  exact (by norm_num : (-1 : ℝ) ≤ 0).trans
    ((F.connection t).kHZ
      x (yZ t ht' x) v w)
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qp M] [Qw M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
  {K : oz 3 M} {S : afq K}
theorem zg7
    (hC : kD.{u}) (L : awI S)
    (t : ℝ) (ht : t < 0) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.convergence.limit.carrier.carrier,
      |(L.convergence.limit.flow.connection t).iQ x| ≤ B) ∨
    (L.convergence.limit.flow.connection t).bR0 := by
  by_cases hpos :
      (L.convergence.limit.flow.connection t).bR0
  · exact Or.inr hpos
  · apply Or.inl
    dsimp only [aO.bR0] at hpos
    push Not at hpos
    obtain ⟨x, v, w, hv, hw, hvw, atw⟩ := hpos
    have heq : (L.convergence.limit.flow.connection t).oH x v w =
        (L.convergence.limit.flow.connection t).jW x v w v w := by
      simp only [aO.oH, hv, hw, hvw, one_mul,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one]
    rw [heq] at atw
    have hnonneg := aO.aLF
      (L.convergence.limit.flow.connection t) x
        (L.convergence.limit.au2 t ht x) v w
    exact L.zgO hC t ht x v w hv hw hvw
      (le_antisymm atw hnonneg)
theorem qiZ
    (hC : kD.{u}) (L : awI S)
    (t : ℝ) (ht : t < 0)
    (aFo : ¬ BddAbove
      (range (L.convergence.limit.flow.connection t).aF)) :
    (L.convergence.limit.flow.connection t).bR0 := by
  rcases L.zg7 hC t ht with hbound | hpos
  · exfalso
    exact aFo
      ((L.convergence.limit.mmT hC t ht).mpr hbound)
  · exact hpos
theorem zgV
    (hC : kD.{u}) (L : awI S)
    (t : ℝ) (ht : t < 0)
    (aFo : ¬ BddAbove
      (range (L.convergence.limit.flow.connection t).aF)) :
    aO.bR0
      ((L.convergence.limit.flow.ulift :
        bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).connection t) := by
  let F := L.convergence.limit.flow
  let e : (ULift.{u} L.convergence.limit.carrier.carrier) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      L.convergence.limit.carrier.carrier :=
    Poincare.Manifold.bdh (𝓡 3) L.convergence.limit.carrier.carrier
  have hpos := L.qiZ hC t ht aFo
  intro x v w hv hw hvw
  change ((F.a5z e).connection t).oH x v w > 0
  rw [((F.a5z e).connection t).cyk
    (F.connection t) isOpen_univ e.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)]
  exact hpos (e x) _ _ hv hw hvw
end PoincareMT.awI
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qp M] [Qw M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
  {K : oz 3 M} {S : afq K}
theorem zg8
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    ∃ E : ℝ → ℝ → L.convergence.limit.carrier.carrier → L.convergence.limit.carrier.carrier,
      (∀ s < 0, ∀ x, E s s x = x) ∧
      (∀ s < 0, Qd (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × L.convergence.limit.carrier.carrier => E s p.1 p.2) (Iio 0 ×ˢ univ)) ∧
      (∀ s < 0, ∀ x, ∀ t < 0, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => E s r x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-((L.convergence.limit.flow.connection t).gradient
            (fun y => L.potential (y, t)) (E s t x))))) ∧
      (∀ s < 0, ∀ t < 0, ∀ r < 0, ∀ x, E t r (E s t x) = E s r x) ∧
      (∀ s < 0, ∀ t < 0, Function.LeftInverse (E t s) (E s t) ∧
        Function.RightInverse (E t s) (E s t)) := by
  apply Poincare.Manifold.jdT
    (n := 3) (M := L.convergence.limit.carrier.carrier)
    (X := fun t x => -((L.convergence.limit.flow.connection t).gradient
      (fun y => L.potential (y, t)) x))
    isOpen_Iio (convex_Iio 0) L.zhd
  intro s _ x a b hs hab
  exact L.zhb hC hbound
    a b (hab (right_mem_Icc.mpr (hs.1.trans hs.2))) s hs x
end PoincareMT.awI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem pHw
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0) (D1 : aO g1)
    (e : V ≃L[ℝ] V) (x : V)
    (hzero : ∀ a c : V, D0.aeZ a c x = 0)
    (u v w : V) (i : Fin n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let H : r6 n V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    let S := fun j y => D0.j7 H y ![u, v, e (b j)] +
      D0.j7 H y ![v, u, e (b j)] -
      D0.j7 H y ![e (b j), u, v]
    inner ℝ (b i) (e.symm (fderiv ℝ
      (fun y => D1.aeZ u v y - D0.aeZ u v y) x w)) =
      (1 / 2 : ℝ) * ∑ j,
        (fderiv ℝ (fun y => M04.aXd g1 y e.toContinuousLinearMap i j) x w * S j x +
        M04.aXd g1 x e.toContinuousLinearMap i j *
          (D0.j7 (D0.j7 H) x
              ![w, u, v, e (b j)] +
            D0.j7 (D0.j7 H) x
              ![w, v, u, e (b j)] -
            D0.j7 (D0.j7 H) x
              ![w, e (b j), u, v])) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let H : r6 n V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  let S := fun j y => D0.j7 H y ![u, v, e (b j)] +
    D0.j7 H y ![v, u, e (b j)] -
    D0.j7 H y ![e (b j), u, v]
  let C := fun j y => M04.aXd g1 y e.toContinuousLinearMap i j
  let B := fun y => D1.aeZ u v y - D0.aeZ u v y
  let phi : V →L[ℝ] ℝ := (innerSL ℝ (b i)).comp e.symm.toContinuousLinearMap
  have hH : vX H := cCk g0 g1
  have hH1 := M04.aBA D0 hH
  have hT (z : Fin 3 → V) :
      DifferentiableAt ℝ (fun y => D0.j7 H y z) x :=
    (xBg _ hH1 z).differentiable (by simp) x
  have hS (j : Fin n) : DifferentiableAt ℝ (S j) x :=
    ((hT ![u, v, e (b j)]).add (hT ![v, u, e (b j)])).sub (hT ![e (b j), u, v])
  have hC (j : Fin n) : DifferentiableAt ℝ (C j) x :=
    (xBh g1 e i j).differentiable (by simp) x
  have hB : DifferentiableAt ℝ B x :=
    ((D1.bZO x u v).differentiableAt (by simp)).sub
      ((D0.bZO x u v).differentiableAt (by simp))
  have hleft := congrArg (fun L : V →L[ℝ] ℝ => L w)
    (phi.hasFDerivAt.comp x hB.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => phi (B y)) x w = phi (fderiv ℝ B x w) at hleft
  have heq : (fun y => phi (B y)) = fun y => (1 / 2 : ℝ) * ∑ j, C j y * S j y := by
    funext y
    exact lXz D0 D1 e y u v i
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hC j).hasFDerivAt.mul (hS j).hasFDerivAt)).const_mul (1 / 2 : ℝ)
  have hright := congrArg (fun L : V →L[ℝ] ℝ => L w) hsum.fderiv
  simp only [Pi.mul_apply] at hright
  rw [← heq] at hright
  simp only [smul_apply, smul_eq_mul, sum_apply, add_apply] at hright
  have hSj (j : Fin n) : fderiv ℝ (S j) x w =
      D0.j7 (D0.j7 H) x ![w, u, v, e (b j)] +
      D0.j7 (D0.j7 H) x ![w, v, u, e (b j)] -
      D0.j7 (D0.j7 H) x ![w, e (b j), u, v] := by
    dsimp only [S]
    rw [fderiv_fun_sub ((hT ![u, v, e (b j)]).fun_add (hT ![v, u, e (b j)]))
        (hT ![e (b j), u, v]),
      fderiv_fun_add (hT ![u, v, e (b j)]) (hT ![v, u, e (b j)]), sub_apply, add_apply]
    rw [iwF D0 H hH x hzero ![u, v, e (b j)] w,
      iwF D0 H hH x hzero ![v, u, e (b j)] w,
      iwF D0 H hH x hzero ![e (b j), u, v] w]
    rfl
  have h := hleft.symm.trans hright
  simp only [hSj] at h
  refine h.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [C]
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "V" => EuclideanSpace ℝ I
variable {M : Type*} [Qb M] [Qc V M] [Qe (𝓡 3) ∞ M]
theorem xBn (g : RiemannianMetric 3 M) (x : M)
    (e : V ≃L[ℝ] Qh (𝓡 3) x) (i j : I) :
    M04.aXd g x e.toContinuousLinearMap i j =
      M04.aXd g x e.toContinuousLinearMap j i := by
  rw [← M04.ibq g x e i j,
    ← M04.ibq g x e j i]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _
theorem xGp (g0 g1 : RiemannianMetric 3 M) (x : M)
    (e : V ≃L[ℝ] Qh (𝓡 3) x)
    (he : ∀ v w, g0.inner x (e v) (e w) = inner ℝ v w) :
    ‖a1X
      (M04.aSO g1 x e.toContinuousLinearMap - ContinuousLinearMap.id ℝ V)‖ =
      g0.acp (fun y (w : Fin 2 → Qh (𝓡 3) y) =>
        g1.inner y (w 0) (w 1) - g0.inner y (w 0) (w 1)) x := by
  let b := EuclideanSpace.basisFun I ℝ
  let H : r6 3 M 2 :=
    fun y w => g1.inner y (w 0) (w 1) - g0.inner y (w 0) (w 1)
  have hc : a1X
      (M04.aSO g1 x e.toContinuousLinearMap - ContinuousLinearMap.id ℝ V) =
      WithLp.toLp 2 (fun p : I × I => H x ![e (b p.1), e (b p.2)]) := by
    ext p
    change inner ℝ (b p.1)
      (M04.aSO g1 x e.toContinuousLinearMap (b p.2) - b p.2) =
      g1.inner x (e (b p.1)) (e (b p.2)) - g0.inner x (e (b p.1)) (e (b p.2))
    rw [inner_sub_right,
      real_inner_comm (M04.aSO g1 x e.toContinuousLinearMap (b p.2)) (b p.1),
      fng]
    change g1.inner x (e (b p.2)) (e (b p.1)) - inner ℝ (b p.1) (b p.2) = _
    exact congrArg₂ (fun u v : ℝ => u - v)
      (g1.symm x (e (b p.2)) (e (b p.1))) (he (b p.1) (b p.2)).symm
  rw [hc]
  exact lYn g0 H x ((cCk g0 g1).1 x) e he
theorem pKV (g0 g1 : RiemannianMetric 3 M) (x : M)
    (e : V ≃L[ℝ] TangentSpace (𝓡 3) x)
    (he : ∀ v w, g0.inner x (e v) (e w) = inner ℝ v w) :
    let A := M04.aSO g1 x e.toContinuousLinearMap
    ‖a1X (A.inverse - ContinuousLinearMap.id ℝ V)‖ ≤
      ‖A.inverse‖ * g0.acp (fun y (w : Fin 2 → TangentSpace (𝓡 3) y) =>
        g1.inner y (w 0) (w 1) - g0.inner y (w 0) (w 1)) x := by
  have h := xyi g1 x e
  dsimp only at h
  rwa [xGp g0 g1 x e he] at h
theorem xFE (g0 g1 : RiemannianMetric 3 M) (x : M)
    (e : V ≃L[ℝ] Qh (𝓡 3) x)
    (he : ∀ v w, g0.inner x (e v) (e w) = inner ℝ v w) :
    (WithLp.toLp 2 (fun p : I × I =>
      M04.aXd g1 x e.toContinuousLinearMap p.1 p.2 -
        M04.aXd g0 x e.toContinuousLinearMap p.1 p.2) :
      Qa ℝ (I × I)) =
      a1X ((M04.aSO g1 x e.toContinuousLinearMap).inverse -
        ContinuousLinearMap.id ℝ V) := by
  ext p
  change inner ℝ (EuclideanSpace.basisFun I ℝ p.1)
      ((M04.aSO g1 x e.toContinuousLinearMap).inverse
        (EuclideanSpace.basisFun I ℝ p.2)) -
    inner ℝ (EuclideanSpace.basisFun I ℝ p.1)
      ((M04.aSO g0 x e.toContinuousLinearMap).inverse
        (EuclideanSpace.basisFun I ℝ p.2)) = _
  rw [pI4 g0 x e he, ContinuousLinearMap.inverse_id]
  exact (inner_sub_right _ _ _).symm
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qp M] [Qw M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
theorem pHn {g : RiemannianMetric 3 M}
    (N : nJ g) (hcomplete : mC g)
    (m5 : ∀ x, ∀ w : Qh (𝓡 3) x, 0 ≤ N.connection.e4 x w w) :
    ∃ Lambda : ℝ, 1 < Lambda ∧ ∃ nu : ℝ, 0 < nu ∧
      ∀ {X : Type (max u v)} [Qb X]
        [Qc (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
        [Qp X] [Qw X] [T3Space X]
        [SecondCountableTopology X] [CompactSpace X]
        (h : RiemannianMetric 3 X) (D : aO h)
        (e : Qi M X),
      Qd (𝓡 3) (𝓡 3) ∞ e e.source →
      Qd (𝓡 3) (𝓡 3) ∞ e.symm e.target → N.carrier ⊆ e.source →
      (∀ x ∈ e.source, ∀ w : Qh (𝓡 3) x,
        h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤
          Lambda * g.cV x w) →
      (∀ x ∈ e.source, ∀ w : Qh (𝓡 3) x,
        g.cV x w ≤
          Lambda * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w)) →
      (∀ x ∈ N.carrier,
        |D.aF (e x) - N.connection.aF x| ≤ nu ∧
        |aje h D (e x) - aje g N.connection x| ≤ nu ∧
        |(D.laplacian D.aF (e x) + 2 * D.z6 (e x)) -
          (N.connection.laplacian N.connection.aF x +
            2 * N.connection.z6 x)| ≤ nu) →
      ∀ bAV bP0 : d9 h,
        bAV.epsilon = N.epsilon → bP0.epsilon = N.epsilon →
        bAV.connection = D → bP0.connection = D →
        bAV.carrier = e '' N.j9.carrier →
        bP0.carrier = e '' N.tZ.carrier →
        bP0.lK = e '' N.aa4 →
        bAV.dD = N.j9.dD ∘ e.symm →
        bAV.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) =
          e '' N.j9.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) →
      ∃ H : nJ h,
        H.epsilon = N.epsilon ∧ H.aan = N.aan ∧ H.connection = D ∧
        H.core = e '' N.core ∧ H.vQ = e '' N.vQ ∧
        H.carrier = e '' N.carrier ∧ H.aa4 = e '' N.aa4 ∧
        H.aqJ = N.aqJ ∧ H.j9 = bAV ∧ H.tZ = bP0 := by
  classical
  obtain ⟨LG, hLG, nuG, lYl, apj⟩ := xyv N
  obtain ⟨LC, hLC, nuC, xG8, bV, hbV, xG9⟩ :=
    xGB N hcomplete m5
  obtain ⟨nuA, xHa, bR, bG, bE, hbR, hbG, hbE, aVy⟩ :=
    xy7 N
  let Lambda := min LG LC
  let nu := min nuA (min nuG nuC)
  have aA9 : 1 < Lambda := lt_min hLG hLC
  have hnu : 0 < nu := lt_min xHa (lt_min lYl xG8)
  have hnA : nu ≤ nuA := min_le_left _ _
  have hnG : nu ≤ nuG := (min_le_right _ _).trans (min_le_left _ _)
  have hnC : nu ≤ nuC := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Lambda, aA9, nu, hnu, ?_⟩
  intro X _ _ _ _ _ _ _ _ h D e hf hi hsource j4 jG acM bAV bP0
    xHb xHc pLq xHd dTk
    inM fS0 xHe xHf
  let : T25Space X := T3Space.t25Space
  let : T2Space X := T25Space.t2Space
  have hf1 : ContMDiffOn (𝓡 3) (𝓡 3) 1 e e.source := hf.of_le (by simp)
  have hi1 : ContMDiffOn (𝓡 3) (𝓡 3) 1 e.symm e.target := hi.of_le (by simp)
  have xHg (x : M) (hx : x ∈ e.source) (w : Qh (𝓡 3) x) :
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤ LG * g.cV x w :=
    (j4 x hx w).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
  have xHh (x : M) (hx : x ∈ e.source) (w : Qh (𝓡 3) x) :
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤ LC * g.cV x w :=
    (j4 x hx w).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
  have h9F (x : M) (hx : x ∈ e.source) (w : Qh (𝓡 3) x) :
      g.cV x w ≤ LC * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) :=
    (jG x hx w).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
  obtain ⟨_, bs4, z9⟩ := apj X h D e hf1 hsource xHg
    (fun x hx => (acM x hx).1.trans hnG)
  obtain ⟨mo, hratio, awQ, ay2⟩ := aVy
    (fun x => D.aF (e x)) (fun x => aje h D (e x))
    (fun x => D.laplacian D.aF (e x) + 2 * D.z6 (e x))
    (fun x hx => ⟨(acM x hx).1.trans hnA,
      (acM x hx).2.1.trans hnA, (acM x hx).2.2.trans hnA⟩)
  obtain ⟨r, hr⟩ := xG9 h D e hf1 hi1 hsource xHh h9F
    (fun x hx => by have h := (abs_le.mp (acM x hx).1).1; linarith)
    bAV pLq dTk xHe
  obtain ⟨model⟩ := xF6 N e hf hi hsource
  have fX6 : N.vQ ⊆ e.source := by
    intro x hx
    rw [N.al8] at hx
    exact hsource hx.1
  have lP := N.puo e fX6
  have eao := N.aoh.trans hsource
  have abH : e '' N.aa4 ⊆
      closure (bAV.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) := by
    rw [xHf]
    rintro _ ⟨x, hx, rfl⟩
    exact ((e.continuousOn x (hsource (N.aoY hx))).mono
      (fun _ hz => eao hz.1)).mem_closure_image
      (N.aUy hx)
  let H : nJ h := {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aBZ := N.aBZ
    aan := N.aan
    axN := N.axN
    carrier := e '' N.carrier
    rO := e.isOpen_image_of_subset_source N.rO hsource
    vQ := e '' N.vQ
    aCB := lP.1
    core := e '' N.core
    aA1 := N.aA1.image e
    ar6 := lP.2
    puncture := N.puncture
    aqJ := N.aqJ
    aIN := model
    connection := D
    j9 := bAV
    afa := xHb
    aoh := by rw [dTk]; exact image_mono N.aoh
    baK := pLq
    al8 := by
      rw [dTk, N.al8]
      exact e.puq hsource eao
    aa4 := e '' N.aa4
    tZ := bP0
    aA0 := xHc
    aEz := by rw [inM]; exact image_mono N.aEz
    bq1 := xHd
    ar5 := fS0.symm
    a87 := by
      rw [dTk, N.a87]
      exact e.pur hsource eao
    aUy := abH
    aoY := image_mono N.aoY
    aFw := N.pup e fX6
    bdR := xyA N e hf hi hsource
    ahx := by
      rintro _ ⟨x, hx, rfl⟩
      exact mo x hx
    aPT := bs4
    aKj := by
      refine ⟨bR, hbR, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hratio x hx y hy
    aUB := z9
    ajj := r
    aOC := fun y hy => (hr y hy).1
    a28 := fun y hy => (hr y hy).2.1
    boL := fun y hy => (hr y hy).2.2.1
    aZP := fun y hy => (hr y hy).2.2.2.1
    bkV := ⟨bV, hbV, fun y hy => (hr y hy).2.2.2.2⟩
    aND := by
      refine ⟨bG, hbG, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact awQ x hx
    aUC := by
      refine ⟨bE, hbE, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ay2 x hx
  }
  exact ⟨H, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "V" => EuclideanSpace ℝ I
theorem xCH
    (g : RiemannianMetric 3 V) (e : V ≃L[ℝ] V) (x u : V) (i j : I) :
    fderiv ℝ (fun y => M04.aXd g y e.toContinuousLinearMap i j) x u =
      a1X (fderiv ℝ
        (fun y => (M04.aSO g y e.toContinuousLinearMap).inverse) x u) (i, j) := by
  rw [pIh g e x u i j]
  rw [iv7 _
    ((gHO g e.toContinuousLinearMap).differentiable (by simp) x)
    (M04.c0v g x e) u]
  rfl
theorem xCI
    {g0 g1 : RiemannianMetric 3 V} (D0 : aO g0)
    (e : V ≃L[ℝ] V) (x : V)
    (hzero : ∀ u v : V, D0.aeZ u v x = 0) (i j k : I) :
    let b := EuclideanSpace.basisFun I ℝ
    let H : r6 3 V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    a1X (fderiv ℝ
      (fun y => M04.aSO g1 y e.toContinuousLinearMap) x (e (b i))) (j, k) =
      D0.j7 H x ![e (b i), e (b j), e (b k)] := by
  let b := EuclideanSpace.basisFun I ℝ
  change inner ℝ (b j) ((fderiv ℝ
    (fun y => M04.aSO g1 y e.toContinuousLinearMap) x (e (b i))) (b k)) = _
  rw [real_inner_comm, pIg D0 e x hzero]
  exact pJ6 D0 x (e (b i)) (e (b k)) (e (b j))
theorem xBq
    {g0 g1 : RiemannianMetric 3 V} (D0 : aO g0)
    (e : V ≃L[ℝ] V) (x : V)
    (hzero : ∀ u v : V, D0.aeZ u v x = 0)
    {a : ℝ} (ha : 0 ≤ a)
    (hA : ‖(M04.aSO g1 x e.toContinuousLinearMap).inverse‖ ≤ a) :
    let b := EuclideanSpace.basisFun I ℝ
    let H : r6 3 V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    let P := fun i j k => D0.j7 H x ![e (b i), e (b j), e (b k)]
    let U := fun i j k => fderiv ℝ
      (fun y => M04.aXd g1 y e.toContinuousLinearMap j k) x (e (b i))
    ‖aSV U‖ ≤ a ^ 2 * ‖aSV P‖ := by
  let b := EuclideanSpace.basisFun I ℝ
  let H : r6 3 V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  let P := fun i j k => D0.j7 H x ![e (b i), e (b j), e (b k)]
  let U := fun i j k => fderiv ℝ
    (fun y => M04.aXd g1 y e.toContinuousLinearMap j k) x (e (b i))
  let G := fun y => M04.aSO g1 y e.toContinuousLinearMap
  have hG : DifferentiableAt ℝ G x :=
    (gHO g1 e.toContinuousLinearMap).differentiable (by simp) x
  have hi : (G x).IsInvertible := M04.c0v g1 x e
  have hA2 : ‖(G x).inverse‖ ^ 2 ≤ a ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) ha).mpr hA
  have hUeq (i j k : I) : U i j k = a1X
      (fderiv ℝ (fun y => (G y).inverse) x (e (b i))) (j, k) :=
    xCH g1 e x (e (b i)) j k
  have aQg (i j k : I) : a1X
      (fderiv ℝ G x (e (b i))) (j, k) = P i j k :=
    xCI D0 e x hzero i j k
  change ‖aSV U‖ ≤ a ^ 2 * ‖aSV P‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, pJ7, pJ7, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hbound := (xCJ hG hi
    (v := e (b i))).trans (mul_le_mul_of_nonneg_right hA2 (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mpr hbound
  have fEx : ‖a1X
      (fderiv ℝ (fun y => (G y).inverse) x (e (b i)))‖ ^ 2 =
      ∑ j, ∑ k, U i j k ^ 2 := by
    simpa only [Fintype.sum_prod_type, hUeq] using
      dqG (a1X
        (fderiv ℝ (fun y => (G y).inverse) x (e (b i))))
  have d7A : ‖a1X (fderiv ℝ G x (e (b i)))‖ ^ 2 =
      ∑ j, ∑ k, P i j k ^ 2 := by
    simpa only [Fintype.sum_prod_type, aQg] using
      dqG (a1X (fderiv ℝ G x (e (b i))))
  rwa [mul_pow, fEx, d7A] at hs
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "V" => EuclideanSpace ℝ I
local notation "Tensor" => I → I → I → ℝ
theorem pJI (P : Tensor) :
    ‖aSV (fun k i j => P i j k + P j i k - P k i j)‖ ≤
      3 * ‖aSV P‖ := by
  have heq : aSV (fun k i j => P i j k + P j i k - P k i j) =
      aSV (fun k i j => P i j k) +
        aSV (fun k i j => P j i k) - aSV P := by
    ext p
    rfl
  have kJ : ‖aSV (fun k i j => P j i k)‖ =
      ‖aSV P‖ :=
    (lZe (fun i j k => P j i k)).trans (lZf P)
  rw [heq]
  calc
    _ ≤ ‖aSV (fun k i j => P i j k) +
        aSV (fun k i j => P j i k)‖ + ‖aSV P‖ :=
      norm_sub_le _ _
    _ ≤ (‖aSV (fun k i j => P i j k)‖ +
        ‖aSV (fun k i j => P j i k)‖) + ‖aSV P‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by rw [lZe, kJ]; ring
theorem xDX (L : V →L[ℝ] V) (T : Tensor) :
    ‖aSV (fun k i j =>
      L (WithLp.toLp 2 (fun l => T l i j)) k)‖ ≤ ‖L‖ * ‖aSV T‖ := by
  have h := xDY L
    (fun p : I × I => (WithLp.toLp 2 (fun l => T l p.1 p.2) : V))
  have hr (W : Tensor) :
      ‖(WithLp.toLp 2 (fun p : (I × I) × I => W p.2 p.1.1 p.1.2) :
        Qa ℝ ((I × I) × I))‖ = ‖aSV W‖ :=
    fm9 (Equiv.prodComm (I × I) I) (fun p => W p.1 p.2.1 p.2.2)
  have hleft := hr (fun k i j => L (WithLp.toLp 2 (fun l => T l i j)) k)
  have hright := hr T
  change _ ≤ ‖L‖ * ‖(WithLp.toLp 2 (fun p : (I × I) × I => T p.2 p.1.1 p.1.2) :
    Qa ℝ ((I × I) × I))‖ at h
  rw [hleft, hright] at h
  exact h
private theorem xDZ (L : V →L[ℝ] V) (v : V) (k : I) :
    L v k = ∑ l, inner ℝ (EuclideanSpace.basisFun I ℝ k)
      (L (EuclideanSpace.basisFun I ℝ l)) * v l := by
  let b := EuclideanSpace.basisFun I ℝ
  have h := congrArg (fun w : V => inner ℝ (b k) (L w)) (b.sum_repr v)
  simpa only [map_sum, map_smul, inner_sum, inner_smul_right, b,
    EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_repr, mul_comm] using h.symm
theorem xBr
    {g0 g1 : RiemannianMetric 3 V} (D0 : aO g0) (D1 : aO g1)
    (e : V ≃L[ℝ] V) (x : V) :
    let b := EuclideanSpace.basisFun I ℝ
    let H : r6 3 V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    let P := fun i j k => D0.j7 H x ![e (b i), e (b j), e (b k)]
    let B := fun k i j => inner ℝ (b k) (e.symm
      (D1.aeZ (e (b i)) (e (b j)) x -
        D0.aeZ (e (b i)) (e (b j)) x))
    ‖aSV B‖ ≤ (3 / 2 : ℝ) *
      ‖(M04.aSO g1 x e.toContinuousLinearMap).inverse‖ *
        ‖aSV P‖ := by
  let b := EuclideanSpace.basisFun I ℝ
  let H : r6 3 V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  let P := fun i j k => D0.j7 H x ![e (b i), e (b j), e (b k)]
  let S := fun k i j => P i j k + P j i k - P k i j
  let A := (M04.aSO g1 x e.toContinuousLinearMap).inverse
  let B := fun k i j => inner ℝ (b k) (e.symm
    (D1.aeZ (e (b i)) (e (b j)) x -
      D0.aeZ (e (b i)) (e (b j)) x))
  have heq : aSV B = (1 / 2 : ℝ) •
      aSV (fun k i j => A (WithLp.toLp 2 (fun l => S l i j)) k) := by
    ext p
    change B p.1 p.2.1 p.2.2 = (1 / 2 : ℝ) * A (WithLp.toLp 2 (fun l => S l p.2.1 p.2.2)) p.1
    rw [xDZ]
    exact lXz D0 D1 e x (e (b p.2.1)) (e (b p.2.2)) p.1
  change ‖aSV B‖ ≤ (3 / 2 : ℝ) * ‖A‖ * ‖aSV P‖
  rw [heq, norm_smul, Real.norm_eq_abs]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖A‖ * ‖aSV S‖) :=
      mul_le_mul_of_nonneg_left (xDX A S) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (‖A‖ * (3 * ‖aSV P‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pJI P) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (H : ∀ k, apc (W k)) (t : ℕ → ℝ)
  (ht : ∀ k, t k ∈ (H k).generalized.interval)
  (x : ∀ k, ((H k).generalized.slice (t k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (t k)).aF
    ((H k).history.forward (t k) (ht k) (x k)))
  (alf : Tendsto (fun k => ((F k).connection (t k)).aF
    ((H k).history.forward (t k) (ht k) (x k))) atTop atTop)
noncomputable def aDa : aew.{u} where
  flow k := (H k).generalized
  base k := ⟨t k, x k⟩
  aez k := by
    simpa only [uO.scalar, (H k).aBH (t k) (ht k)]
      using al4 k
  bts := by
    simpa only [uO.scalar, (H _).aBH] using alf
end PoincareMT.je
end
