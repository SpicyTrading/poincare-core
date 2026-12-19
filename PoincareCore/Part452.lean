/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PoincareCore.Part451
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => IsManifold
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => AddCircle
local notation:max "Qk" => Continuous
local notation:max "Ql" => TangentSpace
local notation:max "Qm" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qa M] [CompactSpace M] [T2Space M]
  [Qd (Qc ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "T" => a6B
theorem ovy
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9)
    (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (q0 q1 : Q.circle.Point) {e : Q.charts.Point → E}
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    {axK : E →L[ℝ] aW}
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1) e axK
      (anB Q q0 ∘ ad9) (anB Q q1 ∘ agM)
      H0 H1 (c9 / circumference) degree)
    (hH0 : ∀ y, H0 (y + c9) = H0 y + degree)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + degree)
    (dyF : ∀ y, P.circle.quotient (H0 y) = (ad9 y).2)
    (eMO : ∀ y, P.circle.quotient (H1 y) = (agM y).2)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point) (LC : aO g)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Qk B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hsymm : ∀ q v w, B q v w = B q w v) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : Q.charts.Point) (v : E),
      v ∈ range (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : Ql (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ Z : ah9 (n := (n + 1) + 1) e axK
          (anB Q q0 ∘ ad9) (anB Q q1 ∘ agM)
          H0 H1 (c9 / circumference) degree,
        A.annulus.anI B modulus ≤ Z.annulus.anI B s) :
    ∃ U : aW → Q.charts.Point,
      Qm (𝓡 2) (𝓡 ((n + 1) + 1)) 1 U
        {p : aW | p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Icc (0 : ℝ) 1} ∧
      U =ᵐ[volume.restrict S] A.annulus.map ∘ T ∧
      (∀ x : ℝ, U (g8 x 0) = anB Q q0
        (ad9 (A.arz (x + c9 / 2)))) ∧
      (∀ x : ℝ, U (g8 x 1) = anB Q q1
        (agM (A.aBB (x + c9 / 2)))) ∧
      Qm (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ U S := by
  have hc0 : Qk (e ∘ (anB Q q0 ∘ ad9)) :=
    he.continuous.comp ((csI Q q0).continuous.comp
      axj.continuous)
  have hc1 : Qk (e ∘ (anB Q q1 ∘ agM)) :=
    he.continuous.comp ((csI Q q1).continuous.comp
      aTx.continuous)
  have hp0' : Function.Periodic (anB Q q0 ∘ ad9) c9 :=
    fun x => congrArg (anB Q q0) (hp0 x)
  have hp1' : Function.Periodic (anB Q q1 ∘ agM) c9 :=
    fun x => congrArg (anB Q q1) (hp1 x)
  have hdegree := k7M P.circle (fun x => (ad9 x).2)
    (fun x => congrArg Prod.snd (hp0 x)) H0 hH0 dyF
  obtain ⟨W, hcont, hmap, hl0, hl1, -, -, dPQ⟩ :=
    uqr P Q (he.of_le (by simp)) hei
      yA bb9 A hc0 hc1 hp0' hp1' hH0 hH1 hdegree g B hB hb hpos hdiag hmod ai4
  let U := csJ W.annulus.map
    ((anB Q q0 ∘ ad9) ∘ W.arz)
    ((anB Q q1 ∘ agM) ∘ W.aBB)
  have hC1 :=
    ovt P Q time ad9 agM axj aTx
      hp0 hp1 a5p bku q0 q1 he hei yA bb9 W hcont hH0 hH1 dyF eMO g LC B
      hB hb hsymm hpos hC atg hdiag hmod dPQ
  have hWi := fKf P Q e (he.of_le (by simp))
    hei.isEmbedding yA axK bb9 W g B hB hb hdiag hmod (dPQ modulus hmod) hcont
  refine ⟨U, hC1, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hmap, ae_restrict_mem isOpen_interior.measurableSet] with p hp hpS
    have hc := (aZJ p).mp hpS
    exact (h6X _ _ _ ⟨hc.2.2.1, hc.2.2.2⟩).trans hp
  · intro x
    rw [show U (g8 x 0) = anB Q q0 (ad9 (W.arz x)) from
      k7O _ _ _ x, hl0]
    exact k82 hp0' x
  · intro x
    rw [show U (g8 x 1) = anB Q q1 (agM (W.aBB x)) from
      ovI _ _ _ x, hl1]
    exact k82 hp1' x
  · apply hWi.congr
    intro p hp
    have hc := (aZJ p).mp hp
    exact h6X _ _ _ ⟨hc.2.2.1, hc.2.2.2⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {n : ℕ} {M : Type*} [MetricSpace M]
  [Qd (Qc ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem ukM
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (hc0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 c0)
    (hc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 c1) {eps : ℝ} (oQ : 0 < eps) :
    ∃ G : Plane → M, Qm (𝓡 2) (𝓡 n) 1 G {p | p ≠ 0} ∧
      (∀ x : ℝ, G (afM (1, x / c9)) = c0 x) ∧
      (∀ x : ℝ, G (afM (2, x / c9)) = c1 x) ∧
      IntegrableOn (abV g G) aaP ∧
      (∫ p in aaP, abV g G p) < A.area + eps := by
  obtain ⟨B, hBA, gut, jvg, -⟩ := uis A hc0 hc1
  obtain ⟨F, hFc, hdesc, hFL⟩ := ulx B
  obtain ⟨hFI, hFA⟩ := ulO B hdesc
  have hlocal := ukq g hFL
  let K : Set Plane := {p | ‖p‖ ∈ Icc (5 / 4 : ℝ) (3 / 2)}
  have hK : Qe K := by
    apply (isCompact_closedBall (0 : Plane) (3 / 2)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
    intro p hp
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2
  have hKW : K ⊆ aaP := by
    intro p hp
    change 1 < ‖p‖ ∧ ‖p‖ < 2
    have hp' : 5 / 4 ≤ ‖p‖ ∧ ‖p‖ ≤ (3 / 2 : ℝ) := hp
    constructor <;> linarith
  have hWO : aaP ⊆ {p : Plane | p ≠ 0} := by
    intro p hp
    exact norm_pos_iff.mp (zero_lt_one.trans hp.1)
  have hO : IsOpen {p : Plane | p ≠ 0} := isOpen_ne
  obtain ⟨G, -, -, hGa, hGp, hGK, -, hGI, hGA⟩ :=
    uji g F hO a5t hWO subset_rfl
      hK hKW a5t.measurableSet hFc hlocal hFI oQ
  have umv : Qm (𝓡 2) (𝓡 n) 1 G {p | p ≠ 0} := by
    intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hpK : p ∈ K
    · exact hGK p hpK
    · apply hGp p
      apply ulz hc0 hc1 gut jvg hdesc hp
      by_cases hlo : ‖p‖ < (5 / 4 : ℝ)
      · exact Or.inl hlo
      · exact Or.inr (lt_of_not_ge (fun hhi => hpK ⟨le_of_not_gt hlo, hhi⟩))
  have fq (r : ℝ) (hr : r = 1 ∨ r = 2) (x : ℝ) :
      G (afM (r, x / c9)) = F (afM (r, x / c9)) := by
    apply (hGa _ _).self_of_nhds
    have hnorm : ‖afM (r, x / c9)‖ = r := by
      rw [afM, csN, abs_of_pos]
      rcases hr with rfl | rfl <;> norm_num
    intro hp
    change 1 < ‖afM (r, x / c9)‖ ∧
      ‖afM (r, x / c9)‖ < 2 at hp
    rw [hnorm] at hp
    rcases hr with rfl | rfl <;> linarith [hp.1, hp.2]
  have hP : c9 ≠ 0 := by unfold c9; positivity
  refine ⟨G, umv, ?_, ?_, hGI, ?_⟩
  · intro x
    rw [fq 1 (Or.inl rfl), hdesc _ (by norm_num)]
    simpa only [d6v, dmz, sub_self,
      projIcc_left, mul_div_cancel₀ x hP] using B.bFl x
  · intro x
    rw [fq 2 (Or.inr rfl), hdesc _ (by norm_num)]
    simpa only [d6v, dmz, show (2 : ℝ) - 1 = 1 by norm_num,
      projIcc_right, mul_div_cancel₀ x hP] using B.bLx x
  · rw [hFA, hBA] at hGA
    exact hGA
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Strip" => Set.preimage (fun p : Plane => p 1) (Ioo (0 : ℝ) 1)
local notation "K" => Set.preimage a2T (Ici (0 : ℝ))
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qc ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem oxv
    (g : RiemannianMetric n M) (q : RiemannianMetric 2 Plane)
    {f : Plane → M} {F : Plane → Plane} {p : Plane}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 n) f (F p))
    (hF : DifferentiableAt ℝ F p)
    (arJ : ∀ v : Plane,
      g.inner (f (F p)) (mfderiv (𝓡 2) (𝓡 n) f (F p) v)
        (mfderiv (𝓡 2) (𝓡 n) f (F p) v) ≤ q.inner (F p) v v) (i : Fin 2) :
    xZ g (f ∘ F) p i i ≤ xZ q F p i i := by
  unfold xZ
  rw [mfderiv_comp p hf (mdifferentiableAt_iff_differentiableAt.mpr hF)]
  exact arJ _
variable [T2Space M]
theorem ukN
    (g : RiemannianMetric n M) (f : Plane → M)
    {U : Set Plane} (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Qm (𝓡 2) (𝓡 n) 1 f U) (eta : ℝ) (jh : 0 < eta) :
    ∃ r : ℝ, 0 < r ∧ ∃ aie ajd : aZI,
      ContDiff ℝ 1 aie.map ∧ ContDiff ℝ 1 ajd.map ∧
      StrictMono aie.map ∧ StrictMono ajd.map ∧
      (∀ x : ℝ, 0 < deriv aie.map x) ∧ (∀ x : ℝ, 0 < deriv ajd.map x) ∧
      ∃ A : agw g
        ((fun x => f (afM (1, x / c9))) ∘ aie.map)
        ((fun x => f (afM (2, x / c9))) ∘ ajd.map),
        Qm (𝓡 2) (𝓡 n) 1 A.map Strip ∧
        IntegrableOn (fun p => (r * xZ g A.map p 0 0 +
          r⁻¹ * xZ g A.map p 1 1) / 2) pJ ∧
        cav g A r <
          (∫ x in aaP, abV g f x) + eta := by
  obtain ⟨q, arJ, cQ⟩ := ulT g f
    dAq hU hKU hf eta jh
  have aEn : (∫ p in aaP, abV q id p) <
      (∫ p in aaP, abV g f p) + eta := by
    simpa only [setIntegral_congr_set owW] using cQ
  obtain ⟨r, hr, L, F, aie, ajd, hF, hFs, aRc, csS, -, -, p8,
    hs0, hs1, hm0, hm1, hd0, hd1, hb0, hb1, abP, hFA, aeW⟩ :=
    ukw q
  have hclosure : closure aaP ⊆ K :=
    closure_minimal (fun x hx => ((csL x).mpr hx).le)
      (isClosed_le continuous_const eq8.continuous)
  have hmaps : MapsTo F pJ U :=
    fun _ hp => hKU (hclosure (csS ⟨hp.2.2.1, hp.2.2.2⟩))
  obtain ⟨A, aH8⟩ :=
    ul8 g f hU hf hF hmaps p8 aie ajd hb0 hb1
  have h7z : IsOpen Strip := isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous
  have jvc : MapsTo F Strip K :=
    fun _ hp => ((csL _).mpr (aRc hp)).le
  have hu : Qm (𝓡 2) (𝓡 n) 1 (f ∘ F) Strip :=
    hf.comp (contMDiffOn_iff_contDiffOn.mpr (hFs.of_le (by simp)))
      (fun _ hp => hKU (jvc hp))
  let E := aE9 g r (f ∘ F)
  have eLK (p : Plane) : 0 ≤ E p := by
    exact div_nonneg (add_nonneg
      (mul_nonneg hr.le (bZU g (f ∘ F) p 0))
      (mul_nonneg (inv_nonneg.mpr hr.le) (bZU g (f ∘ F) p 1)))
      (by norm_num)
  have b4C {p : Plane} (hp : p ∈ bqA) :
      E p ≤ abV q F p := by
    have hFd := (hFs.contDiffAt (h7z.mem_nhds hp.1)).differentiableAt (by simp)
    have hfd := (hf.contMDiffAt (hU.mem_nhds (hKU (jvc hp.1)))).mdifferentiableAt one_ne_zero
    have h0 := mul_le_mul_of_nonneg_left
      (oxv g q hfd hFd (arJ _ (jvc hp.1)) 0) hr.le
    have h1 := mul_le_mul_of_nonneg_left
      (oxv g q hfd hFd (arJ _ (jvc hp.1)) 1) (inv_nonneg.mpr hr.le)
    rw [← ulU q F hr p (abP p hp.1).1 (abP p hp.1).2]
    exact div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
  have hEc : ContinuousOn E Strip := by
    have hG := oxn g h7z hu
    have hentry (i j : Fin 2) : ContinuousOn (fun p => xZ g (f ∘ F) p i j) Strip :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hG)
    exact ((continuousOn_const.mul (hentry 0 0)).add
      (continuousOn_const.mul (hentry 1 1))).div_const 2
  have hEI : IntegrableOn E bqA := by
    apply hFA.mono' ((hEc.mono (fun _ hp => hp.1)).aestronglyMeasurable
      csO)
    filter_upwards [ae_restrict_mem csO] with p hp
    rw [Real.norm_of_nonneg (eLK p)]
    exact b4C hp
  have umf : IntegrableOn E pJ :=
    (integrableOn_congr_set_ae ju7).mp hEI
  have zQ := h6L g r aH8
  have hAI : IntegrableOn (aE9 g r A.map) pJ :=
    umf.congr zQ.symm
  have cy4 : EqOn A.map (f ∘ F) {p | p 1 ∈ Icc (0 : ℝ) 1} :=
    ukJ (f := A.map) (g := f ∘ F)
      (fun x s _ => A.periodic x s) (fun x s hs => congrArg f (p8 x s hs)) aH8
  have umg : EqOn A.map (f ∘ F) Strip := fun _ hp => cy4 ⟨hp.1.le, hp.2.le⟩
  refine ⟨r, hr, aie, ajd, hs0, hs1, hm0, hm1, hd0, hd1, A,
    hu.congr umg, hAI, ?_⟩
  calc
    cav g A r = ∫ p in pJ, E p :=
      integral_congr_ae zQ
    _ = ∫ p in bqA, E p :=
      (setIntegral_congr_set ju7).symm
    _ ≤ ∫ p in bqA, abV q F p := by
      apply integral_mono_ae hEI hFA
      filter_upwards [ae_restrict_mem csO] with p hp
      exact b4C hp
    _ = ∫ x in aaP, abV q id x := aeW
    _ < (∫ x in aaP, abV g f x) + eta := aEn
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
private theorem jxP
    (F : Qb Plane d6)
    (b : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (i : Fin 3)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    adz (b (i.succAbove 0)) (b (i.succAbove 1)) t ∈ F.source := by
  apply hsource
  apply Euler.fe1 b i
  rw [← Euler.b9v]
  exact mem_image_of_mem _ ht
private theorem uLw
    (F : Qb Plane d6)
    (b : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (i : Fin 3) :
    InjOn (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) (Icc (0 : ℝ) 1) := by
  intro s hs t ht heq
  have h := F.injOn (jxP F b hsource i hs)
    (jxP F b hsource i ht) heq
  simp only [Euler.gvm] at h
  apply AffineMap.lineMap_injective ℝ (b.ind.injective.ne ?_) h
  intro hi
  have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective hi
  exact (by decide : (0 : Fin 2) ≠ 1) h01
private theorem uLx
    (F : Qb Plane d6)
    (b : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (i : Fin 3) :
    ContinuousOn (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1)))
      (Icc (0 : ℝ) 1) := by
  apply F.continuousOn.comp (by unfold adz; fun_prop)
  exact fun t ht => jxP F b hsource i ht
theorem uLy
    (F : Qb Plane d6)
    (b : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (i : Fin 3)
    {A B : Set d6} (hAcompact : Qe A) (hBcompact : Qe B)
    (lfM : IsPreconnected A) (lfN : IsPreconnected B)
    (daE : A ⊆ F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)))
    (clK : B ⊆ F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) :
    IsPreconnected (A ∩ B) := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨a, d, ha, hd, _, aH8⟩ :=
        jxQ F b hsource i hAcompact lfM hA daE
      obtain ⟨a', d', ha', hd', _, aUp⟩ :=
        jxQ F b hsource i hBcompact lfN hB clK
      have hsub : Icc a d ⊆ Icc (0 : ℝ) 1 := fun _ ht =>
        ⟨ha.1.trans ht.1, ht.2.trans hd.2⟩
      have hsub' : Icc a' d' ⊆ Icc (0 : ℝ) 1 := fun _ ht =>
        ⟨ha'.1.trans ht.1, ht.2.trans hd'.2⟩
      rw [aH8, aUp, ← (uLw F b hsource i).image_inter hsub hsub']
      exact ((convex_Icc a d).inter (convex_Icc a' d')).isPreconnected.image _
        ((uLx F b hsource i).mono (inter_subset_left.trans hsub))
    · rw [not_nonempty_iff_eq_empty.mp hB, inter_empty]
      exact isPreconnected_empty
  · rw [not_nonempty_iff_eq_empty.mp hA, empty_inter]
    exact isPreconnected_empty
theorem oGQ
    (F : Qb Plane d6)
    (b c : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (aGe : convexHull ℝ (range c) ⊆ convexHull ℝ (range b))
    (i : Fin 3) {a d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    IsPreconnected ((F '' convexHull ℝ (range c)) ∩
      ((F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) '' uIcc a d)) := by
  let e : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap (b (i.succAbove 0)) (b (i.succAbove 1))
  have ahM : uIcc a d ⊆ Icc (0 : ℝ) 1 := fun _ ht =>
    ⟨(le_min ha.1 hd.1).trans ht.1, ht.2.trans (max_le ha.2 hd.2)⟩
  have he : adz (b (i.succAbove 0)) (b (i.succAbove 1)) = e :=
    funext (Euler.gvm _ _)
  have hsrc : e '' uIcc a d ⊆ F.source := by
    rintro z ⟨t, ht, rfl⟩
    rw [← he]
    exact jxP F b hsource i (ahM ht)
  rw [he, image_comp, ← F.injOn.image_inter (aGe.trans hsource) hsrc]
  exact ((convex_convexHull ℝ _).inter ((convex_uIcc a d).affine_image e)).isPreconnected.image F
    (F.continuousOn.mono (inter_subset_left.trans (aGe.trans hsource)))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory InnerProductGeometry
open scoped ENNReal Topology
namespace PoincareMT
private theorem uNn (x y : ℂ) :
    Convex ℝ {z : ℂ | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z = s • x + t • y} := by
  let L : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y
  have heq : {z : ℂ | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z = s • x + t • y} =
      L '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext z
    constructor
    · rintro ⟨s, t, hs, ht, hz⟩
      exact ⟨(s, t), ⟨hs, ht⟩, hz.symm⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, hz⟩
      exact ⟨s, t, hs, ht, hz.symm⟩
  rw [heq]
  exact ((convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))).linear_image L.toLinearMap
theorem uIr
    {I : Type*} [Fintype I] (x y : I → ℂ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hangle : ∀ i, angle (x i) (y i) ∈ Ioo (0 : ℝ) Real.pi)
    (asY : ∀ᵐ z : ℂ, ∃! i, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      z = s • x i + t • y i) :
    (∑ i, angle (x i) (y i)) = 2 * Real.pi := by
  classical
  let C (i : I) : Set ℂ := {z | ‖z‖ < 1 ∧
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z = s • x i + t • y i}
  have hconv (i : I) : Convex ℝ (C i) := by
    have hset : C i = Metric.ball (0 : ℂ) 1 ∩
        {z : ℂ | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z = s • x i + t • y i} := by
      ext z
      dsimp [C]
      change (‖z‖ < 1 ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
        z = s • x i + t • y i) ↔
        (z ∈ Metric.ball (0 : ℂ) 1 ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
          z = s • x i + t • y i)
      rw [Metric.mem_ball, dist_zero_right]
    rw [hset]
    exact (convex_ball (0 : ℂ) 1).inter (uNn (x i) (y i))
  have hdisj : Pairwise (fun i j => AEDisjoint volume (C i) (C j)) := by
    intro i j hij
    rw [AEDisjoint]
    apply measure_mono_null_ae
    · filter_upwards [asY] with z hz hboth
      obtain ⟨k, _, hk⟩ := hz
      exact (hij ((hk i hboth.1.2).trans (hk j hboth.2.2).symm)).elim
    · exact measure_empty
  have hcover : (⋃ i, C i) =ᵐ[volume] Metric.ball (0 : ℂ) 1 := by
    filter_upwards [asY] with z hz
    change (z ∈ ⋃ i, C i) = (z ∈ Metric.ball (0 : ℂ) 1)
    apply propext
    constructor
    · intro eN6
      obtain ⟨i, hi⟩ := mem_iUnion.mp eN6
      change z ∈ C i at hi
      rw [Metric.mem_ball, dist_zero_right]
      exact hi.1
    · intro hball
      rw [Metric.mem_ball, dist_zero_right] at hball
      obtain ⟨i, hi, _⟩ := hz
      exact mem_iUnion.mpr ⟨i, ⟨hball, hi⟩⟩
  have hsum : (∑ i, volume (C i)) = volume (Metric.ball (0 : ℂ) 1) := by
    calc
      _ = volume (⋃ i, C i) := by
        symm
        simpa only [tsum_fintype] using measure_iUnion₀ hdisj
          (fun i => (hconv i).nullMeasurableSet volume)
      _ = _ := measure_congr hcover
  have aeW (i : I) : volume (C i) =
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (angle (x i) (y i)) := by
    simpa only [one_pow] using oDG
      (by norm_num : (0 : ℝ) < 1) (hx i) (hy i) (hangle i)
  simp_rw [aeW] at hsum
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => (hangle i).1.le), Complex.volume_ball] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  have uNo : 0 ≤ ∑ i, angle (x i) (y i) :=
    Finset.sum_nonneg (fun i _ => (hangle i).1.le)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal uNo, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.coe_toReal] at hreal
  change (1 / 2 : ℝ) * ∑ i, angle (x i) (y i) = Real.pi at hreal
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Matrix
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
structure bWM
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T : Bool → ℝ} {S : ℝ} {U : Set d6}
    (C : bFA gamma sigma T S U) (b : Bool → ℝ) where
  joined : eNN C b
  reversed : Bool
  third : bWG (fun t => sigma (if reversed then S - t else t))
    (C.radius (if reversed then true else false))
    (S - C.radius (if reversed then false else true)) U
  separated : ∀ i, Disjoint (third.rE i).carrier
    (ffh joined.chain joined.patch)
  dAG : ∀ i, (C.carrier false ∪ C.carrier true) ∩ (third.rE i).carrier =
    (if third.cut i.castSucc = C.radius (if reversed then true else false)
      then (third.rE i).akV else ∅) ∪
    (if third.cut i.succ = S - C.radius (if reversed then false else true)
      then (third.rE i).ajW else ∅)
  oGE : ∀ p ∈ Icc (0 : ℝ) S,
    ∃ W : Set d6, IsOpen W ∧ sigma p ∈ W ∧
      W ∩ closure U ⊆ (C.carrier false ∪ C.carrier true) ∪ ⋃ i, (third.rE i).carrier
namespace bWM
variable {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
  {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
  {C : bFA gamma sigma T S U}
  (D : bWM C b)
abbrev carrier : Set d6 :=
  ((C.carrier false ∪ C.carrier true) ∪
    ffh D.joined.chain D.joined.patch) ∪ ⋃ i, (D.third.rE i).carrier
theorem occupied : D.carrier ⊆ closure U :=
  union_subset D.joined.occupied (iUnion_subset D.third.occupied)
theorem iaz
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) :
    ∀ p ∈ frontier U, ∃ W : Set d6, IsOpen W ∧ p ∈ W ∧
      W ∩ closure U ⊆ D.carrier := by
  intro p hp
  rw [cW] at hp
  rcases hp with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
  · obtain ⟨W, hW, hpW, hcov⟩ := D.joined.covered false t ht
    exact ⟨W, hW, hpW, hcov.trans subset_union_left⟩
  · obtain ⟨W, hW, hpW, hcov⟩ := D.joined.covered true t ht
    exact ⟨W, hW, hpW, hcov.trans subset_union_left⟩
  · obtain ⟨W, hW, hpW, hcov⟩ := D.oGE t ht
    exact ⟨W, hW, hpW, hcov.trans (union_subset
      (subset_union_left.trans subset_union_left) subset_union_right)⟩
end bWM
theorem uKX
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T b : Bool → ℝ} {S : ℝ} (hg : ∀ e, ContDiff ℝ ∞ (gamma e))
    (hs : ContDiff ℝ ∞ sigma) (hsi : InjOn sigma (Icc 0 S))
    (bFv : ∀ t ∈ Ioo (0 : ℝ) S, deriv sigma t ≠ 0)
    (hstart : sigma 0 = gamma false 0) (j6 : sigma S = gamma true (T true))
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (C : bFA gamma sigma T S U) (J : eNN C b) :
    Nonempty (bWM C b) := by
  have arA : frontier U = sigma '' Icc 0 S ∪
      (gamma false '' Icc 0 (T false) ∪ gamma true '' Icc 0 (T true)) :=
    cW.trans (union_comm _ _)
  have kO (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) S) :
      sigma t ∉ gamma false '' Icc 0 (T false) ∪ gamma true '' Icc 0 (T true) := by
    rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩)
    · exact ht.1.ne' (has x hx t (Ioo_subset_Icc_self ht) he).2
    · exact ht.2.ne (hbs x hx t (Ioo_subset_Icc_self ht) he).2
  have hrS (e : Bool) : C.radius e ≤ S / 3 := (C.cHP e).trans
    (div_le_div_of_nonneg_right (min_le_right (T e) S) (by norm_num))
  have hrT (e : Bool) : C.radius e ≤ T e := by
    have h := (C.cHP e).trans
      (div_le_div_of_nonneg_right (min_le_left (T e) S) (by norm_num : (0 : ℝ) ≤ 3))
    have hT := (J.aJb e).1.trans (J.aJb e).2
    linarith
  have htip (e : Bool) : ((0 : ℝ), C.radius e) ∈ (C.chart e).source := by
    simpa only [awP, if_true, Prod.fst_zero, Prod.snd_zero,
      zero_add, one_mul, add_zero] using
      (C.d7g e (true, true) (C.radius e) ⟨(C.radius_pos e).le, le_rfl⟩).2
  have iJ (e : Bool) :
      (fun s => gamma e (if e then T e - s else s)) '' Icc 0 (C.radius e) ⊆
        gamma false '' Icc 0 (T false) ∪ gamma true '' Icc 0 (T true) := by
    rintro p ⟨s, hs, rfl⟩
    cases e
    · exact Or.inl ⟨s, ⟨hs.1, hs.2.trans (hrT false)⟩, rfl⟩
    · apply Or.inr
      refine ⟨T true - s, ?_, rfl⟩
      constructor <;> linarith [hs.1, hs.2, hrT true]
  have bao (e : Bool) : C.carrier e ∩ frontier U ⊆
      (fun s => sigma (if e then S - s else s)) '' Icc 0 (C.radius e) ∪
        (gamma false '' Icc 0 (T false) ∪ gamma true '' Icc 0 (T true)) := by
    intro p hp
    rcases (C.b5F e).subset hp with h | h
    · exact Or.inr (iJ e h)
    · exact Or.inl h
  have aij (e : Bool) : ∃ W : Set d6, IsOpen W ∧
      sigma (if e then S else 0) ∈ W ∧ W ∩ closure U ⊆ C.carrier e := by
    refine ⟨C.neighborhood e, C.a5x e, ?_, C.gv1 e⟩
    cases e
    · change sigma 0 ∈ C.neighborhood false
      rw [hstart]
      exact C.aKG false
    · change sigma S ∈ C.neighborhood true
      rw [j6]
      exact C.aKG true
  obtain ⟨reversed, E, hsep, kS, hcover⟩ := uGI
    hs hsi bFv ((isCompact_Icc.image (hg false).continuous).union
      (isCompact_Icc.image (hg true).continuous)) kO hU hV hUV arA hfV
    J.h9l J.oFf C.radius C.radius_pos hrS C.chart C.cap C.positive
    (fun e i => ⟨C.erR e i, C.erS e i, C.cHO e i,
      C.dQv e i, C.dQw e i, C.erT e i, C.erU e i⟩)
    C.c0f htip C.occupied C.separated bao aij
  exact ⟨{
    joined := J
    reversed := reversed
    third := E
    separated := hsep
    dAG := kS
    oGE := hcover }⟩
theorem uKY
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, ContDiff ℝ ∞ (gamma e))
    (hs : ContDiff ℝ ∞ sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e))) (hsi : InjOn sigma (Icc 0 S))
    (hstart : sigma 0 = gamma false 0) (j6 : sigma S = gamma true (T true))
    (hjoin : gamma false (T false) = gamma true 0)
    (hreg : deriv (gamma false) (T false) ≠ 0)
    (aks : deriv (gamma true) 0 = speed • deriv (gamma false) (T false))
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    (l7 : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), deriv (gamma e) t ≠ 0)
    (bFv : ∀ t ∈ Ioo (0 : ℝ) S, deriv sigma t ≠ 0)
    (bAl : LinearIndependent ℝ
      (![deriv (gamma false) 0, deriv sigma 0] : Fin 2 → d6))
    (bAk : LinearIndependent ℝ
      (![-deriv (gamma true) (T true), -deriv sigma S] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (acX : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma e t + z • ajJ (deriv (gamma e) t) ∈ U) :
    ∃ C : bFA gamma sigma T S U,
      ∃ b : Bool → ℝ, Nonempty (bWM C b) := by
  obtain ⟨C⟩ := uKU gamma sigma T hg hs hT hS hinj hsi
    hstart j6 hab bAl bAk hU hV hUV cW hfV
  obtain ⟨b, ⟨J⟩⟩ := uKZ gamma sigma T hg
    hs.continuous hT hS oM hinj hjoin hreg aks hab has hbs l7 hU hV hUV cW hfV acX C
  exact ⟨C, b, uKX hg hs hsi bFv hstart j6 has hbs
    hU hV hUV cW hfV C J⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace PoincareMT
theorem uNr
    {base alpha beta : ℝ → d6}
    (hc : ContDiff ℝ ∞ base) (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {D A B : ℝ} (hci : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hbi : InjOn beta (Icc 0 B))
    (cHR : ∀ t ∈ Ioo 0 D, deriv base t ≠ 0)
    (bfC : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U)
    (C : dQC base alpha beta D A B U) :
    Nonempty (b0U C) := by
  have hcap := uNs C aM6 aO8 ao6 cW
  have h0D : C.radius 0 ≤ D := (C.fMa 0).le
  have h0A : C.radius 0 ≤ A := (C.fMb 0).le
  have h1D : C.radius 1 ≤ D := (C.fMa 1).le
  have h1B : C.radius 1 ≤ B := (C.fMb 1).le
  have h2A : C.radius 2 ≤ A := (C.fMa 2).le
  have h2B : C.radius 2 ≤ B := (C.fMb 2).le
  have uNt : ∀ t ∈ Ioo 0 D,
      base t ∉ alpha '' Icc 0 A ∪ beta '' Icc 0 B := by
    rintro t ht (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact ht.1.ne' (aM6 t (Ioo_subset_Icc_self ht) s hs he.symm).1
    · exact ht.2.ne (aO8 t (Ioo_subset_Icc_self ht) s hs he.symm).1
  have daI (e : Bool) : C.carrier (if e then 1 else 0) ∩ frontier U ⊆
      (fun s => base (if e then D - s else s)) '' Icc 0 (C.radius (if e then 1 else 0)) ∪
        (alpha '' Icc 0 A ∪ beta '' Icc 0 B) := by
    intro p hp
    cases e
    · rcases (C.b5F 0).subset hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (image_mono (Icc_subset_Icc le_rfl h0A) h))
    · rcases (C.b5F 1).subset hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (image_mono (Icc_subset_Icc le_rfl h1B) h))
  obtain ⟨ctd, E0, h0Z, h0K, uNu, lgv⟩ :=
    lgu C (fun e => if e then 1 else 0)
      (by decide) (fun _ => false) hc hci cHR
      ((isCompact_Icc.image ha.continuous).union (isCompact_Icc.image hb.continuous))
      uNt hU hV hUV cW hfV (C.compact 2).isClosed hcap.2.2.symm
      (by
        intro e
        cases e
        · exact C.jx3 0
        · exact C.jx3 1)
      (by
        intro e s
        cases e
        · exact C.c0e 0 s
        · exact C.c0e 1 s) daI
  let D0 : dam C (fun e => if e then 1 else 0) base D :=
    ⟨ctd, E0, uNu, lgv⟩
  have bkB : frontier U = alpha '' Icc 0 A ∪ (base '' Icc 0 D ∪ beta '' Icc 0 B) := by
    rw [cW]
    ac_rfl
  have cHL : ∀ t ∈ Ioo 0 A,
      alpha t ∉ base '' Icc 0 D ∪ beta '' Icc 0 B := by
    rintro t ht (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact ht.1.ne' (aM6 s hs t (Ioo_subset_Icc_self ht) he).2
    · exact ht.2.ne (ao6 t (Ioo_subset_Icc_self ht) s hs he.symm).1
  have uNv : Disjoint (alpha '' Icc 0 A) (C.carrier 1 ∪ D0.bands) := by
    apply disjoint_left.mpr
    intro p hp hZ
    rcases hZ with h | h
    · exact disjoint_left.mp hcap.2.1 h hp
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (h0K i) hi (Or.inl hp)
  have bFC (e : Bool) : C.carrier (if e then 2 else 0) ∩ frontier U ⊆
      (fun s => alpha (if e then A - s else s)) '' Icc 0 (C.radius (if e then 2 else 0)) ∪
        (base '' Icc 0 D ∪ beta '' Icc 0 B) := by
    intro p hp
    cases e
    · rcases (C.b5F 0).subset hp with h | h
      · exact Or.inr (Or.inl (image_mono (Icc_subset_Icc le_rfl h0D) h))
      · exact Or.inl h
    · rcases (C.b5F 2).subset hp with h | h
      · exact Or.inl h
      · obtain ⟨s, hs, rfl⟩ := h
        exact Or.inr (Or.inr ⟨B - s,
          ⟨by linarith only [hs.2, h2B], by linarith only [hs.1]⟩, rfl⟩)
  obtain ⟨c0n, E1, h1Z, h1K, uNw, lgw⟩ :=
    lgu C (fun e => if e then 2 else 0)
      (by decide) (fun e => !e) ha hai bfC
      ((isCompact_Icc.image hc.continuous).union (isCompact_Icc.image hb.continuous))
      cHL hU hV hUV bkB hfV ((C.compact 1).isClosed.union D0.h9l) uNv
      (by
        intro e
        cases e
        · exact C.jx4 0
        · exact C.jx3 2)
      (by
        intro e s
        cases e
        · exact C.c0f 0 s
        · exact C.c0e 2 s) bFC
  let D1 : dam C (fun e => if e then 2 else 0) alpha A :=
    ⟨c0n, E1, uNw, lgw⟩
  have a6D : frontier U = beta '' Icc 0 B ∪ (base '' Icc 0 D ∪ alpha '' Icc 0 A) := by
    rw [cW]
    ac_rfl
  have cAb : ∀ t ∈ Ioo 0 B,
      beta t ∉ base '' Icc 0 D ∪ alpha '' Icc 0 A := by
    rintro t ht (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact ht.1.ne' (aO8 s hs t (Ioo_subset_Icc_self ht) he).2
    · exact ht.2.ne (ao6 s hs t (Ioo_subset_Icc_self ht) he).2
  have uNx : Disjoint (beta '' Icc 0 B) (C.carrier 0 ∪ (D0.bands ∪ D1.bands)) := by
    apply disjoint_left.mpr
    intro p hp hZ
    rcases hZ with h | (h | h)
    · exact disjoint_left.mp hcap.1 h hp
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (h0K i) hi (Or.inr hp)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (h1K i) hi (Or.inr hp)
  have b5G (e : Bool) : C.carrier (if e then 2 else 1) ∩ frontier U ⊆
      (fun s => beta (if e then B - s else s)) '' Icc 0 (C.radius (if e then 2 else 1)) ∪
        (base '' Icc 0 D ∪ alpha '' Icc 0 A) := by
    intro p hp
    cases e
    · rcases (C.b5F 1).subset hp with h | h
      · obtain ⟨s, hs, rfl⟩ := h
        exact Or.inr (Or.inl ⟨D - s,
          ⟨by linarith only [hs.2, h1D], by linarith only [hs.1]⟩, rfl⟩)
      · exact Or.inl h
    · rcases (C.b5F 2).subset hp with h | h
      · obtain ⟨s, hs, rfl⟩ := h
        exact Or.inr (Or.inr ⟨A - s,
          ⟨by linarith only [hs.2, h2A], by linarith only [hs.1]⟩, rfl⟩)
      · exact Or.inl h
  obtain ⟨uNy, E2, h2Z, _, uNz, uNA⟩ :=
    lgu C (fun e => if e then 2 else 1)
      (by decide) (fun _ => true) hb hbi bi5
      ((isCompact_Icc.image hc.continuous).union (isCompact_Icc.image ha.continuous))
      cAb hU hV hUV a6D hfV
      ((C.compact 0).isClosed.union (D0.h9l.union D1.h9l)) uNx
      (by
        intro e
        cases e
        · exact C.jx4 1
        · exact C.jx4 2)
      (by
        intro e s
        cases e
        · exact C.c0f 1 s
        · exact C.c0f 2 s) b5G
  let D2 : dam C (fun e => if e then 2 else 1) beta B :=
    ⟨uNy, E2, uNz, uNA⟩
  refine ⟨{
    bWN := D0
    a7B := D1
    a7C := D2
    lgy := ?_
    lgz := ?_
    lgA := ?_
    oHF := ?_
    oHG := ?_
    oHH := ?_ }⟩
  · apply disjoint_left.mpr
    intro p hp hpc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact disjoint_left.mp (h0Z i) hi hpc
  · apply disjoint_left.mpr
    intro p hp hpc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact disjoint_left.mp (h1Z i) hi (Or.inl hpc)
  · apply disjoint_left.mpr
    intro p hp hpc
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact disjoint_left.mp (h2Z i) hi (Or.inl hpc)
  · apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    exact disjoint_left.mp (h1Z i) hi (Or.inr hp)
  · apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    exact disjoint_left.mp (h2Z i) hi (Or.inr (Or.inl hp))
  · apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    exact disjoint_left.mp (h2Z i) hi (Or.inr (Or.inr hp))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
variable {M : Type u} [Qa M]
  [Qd (Qc ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qg M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
namespace cJb
variable {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {delta epsilon D R : ℝ}
  {G : a9e K S delta D R} (H : cJb G epsilon)
theorem gCO
    (hpos : ∀ x : M, 0 < (K.flow.connection 0).aF x) {A : ℝ}
    (hbound : ∀ x ∈ H.carrier, (K.flow.connection 0).aF x ≤ A) :
    0 < aem (K.flow.metric 0) (K.flow.connection 0) H.carrier ∧
      aem (K.flow.metric 0) (K.flow.connection 0) H.carrier ≤ A := by
  have hbounded : BddAbove (range (fun x : H.carrier =>
      (K.flow.connection 0).aF x)) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hbound x x.property
  have hcenter : G.b9.adU.center ∈ H.carrier := Or.inr
    (G.jKi H.source H.eSc
      (neg_neg_of_pos (inv_pos.mpr H.source.epsilon_pos)) H.fSF
      G.b9.adU.aay)
  refine ⟨(hpos G.b9.adU.center).trans_le
    (le_csSup hbounded ⟨⟨G.b9.adU.center, hcenter⟩, rfl⟩), ?_⟩
  apply csSup_le (s := range (fun x : H.carrier => (K.flow.connection 0).aF x))
    ⟨_, ⟨⟨G.b9.adU.center, hcenter⟩, rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  exact hbound x x.property
theorem v72
    (hpos : ∀ x : M, 0 < (K.flow.connection 0).aF x) :
    0 < aem (K.flow.metric 0) (K.flow.connection 0) H.carrier ∧
      aem (K.flow.metric 0) (K.flow.connection 0) H.carrier ≤
        aem (K.flow.metric 0) (K.flow.connection 0)
          (G.inside ∪ G.b9.adU.carrier) := by
  have hb : BddAbove (range (fun x : (G.inside ∪ G.b9.adU.carrier : Set M) =>
      (K.flow.connection 0).aF x)) := by
    apply ((G.pa6.image
      (K.flow.connection 0).ayr).bddAbove).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, subset_closure x.property, rfl⟩
  exact H.gCO hpos (fun x hx => le_csSup hb ⟨⟨x, H.c1g hx⟩, rfl⟩)
end cJb
structure pa8 {K : oz 3 M}
    {S : RiemannianMetric.aHG (K.flow.metric 0)} {delta epsilon D R : ℝ}
    {G : a9e K S delta D R} (H : cJb G epsilon) (C : ℝ) : Prop where
  ahx : ∀ x ∈ H.carrier, 0 < (K.flow.connection 0).aF x
  aPT : aog (K.flow.metric 0) H.carrier <
    ENNReal.ofReal (C * aem (K.flow.metric 0) (K.flow.connection 0)
      H.carrier ^ (-1 / 2 : ℝ))
  aKj : ∃ B : ℝ, B < C ∧ ∀ x ∈ H.carrier, ∀ y ∈ H.carrier,
    (K.flow.connection 0).aF y ≤ B * (K.flow.connection 0).aF x
  aUB : m7 (K.flow.metric 0) H.carrier <
    ENNReal.ofReal C * ENNReal.ofReal
      (aem (K.flow.metric 0) (K.flow.connection 0) H.carrier ^ (-3 / 2 : ℝ))
  gCP : ∃ (radius : M → ℝ) (kappa : ℝ), C⁻¹ < kappa ∧
    ∀ p ∈ G.inside, 0 < radius p ∧
      aem (K.flow.metric 0) (K.flow.connection 0)
        ((K.flow.metric 0).ball p (radius p)) = (radius p)⁻¹ ^ 2 ∧
      closure ((K.flow.metric 0).ball p (radius p)) ⊆ H.carrier ∧
      Qe (closure ((K.flow.metric 0).ball p (radius p))) ∧
      ENNReal.ofReal (kappa * radius p ^ 3) ≤
        m7 (K.flow.metric 0) ((K.flow.metric 0).ball p (radius p))
  aND : ∃ B : ℝ, B < C ∧ ∀ x ∈ H.carrier,
    aje (K.flow.metric 0) (K.flow.connection 0) x ≤
      B * (K.flow.connection 0).aF x ^ (3 / 2 : ℝ)
  aUC : ∃ B : ℝ, B < C ∧ ∀ x ∈ H.carrier,
    |(K.flow.connection 0).laplacian (K.flow.connection 0).aF x +
      2 * (K.flow.connection 0).z6 x| ≤
      B * (K.flow.connection 0).aF x ^ 2
theorem v73
    (P : a6Q.{u}) :
    ∃ l8 C kappa : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      0 < C ∧ 0 < kappa ∧ C⁻¹ < kappa ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qg M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {delta epsilon D R : ℝ} {G : a9e K S delta D R}
        (H : cJb G epsilon),
        ¬ Qe (univ : Set M) → epsilon ≤ l8 →
        ∃ radius : M → ℝ, ∀ p ∈ G.inside, 0 < radius p ∧
          aem (K.flow.metric 0) (K.flow.connection 0)
            ((K.flow.metric 0).ball p (radius p)) = (radius p)⁻¹ ^ 2 ∧
          closure ((K.flow.metric 0).ball p (radius p)) ⊆ H.carrier ∧
          Qe (closure ((K.flow.metric 0).ball p (radius p))) ∧
          ENNReal.ofReal (kappa * radius p ^ 3) ≤
            m7 (K.flow.metric 0) ((K.flow.metric 0).ball p (radius p)) := by
  obtain ⟨l8, aIk, cQ, ahJ⟩ := paW.{u}
  obtain ⟨C, kappa, hC, aaS, hstrict, z9⟩ := paV P
  refine ⟨l8, C, kappa, aIk, cQ, hC, aaS, hstrict, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S delta epsilon D R G H amp hepsilon
  have hscalar (x : M) : 0 < (K.flow.connection 0).aF x := by
    obtain ⟨N⟩ := P.normalization M K x 0 le_rfl
    exact N.baS ▸ N.iO
  let radius := bF4 (K.flow.metric 0) (K.flow.connection 0)
    (K.complete 0 le_rfl) hscalar
  have hspec := c10 (K.flow.metric 0) (K.flow.connection 0)
    (K.complete 0 le_rfl) hscalar
  refine ⟨radius, ?_⟩
  intro p hp
  have afW : frontier G.inside = H.boundary.lK :=
    G.dDi.trans (H.aa4.trans H.eSc).symm
  obtain ⟨hsubset, hcompact⟩ := ahJ (K.flow.metric 0) (K.flow.connection 0)
    (K.complete 0 le_rfl) H.boundary (H.lC6.trans_le hepsilon)
    G.inside G.cl3 afW p hp (radius p) (hspec p).1 (hspec p).2
  exact ⟨(hspec p).1, (hspec p).2,
    hsubset.trans (union_subset (fun _ hx => Or.inl hx) H.aoY), hcompact,
    z9 K amp 0 le_rfl p (radius p) (hspec p).1 (hspec p).2⟩
theorem v74
    (P : a6Q.{u}) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qg M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {delta epsilon D : ℝ} {G : a9e K S delta D R}
        (H : cJb G epsilon), ¬ Qe (univ : Set M) →
        aog (K.flow.metric 0) H.carrier <
          ENNReal.ofReal (C * aem (K.flow.metric 0) (K.flow.connection 0)
            H.carrier ^ (-1 / 2 : ℝ)) := by
  obtain ⟨A, hA, hscalar⟩ := jKh P (show 0 < 2 * R by positivity)
  have agt : 0 < A := zero_lt_one.trans hA
  refine ⟨(9 * R) * A ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S delta epsilon D G H amp
  have hpos (x : M) : 0 < (K.flow.connection 0).aF x := by
    obtain ⟨N⟩ := P.normalization M K x 0 le_rfl
    exact N.baS ▸ N.iO
  obtain ⟨agR, c11⟩ := H.gCO hpos (fun x hx =>
    (hscalar K S.center amp x (G.c1g_ball (H.c1g hx))).2.le)
  have aoK := Real.rpow_le_rpow_of_nonpos agR c11
    (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
  have hcancel : A ^ (1 / 2 : ℝ) *
      (A * (K.flow.connection 0).aF S.center) ^ (-1 / 2 : ℝ) =
        (K.flow.connection 0).aF S.center ^ (-1 / 2 : ℝ) := by
    rw [Real.mul_rpow agt.le (hpos S.center).le, ← mul_assoc, ← Real.rpow_add agt]
    norm_num
  have hm := mul_le_mul_of_nonneg_left aoK (Real.rpow_pos_of_pos agt (1 / 2 : ℝ)).le
  rw [hcancel] at hm
  apply (G.v75 H.source H.pa9 H.pba
    H.eSc (neg_neg_of_pos (inv_pos.mpr H.source.epsilon_pos))
    H.fSF).trans_le
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_assoc, a5L] using
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 9 * R by positivity)
theorem pbd
    (P : a6Q.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qg M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {delta epsilon D : ℝ} {G : a9e K S delta D R}
        (H : cJb G epsilon),
        ¬ Qe (univ : Set M) → epsilon ≤ l8 → pa8 H C := by
  obtain ⟨l8, imZ, kappa, aIk, cQ, bqH, _, hstrict, ahJ⟩ :=
    v73 P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro R hR
  obtain ⟨im0, v7W, hdiam⟩ :=
    v74 P (zero_lt_one.trans hR)
  obtain ⟨im1, lre, hratio⟩ := pa3 P (zero_lt_one.trans hR)
  obtain ⟨im2, v7Y, hvol⟩ := pa4 P hR
  obtain ⟨Cderiv, d7v, hderiv⟩ := pa1 P
  let C := imZ + im0 + im1 + im2 + Cderiv
  have hC : 0 < C := by dsimp [C]; positivity
  have lC0 : imZ ≤ C := by dsimp [C]; linarith
  have fSC : im0 ≤ C := by dsimp [C]; linarith
  have lC1 : im1 ≤ C := by dsimp [C]; linarith
  have fSD : im2 ≤ C := by dsimp [C]; linarith
  have im3 : Cderiv ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S delta epsilon D G H amp hepsilon
  obtain ⟨B, _, hB, aKL⟩ := hderiv K
  obtain ⟨lC2, lC3, d5D⟩ := hratio K S G amp
  obtain ⟨radius, aao⟩ := ahJ K S H amp hepsilon
  have hpos := fun x => (aKL x).1
  obtain ⟨hsup, v76⟩ := H.v72 hpos
  have z9 : m7 (K.flow.metric 0) H.carrier <
      ENNReal.ofReal C * ENNReal.ofReal
        (aem (K.flow.metric 0) (K.flow.connection 0)
          H.carrier ^ (-3 / 2 : ℝ)) := by
    apply ((MeasureTheory.measure_mono H.c1g).trans_lt
      (hvol K S G amp)).trans_le
    apply mul_le_mul
    · exact ENNReal.ofReal_le_ofReal fSD
    · exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hsup v76 (by norm_num))
    · exact zero_le
    · exact zero_le
  exact {
    ahx := fun x _ => hpos x
    aPT := (hdiam K S H amp).trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right fSC (Real.rpow_nonneg hsup.le _)))
    aKj := ⟨lC2, lC3.trans_le lC1,
      fun x hx y hy => d5D x (H.c1g hx) y (H.c1g hy)⟩
    aUB := z9
    gCP := ⟨radius, kappa, (inv_anti₀ bqH lC0).trans_lt hstrict, aao⟩
    aND := ⟨B, hB.trans_le im3, fun x _ => (aKL x).2.1⟩
    aUC := ⟨B, hB.trans_le im3, fun x _ => (aKL x).2.2⟩ }
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aFB.Positive.cJb
variable {M : Type u} [Qa M]
  [Qd (Qc ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qg M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {delta D R epsilon : ℝ}
  {G : a9e K S delta D R} (H : cJb G epsilon)
theorem al8 :
    closure G.inside = H.carrier \ H.a5K.carrier := by
  rw [H.im8]
  exact (G.v7J H.source H.eSc H.gCR
    H.fSF).symm
theorem a87 :
    H.source.lK = H.carrier ∩ frontier H.a5K.carrier := by
  rw [H.im8]
  exact (G.v7K H.source H.eSc
    H.gCR H.fSF H.jKm).symm
theorem v8e : H.source.lK ⊆ H.carrier := by
  rw [H.a87]
  exact inter_subset_left
theorem aFw : frontier (closure G.inside) = H.source.lK :=
  G.bJb.trans H.eSc.symm
theorem bdR {x : M} (hx : x ∈ H.source.lK) :
    ∃ U : Set M, ∃ f : M → ℝ,
      IsOpen U ∧ x ∈ U ∧ U ⊆ H.carrier ∧
        (∀ y ∈ U, y ∈ closure G.inside ↔ f y ≤ 0) ∧ f x = 0 ∧
        Qm (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
        ∃ d : Ql (𝓡 3) x, d ≠ 0 ∧ mvfderiv (𝓡 3) f x d ≠ 0 :=
  G.v7L H.source H.gCR H.fSF hx
theorem v8j :
    H.a5K.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) =
      H.source.region 0 (H.a * epsilon⁻¹ / 2) := by
  have ha : 0 < H.a := by linarith [H.im7.1]
  have jg : 0 < H.a * epsilon⁻¹ := mul_pos ha (inv_pos.mpr H.epsilon_pos)
  ext x
  change (x ∈ H.a5K.carrier ∧
      -epsilon⁻¹ < (H.a5K.dD x).2 ∧
      (H.a5K.dD x).2 < -epsilon⁻¹ / 2) ↔
    (x ∈ H.source.carrier ∧ 0 < (H.source.dD x).2 ∧
      (H.source.dD x).2 < H.a * epsilon⁻¹ / 2)
  rw [H.im8, H.pbn]
  dsimp only [Function.comp_apply, bF2.dDk]
  constructor
  · rintro ⟨⟨hx, hlo, _⟩, _, hhi⟩
    refine ⟨hx, hlo, ?_⟩
    have h := (div_lt_iff₀ ha).mp hhi
    nlinarith
  · rintro ⟨hx, hlo, hhi⟩
    refine ⟨⟨hx, hlo, ?_⟩, ?_, ?_⟩
    · nlinarith
    · apply (lt_div_iff₀ ha).mpr
      nlinarith
    · apply (div_lt_iff₀ ha).mpr
      nlinarith
theorem aUy : H.source.lK ⊆
    closure (H.a5K.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
  rw [H.v8j]
  have ha : 0 < H.a := by linarith [H.im7.1]
  have ht : 0 < H.a * epsilon⁻¹ / 2 :=
    div_pos (mul_pos ha (inv_pos.mpr H.epsilon_pos)) (by norm_num)
  intro x hx
  obtain ⟨hxN, hzero⟩ := (H.source.aDr x).mp hx
  apply (H.source.paO ht hxN).mpr
  rw [hzero]
  exact ⟨le_rfl, ht.le⟩
end PoincareMT.aFB.Positive.cJb
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal BigOperators
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
structure lqU
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) where
  voH :
    ((T k).list.nodes.head (T k).list.nonempty).1 = (H.segment k).lower
  terminal :
    MapsTo (H.segment k).path
      (Icc ((T k).list.nodes.getLast (T k).list.nonempty).1
        (H.segment k).upper)
      ((T k).list.nodes.getLast (T k).list.nonempty).2.carrier
  voI :
    MapsTo (H.segment k).path (Icc (H.segment k).lower (H.segment k).upper)
      {x | ∃ p ∈ (T k).list.nodes, x ∈ p.2.carrier}
  step : ∀ {i : ℤ}, i ∈ (T k).list.active → i + 1 ∈ (T k).list.active →
    ∃ P ∈ (H.segment k).cover.vP,
      b1s ((T k).list.node i).2 P
        ((T k).list.node (i + 1)).2 (γ := (H.segment k).path)
          ((T k).list.node i).1 ((T k).list.node (i + 1)).1 ∧
      d8v ((T k).list.node i).2 ((T k).list.node (i + 1)).2 epsilon
  voJ : ∀ (n : ℕ), n < (T k).list.nodes.length →
    ENNReal.ofReal (∑ i ∈ Finset.range n,
      (0.99 : ℝ) * H.baG T k (i : ℤ) * epsilon⁻¹) ≤
      (H.aBk k).pathELength (H.segment k).path
        (H.segment k).lower ((T k).list.node (n : ℤ)).1
  voK :
    ∑ i ∈ Finset.range ((T k).list.nodes.length - 1),
        H.baG T k (i : ℤ) <
      epsilon * (A + 2 * bhq epsilon C) / (0.99 : ℝ)
  eP7 : ∀ (i : ℤ), i ∈ (T k).chain.shape.active →
    ∀ x : ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier,
      x ∈ ((T k).chain.b9 i).carrier →
      ∃ v ∈ Icc (0 : ℝ) 1,
        (H.segment k).path v ∈ ((T k).chain.b9 i).carrier ∧
        (((T k).chain.b9 i).dD
          ((H.segment k).path v)).2 =
          (((T k).chain.b9 i).dD x).2 ∧
        ∃ c ∈ Ioo (0 : ℝ) 1, ∃ d ∈ Ioo (0 : ℝ) 1,
          v ∈ Icc c d ∧
          MapsTo (H.segment k).path (Icc c d)
            ((T k).chain.b9 i).carrier ∧
          MapsTo (H.segment k).path
            (Icc (min v ((T k).list.node i).1)
              (max v ((T k).list.node i).1))
            ((T k).chain.b9 i).carrier ∧
          adk ((E (k + H.shift)).flow.metric
              (E (k + H.shift)).time)
              ((T k).chain.b9 i).carrier x
              ((H.segment k).path v) ≤
            ENNReal.ofReal (((T k).chain.b9 i).scale *
              Real.sqrt (1 + epsilon) * Real.sqrt 2 * (Real.pi + 1))
theorem oUx :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ k, Nonempty (lqU H T k) := by
  obtain ⟨l8, hpos, cQ, dRF⟩ :=
    voL.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T cQ k
  refine ⟨{
    voH := (T k).list.jC5
    terminal := (T k).list.terminal
    voI := (T k).list.covers
    step := ?_
    voJ := ?_
    voK := H.oTN T k
    eP7 := ?_ }⟩
  · intro i hi hnext
    exact (T k).list.ePV hi hnext
  · intro n hn
    exact H.oTM T k n hn
  · intro i hi x hx
    exact dRF (H.segment k) (H.aez k) cQ (T k) i hi x hx
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem jC6
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ T : aqf S, ∀ x ∈ (T.aeb : Set _),
          ∃ J : zS E.flow E.time epsilon, J.center = x := by
  obtain ⟨d8t, hKpos, cHm, hcap⟩ := vjN P
  obtain ⟨bg9, hCpos, _, hcompact⟩ := jC7 P
  obtain ⟨aLY, aja, _, wD⟩ := etF.{u}
  let l8 := min d8t (min bg9 aLY)
  refine ⟨l8, lt_min hKpos (lt_min hCpos aja),
    (min_le_left _ _).trans cHm, ?_⟩
  intro epsilon C A D₀ D E S hQ cQ T x hxT
  have hεK : epsilon ≤ d8t := cQ.trans (min_le_left _ _)
  have hεC : epsilon ≤ bg9 :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεR : epsilon ≤ aLY :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
  let B := max C 2
  have hB : 2 ≤ B := le_max_right C 2
  have am1 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hC : 0 < C := by
    rw [← S.aGk.lpE]
    exact S.aGk.cover.axN
  have hstart : E.flow.scalar ⟨E.time, S.path 0⟩ ≤ 8 * (B * Q) := by
    simpa only [mul_assoc] using S.aGk.ctV
  have j6 : 32 * (max C 2) ^ 2 * (B * Q) <
      E.flow.scalar ⟨E.time, S.path 1⟩ := by
    calc
      _ = 32 * (max C 2) ^ 3 * Q := by dsimp only [B]; ring
      _ < _ := S.aGk.fOS
  obtain ⟨xO, aeV⟩ := hcompact E.flow E.time epsilon C (B * Q)
    hεC hC (mul_pos am1 hQ) S.path 0 1 zero_le_one S.byp.continuousOn
    hstart j6
  have hT : IsPreconnected T.iG.carrier :=
    isPreconnected_iff_preconnectedSpace.mpr T.preconnected
  have jC8 : S.path S.lower ∈ (T.aeb : Set _) :=
    T.cmc (left_mem_Icc.mpr S.lower_lt_upper.le)
  have oTS : S.path S.lower ∈ S.path '' Icc (0 : ℝ) 1 :=
    mem_image_of_mem S.path
      ⟨S.cRH.le, (S.lower_lt_upper.trans S.cRI).le⟩
  have hscalar := ((wD E S hQ hεR).2.2 x
    (T.fOR hxT)).1
  have ae8 : Nonempty
      (aRg (F := E.flow) E.time x epsilon C) := by
    apply E.canonical
    have b9g : 1 ≤ B ^ 2 := by nlinarith only [hB]
    have h := mul_le_mul_of_nonneg_right b9g hQ.le
    change 4 * Q ≤ E.flow.scalar ⟨E.time, x⟩
    nlinarith only [hscalar, h, hQ]
  obtain ⟨ae8⟩ := ae8
  cases ae8 with
  | b9 J hJ => exact ⟨J, hJ⟩
  | cap K hepsilon hKC _hconnection hxK =>
    exfalso
    have bty : x ∈ K.vQ := by
      rw [K.ar6] at hxK
      exact interior_subset hxK
    exact disjoint_left.mp (hcap E S hQ hεK T K hepsilon hKC) bty hxT
  | component K hxK =>
    exfalso
    have hsub : (T.aeb : Set _) ⊆ K.carrier := by
      rw [K.arX] at hxK ⊢
      rw [connectedComponent_eq hxK]
      exact hT.subset_connectedComponent hxT
    exact disjoint_left.mp (xO K) oTS (hsub jC8)
  | round K hxK =>
    exfalso
    have hsub : (T.aeb : Set _) ⊆ K.carrier := by
      rw [K.arX] at hxK ⊢
      rw [connectedComponent_eq hxK]
      exact hT.subset_connectedComponent hxT
    exact disjoint_left.mp (aeV K) oTS (hsub jC8)
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
namespace aqf
variable {epsilon C A D₀ D : ℝ}
  {E : amR.{u} epsilon C A D₀ D}
  {S : a70 E}
theorem dnR (T : aqf S) :
    T.list.node 0 = T.list.nodes.head T.list.nonempty ∧
      (T.list.node 0).1 = S.lower ∧
      (T.list.node 0).2.center = S.path S.lower := by
  have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
  have hzero : (0 : ℤ) ∈ T.list.active := by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega
  have hhead : T.list.node 0 = T.list.nodes.head T.list.nonempty := by
    rw [T.list.fhr hzero]
    simp only [Int.toNat_zero, List.getElem_zero_eq_head]
  have htime : (T.list.node 0).1 = S.lower := by
    rw [hhead]
    exact T.list.jC5
  refine ⟨hhead, htime, ?_⟩
  simpa only [htime] using (T.list.fhp hzero).symm
theorem ePY (T : aqf S) :
    T.iG.chain.shape = ae6.finite 0 (T.list.nodes.length - 1) ∧
      T.iG.chain.b9 = fun i => (T.list.node i).2 := by
  have hshape : T.iG.chain.shape = T.chain.shape :=
    congr_heq (congr_arg_heq
      (fun e : ℝ => fun B : aaz (E.flow.metric E.time) e => B.shape)
      T.aaX) T.oTQ
  have ach : T.iG.chain.b9 = T.chain.b9 :=
    congr_heq (congr_arg_heq
      (fun e : ℝ => fun B : aaz (E.flow.metric E.time) e => B.b9)
      T.aaX) T.oTQ
  refine ⟨hshape.trans T.fOP, ach.trans ?_⟩
  funext i
  rw [T.ePW, T.list.etE]
theorem d8u (T : aqf S) (hlen : 2 ≤ T.list.nodes.length) :
    T.iG.chain.b9 0 = (T.list.node 0).2 ∧
      T.iG.chain.b9 1 = (T.list.node 1).2 ∧
      IsLeast T.iG.chain.shape.active 0 ∧
      (1 : ℤ) ∈ T.iG.chain.shape.active ∧
      (T.list.node 0).2.center = S.path S.lower ∧
      (T.list.node 1).2.epsilon = T.iG.epsilon ∧
      (T.list.node 1).2.center ∈ closure ((T.list.node 0).2.region
        ((255 : ℝ) * T.iG.epsilon⁻¹ / 256) T.iG.epsilon⁻¹) ∧
      ((0.999 : ℝ) * (T.list.node 0).2.scale < (T.list.node 1).2.scale ∧
        (T.list.node 1).2.scale < (1.001 : ℝ) * (T.list.node 0).2.scale) ∧
      ∃ P ∈ S.cover.vP,
        b1s (T.list.node 0).2 P (T.list.node 1).2
          (γ := S.path) (T.list.node 0).1 (T.list.node 1).1 ∧
        d8v (T.list.node 0).2 (T.list.node 1).2 epsilon := by
  obtain ⟨hshape, ach⟩ := T.ePY
  have hzero : (0 : ℤ) ∈ T.list.active := by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega
  have hone : (1 : ℤ) ∈ T.list.active := by
    change 0 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega
  have asM : IsLeast T.iG.chain.shape.active 0 := by
    rw [hshape]
    refine ⟨hzero, ?_⟩
    intro i hi
    exact hi.1
  have lpK : (1 : ℤ) ∈ T.iG.chain.shape.active := by
    rw [hshape]
    exact hone
  obtain ⟨P, hP, H, J⟩ := T.list.ePV hzero hone
  have emG : (T.list.node 0).2.epsilon = T.iG.epsilon :=
    (T.list.cgy hzero).trans T.aaX.symm
  have a1J : (T.list.node 1).2.epsilon = T.iG.epsilon :=
    (T.list.cgy hone).trans T.aaX.symm
  refine ⟨congrFun ach 0, congrFun ach 1, asM, lpK,
    T.dnR.2.2, a1J, ?_, H.scale, P, hP, H, J⟩
  simpa only [emG, zero_add] using H.lpL
end aqf
namespace adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vkq (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) :
    H.baG T k 0 = (4 * max C 2)⁻¹ :=
  H.fhq k ((T k).list.node 0).2
    (T k).dnR.2.2
end adv
theorem vkr :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E)
        (T : ∀ k, aqf (H.segment k)), epsilon ≤ l8 →
          ∀ᶠ k in atTop, 2 ≤ (T k).list.nodes.length := by
  obtain ⟨aLY, aja, _, hratio⟩ :=
    iG.cIg.{u}
  refine ⟨min aLY (1 / 10000), lt_min aja (by norm_num),
    min_le_right _ _, ?_⟩
  intro epsilon C A E H T cQ
  filter_upwards [H.lpF.eventually
    (eventually_gt_atTop (32 * (max C 2) ^ 2))] with k hk
  by_contra hnot
  have mo : 0 < (T k).list.nodes.length :=
    List.length_pos_iff.mpr (T k).list.nonempty
  have uj : (T k).list.nodes.length = 1 := by omega
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp uj
  have hlast : (T k).list.nodes.getLast (T k).list.nonempty =
      (T k).list.node 0 := by
    rw [(T k).dnR.1]
    simp only [hp, List.getLast_singleton, List.head_cons]
  have vks := ((T k).list.vertex _
    (List.getLast_mem (T k).list.nonempty)).1.2
  have yP : (H.segment k).path (H.segment k).upper ∈
      ((T k).list.node 0).2.carrier := by
    have h := (T k).list.terminal (right_mem_Icc.mpr vks)
    simpa only [hlast] using h
  have hzero : (0 : ℤ) ∈ (T k).list.active := by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ ((T k).list.nodes.length : ℤ) - 1
    constructor <;> omega
  let N := ((T k).list.node 0).2
  have hε : N.epsilon ≤ aLY :=
    ((T k).list.cgy hzero).trans_le
      (cQ.trans (min_le_left _ _))
  have h := hratio ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    ((E (k + H.shift)).flow.connection (E (k + H.shift)).time) N hε
    ((H.segment k).path (H.segment k).upper) yP N.center
    (N.abQ N.aay)
  change (E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (H.segment k).path (H.segment k).upper⟩ ≤
    2 * (E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, N.center⟩ at h
  rw [(T k).dnR.2.2, (H.segment k).ctV] at h
  have hbound : (H.bCQ k).aF
      ((H.segment k).path (H.segment k).upper) ≤ 32 * (max C 2) ^ 2 := by
    rw [H.b57]
    apply (div_le_iff₀ (H.aez k)).mpr
    nlinarith only [h]
  exact (not_le_of_gt hk) hbound
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal BigOperators
universe u
namespace PoincareMT.nF
theorem aqf.etD
    {epsilon C A D₀ D : ℝ}
    {E : amR.{u} epsilon C A D₀ D}
    {S : a70 E} (T : aqf S) :
    (T.aeb : Set _) =
      ⋃ i ∈ Finset.range T.list.nodes.length, (T.list.node (i : ℤ)).2.carrier := by
  change T.iG.carrier = _
  rw [T.aCZ]
  change (⋃ i : {i // i ∈ T.chain.shape.active}, (T.chain.b9 i.1).carrier) = _
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i, hi⟩, hx⟩ := mem_iUnion.mp hx
    have hi' : i ∈ T.list.active := by
      simpa only [T.fOP, ae6.active, cgz.active] using hi
    have hid : (i.toNat : ℤ) = i := by have := hi'.1; omega
    refine mem_iUnion.mpr ⟨i.toNat, mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (T.list.toNat_lt_length hi'), ?_⟩⟩
    simpa only [T.ePW, T.list.etE, hid] using hx
  · intro hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := mem_iUnion.mp hx
    have hi' : i < T.list.nodes.length := Finset.mem_range.mp hi
    have aaD : (i : ℤ) ∈ T.chain.shape.active := by
      rw [T.fOP]
      change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
      omega
    refine mem_iUnion.mpr ⟨⟨(i : ℤ), aaD⟩, ?_⟩
    simpa only [T.ePW, T.list.etE] using hx
namespace adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vkm (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) :
    ∑ i ∈ Finset.range (T k).list.nodes.length, H.baG T k (i : ℤ) ^ 3 ≤
      ((4 * max C 2)⁻¹) ^ 2 *
        (epsilon * (A + 2 * bhq epsilon C) / (0.99 : ℝ)) +
          ((4 * max C 2)⁻¹) ^ 3 := by
  let m := (T k).list.nodes.length - 1
  let bIT : ℝ := (4 * max C 2)⁻¹
  have hlen : 0 < (T k).list.nodes.length := List.length_pos_iff.mpr (T k).list.nonempty
  have uj : (T k).list.nodes.length = m + 1 := by omega
  have aaD (i : ℕ) (hi : i < (T k).list.nodes.length) :
      (i : ℤ) ∈ (T k).list.active := by
    change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ ((T k).list.nodes.length : ℤ) - 1
    omega
  have hsum : (∑ i ∈ Finset.range m, H.baG T k (i : ℤ) ^ 3) ≤
      bIT ^ 2 * ∑ i ∈ Finset.range m, H.baG T k (i : ℤ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, bIT ^ 2 * H.baG T k (i : ℤ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hpos := (H.gyB T k (i : ℤ)).le
        have jg := H.oTL T k (aaD i (by
          have := Finset.mem_range.mp hi
          omega))
        have hsq := pow_le_pow_left₀ hpos jg 2
        calc
          _ = H.baG T k (i : ℤ) ^ 2 * H.baG T k (i : ℤ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hsq hpos
      _ = _ := (Finset.mul_sum _ _ _).symm
  have fO := hsum.trans (mul_le_mul_of_nonneg_left
    (H.oTN T k).le (sq_nonneg bIT))
  have hlast := pow_le_pow_left₀ (H.gyB T k (m : ℤ)).le
    (H.oTL T k (aaD m (by omega))) 3
  rw [uj, Finset.sum_range_succ]
  exact add_le_add fO hlast
end adv
theorem vkn :
    ∃ b55 : ℝ, 0 < b55 ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E)
        (T : ∀ k, aqf (H.segment k)) (k : ℕ),
        (H.aAj T k).e6 univ ≤
          ENNReal.ofReal (b55 * (((4 * max C 2)⁻¹) ^ 2 *
            (A + 2 * bhq epsilon C) / (0.99 : ℝ) +
              ((4 * max C 2)⁻¹) ^ 3 * epsilon⁻¹)) := by
  classical
  obtain ⟨b55, lpI, hvol⟩ := vhd.{u}
  refine ⟨b55, lpI, ?_⟩
  intro epsilon C A E H T k
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  let bIT : ℝ := (4 * max C 2)⁻¹
  let L : ℝ := A + 2 * bhq epsilon C
  have hQ : 0 < Q := H.aez k
  have oQ : 0 < epsilon := (H.segment k).byi ▸ (H.segment k).cover.epsilon_pos
  have xg : Real.rpow Q ((3 : ℝ) / 2) = Real.sqrt Q ^ (3 : ℕ) := by
    change Q ^ ((3 : ℝ) / 2) = Real.sqrt Q ^ (3 : ℕ)
    rw [Real.rpow_div_two_eq_sqrt _ hQ.le, Real.rpow_ofNat]
  have cak (i : ℕ) (hi : i ∈ Finset.range (T k).list.nodes.length) :
      (H.aBk k).e6 ((T k).list.node (i : ℤ)).2.carrier ≤
        ENNReal.ofReal (b55 * H.baG T k (i : ℤ) ^ 3 * epsilon⁻¹) := by
    let N := ((T k).list.node (i : ℤ)).2
    have aaD : (i : ℤ) ∈ (T k).list.active := by
      change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ ((T k).list.nodes.length : ℤ) - 1
      have := Finset.mem_range.mp hi
      omega
    have hN := hvol _ ((E (k + H.shift)).flow.metric (E (k + H.shift)).time) N
    rw [(T k).list.cgy aaD] at hN
    have hhom := vhy
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time) Q hQ N.carrier
    norm_num only [Nat.cast_ofNat] at hhom
    change (H.aBk k).e6 N.carrier = _ at hhom
    rw [hhom, xg]
    calc
      _ ≤ ENNReal.ofReal (Real.sqrt Q ^ (3 : ℕ)) *
          ENNReal.ofReal (b55 * N.scale ^ 3 * epsilon⁻¹) := mul_le_mul_right hN _
      _ = ENNReal.ofReal (b55 * H.baG T k (i : ℤ) ^ 3 * epsilon⁻¹) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) 3)]
        congr 1
        dsimp only [adv.baG, N, Q]
        ring
  have hnonneg (i : ℕ) : 0 ≤ b55 * H.baG T k (i : ℤ) ^ 3 * epsilon⁻¹ :=
    mul_nonneg (mul_nonneg lpI.le (pow_nonneg (H.gyB T k _).le _))
      (inv_pos.mpr oQ).le
  rw [adv.aAj, llT,
    (T k).etD]
  calc
    _ ≤ ∑ i ∈ Finset.range (T k).list.nodes.length,
        (H.aBk k).e6 ((T k).list.node (i : ℤ)).2.carrier :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range (T k).list.nodes.length,
        ENNReal.ofReal (b55 * H.baG T k (i : ℤ) ^ 3 * epsilon⁻¹) :=
      Finset.sum_le_sum cak
    _ = ENNReal.ofReal (b55 *
        (∑ i ∈ Finset.range (T k).list.nodes.length, H.baG T k (i : ℤ) ^ 3) *
          epsilon⁻¹) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)]
      congr 1
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (b55 *
        (bIT ^ 2 * (epsilon * L / (0.99 : ℝ)) + bIT ^ 3) * epsilon⁻¹) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (H.vkm T k) lpI.le)
        (inv_pos.mpr oQ).le)
    _ = _ := by
      change ENNReal.ofReal (b55 *
        (bIT ^ 2 * (epsilon * L / (0.99 : ℝ)) + bIT ^ 3) * epsilon⁻¹) =
          ENNReal.ofReal (b55 * (bIT ^ 2 * L / (0.99 : ℝ) + bIT ^ 3 * epsilon⁻¹))
      congr 1
      field_simp [oQ.ne']
theorem adv.vj9
    {epsilon C A : ℝ}
    {E : ∀ n : ℕ, amR.{u} epsilon C A
      ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E)
    (T : ∀ k, aqf (H.segment k)) :
    ∃ V : ℝ, 0 < V ∧ ∀ k, (H.aAj T k).e6 univ ≤ ENNReal.ofReal V := by
  obtain ⟨b55, _, h⟩ := vkn.{u}
  let V := b55 * (((4 * max C 2)⁻¹) ^ 2 *
    (A + 2 * bhq epsilon C) / (0.99 : ℝ) +
      ((4 * max C 2)⁻¹) ^ 3 * epsilon⁻¹)
  refine ⟨|V| + 1, by positivity, ?_⟩
  intro k
  exact (h H T k).trans (ENNReal.ofReal_le_ofReal
    ((le_abs_self V).trans (by linarith)))
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.je
theorem xx6
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p)
    (hno : ¬ Nonempty (bMu p (Classical.choice (N.induction p hp)))) :
    ∃ kappa : ℝ, 0 < kappa ∧
      ∃ (r : ℕ → ℝ) (F : ℕ → kW.{u}) (O : ∀ n, adG (F n))
        (t : ℕ → ℝ) (W : ∀ n, al9 (F n))
        (history : ∀ n, apc (W n))
        (ht : ∀ n, t n ∈ (history n).generalized.interval)
        (x : ∀ n, ((history n).generalized.slice (t n)).carrier),
      ∃ (al4 : ∀ n, 0 < ((F n).connection (t n)).aF
          ((history n).history.forward (t n) (ht n) (x n)))
        (alf : Tendsto (fun n => ((F n).connection (t n)).aF
          ((history n).history.forward (t n) (ht n) (x n))) atTop atTop),
      let V := aDa F W history t ht x al4 alf
      (∀ n, apF p (F n) (O n) ∧
        t n ∈ Ico (wO p.i) (O n).H ∧
        ai7 (F n) ∧
        apl (F n) (Ico 0 (t n)) (r n) ∧
        (r n)⁻¹ ^ 2 ≤ V.scale n ∧
        ¬ ajR (F n) (t n)
          ((history n).history.forward (t n) (ht n) (x n))
          (F n).parameters.epsilon (F n).parameters.C ∧
        cu2 (F n) (Icc (wO p.i - 1 / 128) (t n)) kappa
          (fun _ _ => True) ∧
        ∀ s ∈ abg (O n) ∩
          Ico (wO (p.i - 1)) (O n).H,
            (F n).parameters.delta s ≤ B.delta S.setup.n5 S.constants) ∧
      (∀ (sigma : ℕ → ℕ), StrictMono sigma → ∀ j : ℕ, ∀ᶠ k in atTop,
        ∀ (C : l5.{u}) {U : Set C.carrier}, IsOpen U →
        ∀ {a : ℝ} (ha : a ∈ Ico (-((j : ℝ) + 1)) 0),
        ∀ E : rJ (F (sigma k)) C (t (sigma k))
            (V.scale (sigma k)) (Icc a 0) U,
          (∀ s (hs : s ∈ Icc a 0), ∀ z ∈ U,
            ((F (sigma k)).connection (t (sigma k) + s / V.scale (sigma k))).aF
              (E.forward s hs z) ≤ ((j : ℝ) + 1) * V.scale (sigma k)) →
          let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
          let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
          let a9j := t (sigma k) + a / V.scale (sigma k)
          ∀ (aAm : a9j ∈ (F (sigma k)).lG),
          ∀ [Nonempty ((F (sigma k)).slice a9j).carrier],
          ∀ (i : Fin ((F (sigma k)).event a9j aAm).w6) (contact : C.carrier),
            contact ∈ U →
            E.forward a bottom contact ∈ (((F (sigma k)).event a9j aAm).caps i).carrier →
            (∀ z ∈ U, ((F (sigma k)).metric a9j).edist
              (E.forward a bottom contact) (E.forward a bottom z) ≤
                ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (V.scale (sigma k)))) →
            ∀ y ∈ U,
              ((F (sigma k)).connection (t (sigma k) + 0 / V.scale (sigma k))).aF
                (E.forward 0 zero y) = V.scale (sigma k) →
              ajR (F (sigma k)) (t (sigma k) + 0 / V.scale (sigma k))
                (E.forward 0 zero y) (F (sigma k)).parameters.epsilon
                (F (sigma k)).parameters.C) ∧
      ∃ (rho : ℕ → ℕ) (jD : StrictMono rho),
        let D := bJA V rho jD
        fmS D ∧
          ddw D (cTm D) ∧
          Nonempty (ab9 D
            (acV (cTm D))) := by
  classical
  let A : ℕ → ℝ := fun j => (j : ℝ) + 1
  have hA : ∀ j, 0 < A j := fun j => by dsimp [A]; positivity
  obtain ⟨kappa, aaS, tau, K, duration, gHr, ddv, sequence⟩ :=
    xqE P S B N p hp A hA hno
  obtain ⟨n0, r, delta, F, O, t, W, history, ht, x, al4, alf,
    _hrlim, a6o, z4, volume, ⟨alpha, aal, sources⟩, budget, b6Z⟩ :=
    sequence (fun _ => B.delta S.setup.n5 S.constants)
      (fun _ => B.avI _ _)
  let V := aDa F W history t ht x al4 alf
  have core (n : ℕ) :
      apF p (F n) (O n) ∧
      t n ∈ Ico (wO p.i) (O n).H ∧
      ai7 (F n) ∧
      apl (F n) (Ico 0 (t n)) (r n) ∧
      (r n)⁻¹ ^ 2 ≤ ((F n).connection (t n)).aF
        ((history n).history.forward (t n) (ht n) (x n)) ∧
      ¬ ajR (F n) (t n)
        ((history n).history.forward (t n) (ht n) (x n))
        (F n).parameters.epsilon (F n).parameters.C ∧
      cu2 (F n) (Icc (wO p.i - 1 / 128) (t n)) kappa
        (fun _ _ => True) ∧
      (∀ s ∈ abg (O n) ∩
        Ico (wO (p.i - 1)) (O n).H, (F n).parameters.delta s ≤ delta n) ∧
      delta n ≤ B.delta S.setup.n5 S.constants := by
    obtain ⟨_hrEq, _hwindow, _hrpos, _hrLast, _hdpos, hdc, _hdcut, _hobs,
      old, _hadm, b0E, _hpol, _hscale, hover, hbase, _hfirst, aya, hfloor,
      hbad, hvol⟩ := z4 n
    exact ⟨old, hbase, b0E, aya, hfloor, hbad, hvol, hover, hdc⟩
  choose old hBase awX axr ecj hbad z9 aGp hdelta using core
  obtain ⟨eck, ecl, gHw, gHx, pIx⟩ := volume
  have aV7 (a : ℝ) (_ha : 0 < a) : ∃ j, a ≤ A j := by
    obtain ⟨j, hj⟩ := exists_nat_ge a
    exact ⟨j, by dsimp [A]; linarith⟩
  obtain ⟨xi, hxi, K0, _hK0, ceiling, xx7⟩ :=
    xrx P S B p hp F O W history t r delta ht x
      old hBase awX axr ecj aGp a6o alf A tau K hA
      (fun j => (gHr j).1) (fun j => (gHr j).2.2.le)
      aV7 gHw gHx pIx alpha aal sources
  let nu := alpha ∘ xi
  have hnu : StrictMono nu := aal.comp hxi
  obtain ⟨aeY, aPB, xx8⟩ :=
    xqR F W history t ht x al4 alf
      duration (fun m => (ddv m).1) nu hnu K0 budget ceiling
  have hcompact : bT0 (bJA V nu hnu) :=
    xx7
  have hvol : ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal (v / (Real.sqrt (V.scale (nu k))) ^ 3) ≤
        m7 ((V.flow (nu k)).metric (V.base (nu k)).1)
          (V.aj2 (nu k) rho) :=
    ⟨eck, ecl, gHw, gHx, hnu.tendsto_atTop.eventually pIx⟩
  obtain ⟨lambda, aaY, hdec, controls, _hmaximal, convergence⟩ :=
    xqS P
      (bJA V nu hnu) aPB xx8 hcompact hvol
  refine ⟨kappa, aaS, r, F, O, t, W, history, ht, x, al4, alf,
    ?_, b6Z, nu ∘ lambda, hnu.comp aaY, hdec, controls, convergence⟩
  intro n
  refine ⟨old n, hBase n, awX n, axr n, ?_, hbad n, z9 n, ?_⟩
  · exact (ecj n).trans_eq ((history n).aBH (t n) (ht n) (x n))
  · intro s hs
    exact (aGp n s hs).trans (hdelta n)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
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
private local instance afhh : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afhi : Qd
    (Qc ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afhj : Qf (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
variable
  (hbad : ∀ k, ¬ ajR (F k) (zG k)
    ((history k).history.forward (zG k) (ajo k) (ajD k))
    (F k).parameters.epsilon (F k).parameters.C)
  (b6Z :
    let seq := aDa F W history zG ajo
      ajD al4 alf
    ∀ j : ℕ, ∀ᶠ k in atTop,
    ∀ (C : l5.{u}) {U : Set C.carrier}, IsOpen U →
    ∀ {a : ℝ} (ha : a ∈ Ico (-((j : ℝ) + 1)) 0),
    ∀ E : rJ (F (G.subsequence k)) C (zG (G.subsequence k))
        (seq.scale (G.subsequence k)) (Icc a 0) U,
      (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
        ((F (G.subsequence k)).connection
          (zG (G.subsequence k) + s / seq.scale (G.subsequence k))).aF
            (E.forward s hs x) ≤ ((j : ℝ) + 1) * seq.scale (G.subsequence k)) →
      let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
      let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
      let a9j := zG (G.subsequence k) + a / seq.scale (G.subsequence k)
      ∀ (aAm : a9j ∈ (F (G.subsequence k)).lG),
      ∀ [Nonempty ((F (G.subsequence k)).slice a9j).carrier],
      ∀ (i : Fin ((F (G.subsequence k)).event a9j aAm).w6) (contact : C.carrier),
        contact ∈ U →
        E.forward a bottom contact ∈
          (((F (G.subsequence k)).event a9j aAm).caps i).carrier →
        (∀ x ∈ U, ((F (G.subsequence k)).metric a9j).edist
          (E.forward a bottom contact) (E.forward a bottom x) ≤
            ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (seq.scale (G.subsequence k)))) →
        ∀ y ∈ U,
          ((F (G.subsequence k)).connection
            (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))).aF
              (E.forward 0 zero y) = seq.scale (G.subsequence k) →
          ajR (F (G.subsequence k))
            (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))
            (E.forward 0 zero y) (F (G.subsequence k)).parameters.epsilon
            (F (G.subsequence k)).parameters.C)
include hbad b6Z in
theorem xOC
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : ℕ → afC S.constants) (O : ∀ k, adG (F k))
    (hH : 0 < H) (hfinite : H ≠ ⊤)
    (awR : ∀ k, (F k).n5 = S.setup.n5)
    (aPY : ∀ k, (F k).aj5 = S.constants)
    (bli : ∀ k, (F k).parameters.epsilon = S.setup.epsilon ∧
      (F k).parameters.C = S.setup.C)
    (hBase : ∀ k, zG k ∈ Ico (wO (p k).i) (O k).H)
    (awX : ∀ k, ai7 (F k))
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (aGp : ∀ k, ∀ t ∈ abg (O k) ∩
        Ico (wO ((p k).i - 1)) (O k).H,
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    {B0 : ℝ} (yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0)
    (R : ℝ) (hR : 0 < R) :
    let U := (G.limit.flow.metric 0).ball G.limit.base R
    ∃ d L D : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ 1 ≤ L ∧ 0 < D ∧
      let c := -H.toReal + d / 4
      ∃ hc : c ∈ acV H, c < 0 ∧
      ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc c 0 ⊆ Icc (-G.exhaustion.time k) 0,
          U ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b ∈ Icc (c - 2 * d) c),
            ∃ E : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) ((V).scale (G.subsequence k))
                (Icc b 0) U,
              (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ U,
                  E.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
                  E.abL s hs' x v w =
                    (G.embedding k).abL s (hI hs) x v w) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
                ((F (G.subsequence k)).connection
                  (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).aF
                    (E.forward s hs x) ≤ 4 * L * (V).scale (G.subsequence k) ∧
                |((F (G.subsequence k)).connection
                  (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).iQ
                    (E.forward s hs x)| ≤ (13 * max (4 * L) 1) * (V).scale (G.subsequence k) ∧
                ((F (G.subsequence k)).connection
                  (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).agn
                    (E.forward s hs x) ≤ eta * (V).scale (G.subsequence k)) ∧
              (∀ contact ∈ U, ∀ x ∈ U,
                ((F (G.subsequence k)).metric
                  (zG (G.subsequence k) + b / (V).scale (G.subsequence k))).edist
                  (E.forward b ⟨le_rfl, hb.2.trans hc.1⟩ contact)
                  (E.forward b ⟨le_rfl, hb.2.trans hc.1⟩ x) ≤
                    ENNReal.ofReal (D / Real.sqrt ((V).scale (G.subsequence k)))) ∧
              b < -(H.toReal + d / 2) := by
  intro U
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  let : ConnectedSpace G.limit.carrier.carrier := G.limit.connectedSpace
  have hU : IsOpen U := M04.bcl (G.limit.flow.metric 0) G.limit.base R
  have ddI : G.limit.base ∈ U := by
    change (G.limit.flow.metric 0).edist G.limit.base G.limit.base < ENNReal.ofReal R
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hR
  obtain ⟨d, L, D, hd, aZL, hL, hD, hc, a9Y, search⟩ :=
    xNT F W history zG ajo
      ajD al4 alf G P S B p O hH hfinite awR aPY bli
      hBase awX nO aCi auz aGp yP R hR
  let c := -H.toReal + d / 4
  obtain ⟨j, hj⟩ := exists_nat_ge (max (H.toReal + 1) (max (4 * L) D))
  have hTj : H.toReal + 1 ≤ (j : ℝ) + 1 :=
    ((le_max_left _ _).trans hj).trans (le_add_of_nonneg_right zero_le_one)
  have hLj : 4 * L ≤ (j : ℝ) + 1 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hj).trans
      (le_add_of_nonneg_right zero_le_one)
  have hDj : D ≤ (j : ℝ) + 1 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hj).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨d, L, D, hd, aZL, hL, hD, hc, a9Y, ?_⟩
  intro eta jh
  filter_upwards [search eta jh, b6Z j] with k hk xOD
  obtain ⟨hI, oD, b, hb, E, hmap, d7, hbounds, azo, hstop⟩ := hk
  refine ⟨hI, oD, b, hb, E, hmap, d7, hbounds, azo, ?_⟩
  rcases hstop with atN | ⟨_hbcap, aAm, hcap⟩
  · linarith only [atN]
  exfalso
  have hQ : 0 < (V).scale (G.subsequence k) := E.iO
  have ha : b ∈ Ico (-((j : ℝ) + 1)) 0 := by
    refine ⟨?_, hb.2.trans_lt a9Y⟩
    have hlo : -H.toReal + d / 4 - 2 * d ≤ b := hb.1
    linarith only [hlo, aZL, hTj]
  let bottom : b ∈ Icc b 0 := ⟨le_rfl, ha.2.le⟩
  let zero : (0 : ℝ) ∈ Icc b 0 := ⟨ha.2.le, le_rfl⟩
  let gIF : (0 : ℝ) ∈ Icc c 0 := ⟨a9Y.le, le_rfl⟩
  let : Nonempty ((F (G.subsequence k)).slice
      (zG (G.subsequence k) + b / (V).scale (G.subsequence k))).carrier :=
    ⟨E.forward b bottom G.limit.base⟩
  obtain ⟨i, z, bIw, bCD⟩ := hcap
  obtain ⟨contact, kS, rfl⟩ := bIw
  have hpoint : (⟨zG (G.subsequence k) + 0 / (V).scale (G.subsequence k),
      E.forward 0 zero G.limit.base⟩ : Σ t, ((F (G.subsequence k)).slice t).carrier) =
      ⟨zG (G.subsequence k), (history (G.subsequence k)).history.forward
        (zG (G.subsequence k)) (ajo (G.subsequence k))
        (ajD (G.subsequence k))⟩ := by
    have hp := gIG (G.embedding k)
      (G.exhaustion.ak0 k) (history (G.subsequence k)).history
      0 (hI gIF) (bei G k 0 (hI gIF))
      G.limit.base ((V).base (G.subsequence k)) (ajo (G.subsequence k))
      (G.ay7 k (hI gIF))
    change (⟨zG (G.subsequence k) + 0 / (V).scale (G.subsequence k),
      (history (G.subsequence k)).history.forward
        (zG (G.subsequence k) + 0 / (V).scale (G.subsequence k))
        (bei G k 0 (hI gIF))
        ((G.embedding k).forward 0 (hI gIF) G.limit.base)⟩ :
      Σ t, ((F (G.subsequence k)).slice t).carrier) = _ at hp
    rw [← hmap 0 gIF zero G.limit.base ddI] at hp
    exact hp
  have hscalar : ((F (G.subsequence k)).connection
      (zG (G.subsequence k) + 0 / (V).scale (G.subsequence k))).aF
        (E.forward 0 zero G.limit.base) = (V).scale (G.subsequence k) :=
    (congrArg (fun w : Σ t, ((F (G.subsequence k)).slice t).carrier =>
      ((F (G.subsequence k)).connection w.1).aF w.2) hpoint).trans
        ((history (G.subsequence k)).aBH
          (zG (G.subsequence k)) (ajo (G.subsequence k))
          (ajD (G.subsequence k)))
  have adh := xOD G.limit.rS hU ha E
    (fun s hs x hx => (hbounds s hs x hx).1.trans
      (mul_le_mul_of_nonneg_right hLj hQ.le)) aAm i contact kS bCD
    (fun x hx => (azo contact kS x hx).trans
      (ENNReal.ofReal_mono (div_le_div_of_nonneg_right hDj (Real.sqrt_nonneg _))))
    G.limit.base ddI hscalar
  have l2c := (congrArg
    (fun w : Σ t, ((F (G.subsequence k)).slice t).carrier =>
      ajR (F (G.subsequence k)) w.1 w.2
        (F (G.subsequence k)).parameters.epsilon (F (G.subsequence k)).parameters.C)
    hpoint).mp adh
  exact hbad (G.subsequence k) l2c
include hbad b6Z in
theorem xOE
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : ℕ → afC S.constants) (O : ∀ k, adG (F k))
    (hH : 0 < H) (hfinite : H ≠ ⊤)
    (awR : ∀ k, (F k).n5 = S.setup.n5)
    (aPY : ∀ k, (F k).aj5 = S.constants)
    (bli : ∀ k, (F k).parameters.epsilon = S.setup.epsilon ∧
      (F k).parameters.C = S.setup.C)
    (hBase : ∀ k, zG k ∈ Ico (wO (p k).i) (O k).H)
    (awX : ∀ k, ai7 (F k))
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (aGp : ∀ k, ∀ t ∈ abg (O k) ∩
        Ico (wO ((p k).i - 1)) (O k).H,
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    {B0 : ℝ} (yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0)
    (j : ℕ) :
    ∃ d L D : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ 1 ≤ L ∧ 0 < D ∧
      let c := -H.toReal + d / 4
      ∃ hc : c ∈ acV H, c < 0 ∧
      ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc c 0 ⊆ Icc (-G.exhaustion.time k) 0,
          G.exhaustion.space j ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b ∈ Icc (c - 2 * d) c),
            ∃ E : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) ((V).scale (G.subsequence k))
                (Icc b 0) (G.exhaustion.space j),
              (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ G.exhaustion.space j,
                  E.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ G.exhaustion.space j, ∀ v w : TangentSpace (𝓡 3) x,
                  E.abL s hs' x v w =
                    (G.embedding k).abL s (hI hs) x v w) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
                ((F (G.subsequence k)).connection
                  (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).aF
                    (E.forward s hs x) ≤ 4 * L * (V).scale (G.subsequence k) ∧
                |((F (G.subsequence k)).connection
                  (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).iQ
                    (E.forward s hs x)| ≤ (13 * max (4 * L) 1) * (V).scale (G.subsequence k) ∧
                ((F (G.subsequence k)).connection
                  (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).agn
                    (E.forward s hs x) ≤ eta * (V).scale (G.subsequence k)) ∧
              (∀ contact ∈ G.exhaustion.space j, ∀ x ∈ G.exhaustion.space j,
                ((F (G.subsequence k)).metric
                  (zG (G.subsequence k) + b / (V).scale (G.subsequence k))).edist
                  (E.forward b ⟨le_rfl, hb.2.trans hc.1⟩ contact)
                  (E.forward b ⟨le_rfl, hb.2.trans hc.1⟩ x) ≤
                    ENNReal.ofReal (D / Real.sqrt ((V).scale (G.subsequence k)))) ∧
              b < -(H.toReal + d / 2) := by
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  let : ConnectedSpace G.limit.carrier.carrier := G.limit.connectedSpace
  let g := G.limit.flow.metric 0
  let := g.toMetricSpace
  let := g.a0j (G.limit.complete 0 G.limit.zero_mem)
  obtain ⟨R, hR, w7⟩ :=
    (G.exhaustion.fYF j).isBounded.subset_ball_lt 0 G.limit.base
  have hsource : G.exhaustion.space j ⊆ g.ball G.limit.base R := by
    intro x hx
    rw [← g.toMetricSpace_ball]
    exact w7 (subset_closure hx)
  obtain ⟨d, L, D, hd, aZL, hL, hD, hc, a9Y, source⟩ :=
    xOC F W history zG ajo
      ajD al4 alf G hbad b6Z P S B p O hH hfinite awR
      aPY bli hBase awX nO aCi auz aGp yP R hR
  refine ⟨d, L, D, hd, aZL, hL, hD, hc, a9Y, ?_⟩
  intro eta jh
  filter_upwards [source eta jh] with k hk
  obtain ⟨hI, oD, b, hb, E, hmap, d7, hbounds, azo, atN⟩ := hk
  let restricted := E.restrict (Subset.refl _) ordConnected_Icc hsource
  refine ⟨hI, hsource.trans oD, b, hb, restricted, ?_, ?_, ?_, ?_, atN⟩
  · intro s hs hs' x hx
    exact hmap s hs hs' x (hsource hx)
  · intro s hs hs' x hx v w
    exact d7 s hs hs' x (hsource hx) v w
  · intro s hs x hx
    exact hbounds s hs x (hsource hx)
  · intro contact kS x hx
    exact azo contact (hsource kS) x (hsource hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : ℕ → kW.{u}} (index : ℕ → ℕ)
  (base Q : ℕ → ℝ)
  {C : l5.{u}}
  (g : RiemannianMetric 3 C.carrier) (o : C.carrier) (R : ℝ)
private local instance afjE : Qa C.carrier :=
  C.topologicalSpace
private local instance afjF : Qd E C.carrier := C.chartedSpace
private local instance afjG : Qf (𝓡 3) ∞ C.carrier := C.isManifold
theorem xOy
    {c d window a8B D : ℝ}
    (P : alX.{u})
    (hQ : ∀ k, 0 < Q (index k))
    (hR : 0 < R) (a9Y : c < 0) (_hd : 0 < d)
    (_hwindow : 0 ≤ window) (adr : -window ≤ c - 4 * d)
    (eHf : 0 ≤ a8B)
    (dFo : D = 2 * Real.sqrt (2 * Real.exp (6 * a8B * window)) * R)
    (_hD : 0 < D)
    (ab5 : ∀ k, ai7 (F (index k)))
    (jVr : ∀ k, ((F (index k)).slice (base (index k))).carrier)
    (hbad : ∀ k, ¬ ajR (F (index k)) (base (index k))
      (jVr k) (F (index k)).parameters.epsilon (F (index k)).parameters.C)
    (l2b : ∀ k, ((F (index k)).connection (base (index k))).aF
      (jVr k) = Q (index k))
    (Retain : ∀ k (b : ℝ),
      rJ (F (index k)) C (base (index k)) (Q (index k))
        (Icc b 0) (g.ball o R) → Prop)
    (ecA : ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
      ∃ b, ∃ hb : b ∈ Icc (c - 4 * d) c,
        ∃ E0 : rJ (F (index k)) C (base (index k))
            (Q (index k)) (Icc b 0) (g.ball o R),
          Retain k b E0 ∧
          (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ g.ball o R,
            |((F (index k)).connection (base (index k) + s / Q (index k))).iQ
                (E0.forward s hs x)| ≤ a8B * Q (index k) ∧
            ((F (index k)).connection (base (index k) + s / Q (index k))).agn
                (E0.forward s hs x) ≤ eta * Q (index k)) ∧
          (∀ x ∈ g.ball o R, ∀ v : Ql (𝓡 3) x,
            E0.abL 0 ⟨hb.2.trans a9Y.le, le_rfl⟩ x v v ≤ 2 * g.inner x v v) ∧
          ((⟨base (index k) + 0 / Q (index k),
              E0.forward 0 ⟨hb.2.trans a9Y.le, le_rfl⟩ o⟩ :
              Σ t, ((F (index k)).slice t).carrier) =
            ⟨base (index k), jVr k⟩) ∧
          (b < c - 2 * d ∨
            ∃ aAm : base (index k) + b / Q (index k) ∈ (F (index k)).lG,
              ∀ [Nonempty ((F (index k)).slice
                (base (index k) + b / Q (index k))).carrier],
                ∃ i : Fin ((F (index k)).event
                    (base (index k) + b / Q (index k)) aAm).w6,
                  Set.Nonempty (E0.forward b ⟨le_rfl, hb.2.trans a9Y.le⟩ '' g.ball o R ∩
                    (((F (index k)).event
                      (base (index k) + b / Q (index k)) aAm).caps i).carrier)))
    (b6Z : ∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ {a : ℝ} (ha : a ∈ Ico (-((j : ℝ) + 1)) 0),
      ∀ E0 : rJ (F (index k)) C (base (index k))
          (Q (index k)) (Icc a 0) (g.ball o R),
        (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ g.ball o R,
          ((F (index k)).connection (base (index k) + s / Q (index k))).aF
              (E0.forward s hs x) ≤ ((j : ℝ) + 1) * Q (index k)) →
        ∀ (aAm : base (index k) + a / Q (index k) ∈ (F (index k)).lG),
        ∀ [Nonempty ((F (index k)).slice
          (base (index k) + a / Q (index k))).carrier],
        ∀ (i : Fin ((F (index k)).event
            (base (index k) + a / Q (index k)) aAm).w6)
          (contact : C.carrier),
          contact ∈ g.ball o R →
          E0.forward a ⟨le_rfl, ha.2.le⟩ contact ∈
            (((F (index k)).event
              (base (index k) + a / Q (index k)) aAm).caps i).carrier →
          (∀ x ∈ g.ball o R,
            ((F (index k)).metric (base (index k) + a / Q (index k))).edist
              (E0.forward a ⟨le_rfl, ha.2.le⟩ contact)
              (E0.forward a ⟨le_rfl, ha.2.le⟩ x) ≤
                ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (Q (index k)))) →
          ∀ y ∈ g.ball o R,
            ((F (index k)).connection (base (index k) + 0 / Q (index k))).aF
                (E0.forward 0 ⟨ha.2.le, le_rfl⟩ y) = Q (index k) →
            ajR (F (index k))
              (base (index k) + 0 / Q (index k))
              (E0.forward 0 ⟨ha.2.le, le_rfl⟩ y)
              (F (index k)).parameters.epsilon (F (index k)).parameters.C) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
      ∃ b, ∃ hb : b ∈ Icc (c - 4 * d) c,
        ∃ E0 : rJ (F (index k)) C (base (index k))
            (Q (index k)) (Icc b 0) (g.ball o R),
          Retain k b E0 ∧
          (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ g.ball o R,
            |((F (index k)).connection (base (index k) + s / Q (index k))).iQ
                (E0.forward s hs x)| ≤ a8B * Q (index k) ∧
            ((F (index k)).connection (base (index k) + s / Q (index k))).agn
                (E0.forward s hs x) ≤ eta * Q (index k)) ∧
          (∀ x ∈ g.ball o R, ∀ v : Ql (𝓡 3) x,
            E0.abL 0 ⟨hb.2.trans a9Y.le, le_rfl⟩ x v v ≤ 2 * g.inner x v v) ∧
          ((⟨base (index k) + 0 / Q (index k),
              E0.forward 0 ⟨hb.2.trans a9Y.le, le_rfl⟩ o⟩ :
              Σ t, ((F (index k)).slice t).carrier) =
            ⟨base (index k), jVr k⟩) ∧ b < c - 2 * d := by
  have hU : IsOpen (g.ball o R) := M04.bcl g o R
  have ho : o ∈ g.ball o R := by
    change g.edist o o < ENNReal.ofReal R
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hR
  obtain ⟨j, hj⟩ := exists_nat_ge (max (window + 1) (max (3 * a8B) D))
  have xP0 : window ≤ (j : ℝ) + 1 := by
    linarith only [le_max_left (window + 1) (max (3 * a8B) D), hj]
  have xP1 : 3 * a8B ≤ (j : ℝ) + 1 := by
    linarith only [le_max_right (window + 1) (max (3 * a8B) D),
      le_max_left (3 * a8B) D, hj]
  have xP2 : D ≤ (j : ℝ) + 1 := by
    linarith only [le_max_right (window + 1) (max (3 * a8B) D),
      le_max_right (3 * a8B) D, hj]
  intro eta jh
  filter_upwards [ecA eta jh, b6Z j] with k hk xP3
  obtain ⟨b, hb, E0, alI, hbounds, fYE, hpoint, hstop⟩ := hk
  have hQk : 0 < Q (index k) := hQ k
  have aoM : b ∈ Icc (-window) 0 := by
    constructor
    · linarith only [hb.1, adr]
    · exact hb.2.trans a9Y.le
  have hb0 : b ≤ 0 := hb.2.trans a9Y.le
  have hK : 0 ≤ a8B := eHf
  have hRm : ∀ s (hs : s ∈ Icc b 0), ∀ x ∈ g.ball o R,
      ((F (index k)).connection (base (index k) + s / Q (index k))).iQ
        (E0.forward s hs x) ≤ a8B * Q (index k) := by
    intro s hs x hx
    exact (le_abs_self _).trans (hbounds s hs x hx).1
  let P44 : aqZ.{u} :=
    ⟨P.m04, P.m13.a4h⟩
  have hdist := pN2
    P44 (ab5 k) g o hR hK aoM E0 hRm fYE
  refine ⟨b, hb, E0, alI, hbounds, fYE, hpoint, ?_⟩
  rcases hstop with atN | hcap
  · exact atN
  · exfalso
    obtain ⟨aAm, hcap⟩ := hcap
    let : Nonempty ((F (index k)).slice
        (base (index k) + b / Q (index k))).carrier :=
      ⟨E0.forward b ⟨le_rfl, hb0⟩ o⟩
    obtain ⟨i, contact, bIw, bCD⟩ := hcap
    obtain ⟨contact, kS, rfl⟩ := bIw
    have hscalar : ∀ s (hs : s ∈ Icc b 0), ∀ x ∈ g.ball o R,
        ((F (index k)).connection (base (index k) + s / Q (index k))).aF
        (E0.forward s hs x) ≤ ((j : ℝ) + 1) * Q (index k) := by
      intro s hs x hx
      have hnorm := (le_abs_self _).trans (hbounds s hs x hx).1
      calc
        _ ≤ 3 * ((F (index k)).connection (base (index k) + s / Q (index k))).iQ
            (E0.forward s hs x) :=
          (((F (index k)).connection
              (base (index k) + s / Q (index k))).b82 _)
        _ ≤ 3 * (a8B * Q (index k)) :=
          mul_le_mul_of_nonneg_left hnorm (by norm_num)
        _ ≤ (3 * a8B) * Q (index k) := by
          simpa only [mul_assoc] using
            (le_refl (3 * (a8B * Q (index k))))
        _ ≤ ((j : ℝ) + 1) * Q (index k) := by
          exact mul_le_mul_of_nonneg_right xP1 hQk.le
    have be0 : ∀ x ∈ g.ball o R,
        ((F (index k)).metric (base (index k) + b / Q (index k))).edist
            (E0.forward b ⟨le_rfl, hb0⟩ contact)
            (E0.forward b ⟨le_rfl, hb0⟩ x) ≤
          ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (Q (index k))) := by
      intro x hx
      have hd0 := hdist contact kS x hx
      have hdD :
          ((F (index k)).metric (base (index k) + b / Q (index k))).edist
              (E0.forward b ⟨le_rfl, hb0⟩ contact)
              (E0.forward b ⟨le_rfl, hb0⟩ x) ≤
            ENNReal.ofReal (D / Real.sqrt (Q (index k))) := by
        simpa only [dFo] using hd0
      apply hdD.trans
      apply ENNReal.ofReal_mono
      exact div_le_div_of_nonneg_right xP2 (Real.sqrt_nonneg _)
    have xP4 :
        ((F (index k)).connection (base (index k) + 0 / Q (index k))).aF
            (E0.forward 0 ⟨hb0, le_rfl⟩ o) = Q (index k) := by
      exact (congrArg (fun z : Σ t, ((F (index k)).slice t).carrier =>
        ((F (index k)).connection z.1).aF z.2) hpoint).trans
        (l2b k)
    have adh := xP3 (ha := by
      constructor
      · linarith only [hb.1, adr, xP0]
      · exact lt_of_le_of_lt hb.2 a9Y) E0 hscalar aAm i contact kS bCD be0
      o ho xP4
    have l2c := (congrArg
      (fun z : Σ t, ((F (index k)).slice t).carrier =>
        ajR (F (index k)) z.1 z.2
          (F (index k)).parameters.epsilon (F (index k)).parameters.C) hpoint).mp adh
    exact hbad k l2c
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nJ
theorem pWn :
    ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qg M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {X : Set M},
        ∀ (C : nJ g) (iG : auu g X),
          C.epsilon ≤ 1 / 200 → iG.epsilon ≤ 1 / 200 → ¬ C.carrier ⊆ iG.carrier := by
  intro M _ _ _ _ _ _ _ g X C iG hC ajU hsub
  let B := iG.chain
  have hBU : (B.aeA : Set M) = iG.carrier := iG.aCZ_chain_union.symm
  have ach (i : ℤ) (hi : i ∈ B.shape.active) : (B.b9 i).carrier ⊆ B.aeA :=
    fun _ hx => mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hcap : C.carrier ⊆ (B.aeA : Set M) := hsub.trans hBU.symm.subset
  have hcenter : C.tZ.center ∈ (B.aeA : Set M) :=
    hcap (C.aEz
      (C.tZ.abQ C.tZ.aay))
  obtain ⟨⟨i, hi⟩, hci⟩ := mem_iUnion.mp hcenter
  have hiε := B.aaX i hi
  let a := ((B.b9 i).dD C.tZ.center).2
  have ha : a ∈ Ioo (-(B.b9 i).epsilon⁻¹) (B.b9 i).epsilon⁻¹ :=
    ((B.b9 i).aa3 C.tZ.center hci).2
  have aRG : ∀ q : aZ,
      (B.b9 i).cO (q, a) ∈ C.tZ.carrier :=
    (B.b9 i).l7D C.tZ (hiε.trans_le ajU)
      (C.aA0.trans_le hC) hci
  obtain ⟨D, L, _, hLU, a4o, heS⟩ :=
    C.tZ.jXy (B.b9 i)
      (C.aA0.trans_le hC) (hiε.trans_le ajU) ha aRG
  let e := D.toHomeomorph
  change e '' (B.b9 i).lK = C.tZ.lK at heS
  have ddS : e '' connectedComponent (B.b9 i).center =
      connectedComponent C.tZ.center := by
    have himage := e.image_connectedComponentIn (s := univ)
      (x := (B.b9 i).center) (mem_univ _)
    simp only [image_univ, e.surjective.range_eq, connectedComponentIn_univ] at himage
    apply himage.trans
    symm
    apply connectedComponent_eq
    apply C.tZ.bhJ
    apply C.tZ.abQ
    rw [← heS]
    exact mem_image_of_mem e (B.b9 i).aay
  have ec4 : L ⊆ (B.aeA : Set M) :=
    hLU.trans (union_subset (C.aEz.trans hcap) (ach i hi))
  have heU : e '' (B.aeA : Set M) = B.aeA :=
    aEd.fn5 e
      (fun x hx => a4o x (fun h => hx (ec4 h)))
  have izm : (B.b9 i).IsSeparating :=
    ((B.b9 i).dqT C.tZ e ddS heS).mpr
      C.gI4
  have izn : ∀ j ∈ B.shape.active, (B.b9 j).IsSeparating := by
    intro j hj
    obtain ⟨D', _, _, _, _, _, hfS⟩ :=
      B.iAt ajU i hi j hj
    let f := D'.toHomeomorph
    change f '' (B.b9 i).lK = (B.b9 j).lK at hfS
    have hfcomp : f '' connectedComponent (B.b9 i).center =
        connectedComponent (B.b9 j).center := by
      have himage := f.image_connectedComponentIn (s := univ)
        (x := (B.b9 i).center) (mem_univ _)
      simp only [image_univ, f.surjective.range_eq, connectedComponentIn_univ] at himage
      apply himage.trans
      apply Eq.symm
      apply connectedComponent_eq
      apply (B.b9 j).bhJ
      apply (B.b9 j).abQ
      rw [← hfS]
      exact mem_image_of_mem f (B.b9 i).aay
    exact ((B.b9 i).dqT (B.b9 j) f hfcomp hfS).mp
      izm
  have lP : e.symm '' C.vQ ⊆ (B.aeA : Set M) := by
    have yQ : e.symm '' (B.aeA : Set M) = B.aeA := by
      exact (congrArg (fun S => e.symm '' S) heU).symm.trans (e.symm_image_image _)
    rw [← yQ]
    exact image_mono (C.a3e.trans hcap)
  have cW : frontier (e.symm '' C.vQ) = (B.b9 i).lK := by
    rw [← e.symm.image_frontier, C.aFw,
      C.ar5, ← heS]
    exact e.symm_image_image _
  have hint : (interior (e.symm '' C.vQ)).Nonempty := by
    rw [← e.symm.image_interior, ← C.ar6]
    exact C.aA1.image e.symm
  exact B.l7v ajU izn i hi _ lP cW hint
    (C.aCB.image e.symm.continuous)
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qa M]
  [Qd (Qc ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qg M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem ycH
    (C : nJ g) (iG : auu g X)
    (ajU : iG.epsilon ≤ 1 / 200) : ¬ C.vQ ⊆ iG.carrier := by
  intro pWD
  let B := iG.chain
  have hBU : (B.aeA : Set M) = iG.carrier := iG.aCZ_chain_union.symm
  have ach (j : ℤ) (hj : j ∈ B.shape.active) : (B.b9 j).carrier ⊆ B.aeA :=
    fun _ hx => mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  obtain ⟨p, bX1, w7⟩ := C.ycI
  have hpU : p ∈ (B.aeA : Set M) :=
    hBU.symm ▸ pWD (C.aUF bX1)
  obtain ⟨⟨i, hi⟩, hpi⟩ := mem_iUnion.mp hpU
  let N := B.b9 i
  let s := (N.dD p).2
  have hN : N.epsilon ≤ 1 / 200 := (B.aaX i hi).trans_le ajU
  have hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (N.aa3 p hpi).2
  have sO := w7 N hN hpi
  obtain ⟨h, hh, hdom, r7, _⟩ :=
    C.tZ.gJT N
      (C.aA0.trans_le C.aBZ) hN hs
      (fun q => (sO q).2)
  obtain ⟨D, L, hL, hLB, aUU, _, fZe⟩ :=
    C.tZ.fn7 h hh hdom
  have hDs : D '' C.aa4 =
      range (fun q : aZ => N.cO (q, s)) := by
    rw [C.ar5, fZe, ← r7]
  have l7X : D '' C.vQ ⊆ C.vQ := by
    apply C.ycJ D.toHomeomorph
      hL (hLB.trans C.aEz) aUU
    change D '' C.aa4 ⊆ C.core
    rw [hDs]
    rintro _ ⟨q, rfl⟩
    exact (sO q).1
  obtain ⟨P, L', _, ycK, ba3, _, fn4⟩ :=
    N.fn7 (fun _ => s) contMDiff_const (fun _ => hs)
  let e := D.toHomeomorph.trans P.symm.toHomeomorph
  have heS : e '' C.tZ.lK = N.lK := by
    change (P.symm ∘ D) '' C.tZ.lK = _
    rw [image_comp, ← C.ar5, hDs, ← fn4]
    exact P.toEquiv.symm_image_image _
  have eyi : e '' C.vQ ⊆ (B.aeA : Set M) := by
    rintro x ⟨y, hy, rfl⟩
    have hDy : D y ∈ iG.carrier := pWD (l7X (mem_image_of_mem D hy))
    change P.symm (D y) ∈ (B.aeA : Set M)
    by_contra hout
    have hfix := ba3 (P.symm (D y)) (fun h => hout (ach i hi (ycK h)))
    rw [P.apply_symm_apply] at hfix
    exact hout (hfix ▸ (hBU.symm ▸ hDy))
  have ddS : e '' connectedComponent C.tZ.center = connectedComponent N.center := by
    have h := e.image_connectedComponentIn (s := univ)
      (x := C.tZ.center) (mem_univ _)
    simp only [image_univ, e.surjective.range_eq, connectedComponentIn_univ] at h
    apply h.trans
    symm
    apply connectedComponent_eq
    apply N.bhJ
    apply N.abQ
    rw [← heS]
    exact mem_image_of_mem e C.tZ.aay
  have ycL : N.IsSeparating :=
    (C.tZ.dqT N e ddS heS).mp
      C.gI4
  have hsep (j : ℤ) (hj : j ∈ B.shape.active) : (B.b9 j).IsSeparating := by
    obtain ⟨D', _, _, _, _, _, hfS⟩ :=
      B.iAt ajU i hi j hj
    let f := D'.toHomeomorph
    change f '' N.lK = (B.b9 j).lK at hfS
    have hfcomp : f '' connectedComponent N.center = connectedComponent (B.b9 j).center := by
      have h := f.image_connectedComponentIn (s := univ) (x := N.center) (mem_univ _)
      simp only [image_univ, f.surjective.range_eq, connectedComponentIn_univ] at h
      apply h.trans
      symm
      apply connectedComponent_eq
      apply (B.b9 j).bhJ
      apply (B.b9 j).abQ
      rw [← hfS]
      exact mem_image_of_mem f N.aay
    exact (N.dqT (B.b9 j) f hfcomp hfS).mp ycL
  have cW : frontier (e '' C.vQ) = N.lK := by
    rw [← e.image_frontier, C.aFw, C.ar5, heS]
  have hint : (interior (e '' C.vQ)).Nonempty := by
    rw [← e.image_interior, ← C.ar6]
    exact C.aA1.image e
  exact B.l7v ajU hsep i hi _ eyi cW hint
    (C.aCB.image e.continuous)
end PoincareMT.nJ
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.auu
variable {M : Type*} [Qa M]
  [Qd (Qc ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qg M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem l7t
    (iG : auu g X) (ajU : iG.epsilon ≤ 1 / 200)
    (N : d9 g) (hN : N.epsilon ≤ 1 / 200)
    (hsub : N.carrier ⊆ iG.carrier) (hsep : N.IsSeparating)
    (K : Set M) (hKsub : K ⊆ iG.carrier)
    (cW : frontier K = N.lK) (hint : (interior K).Nonempty) :
    ¬ Qe K := by
  intro hK
  let B := iG.chain
  have hBU : (B.aeA : Set M) = iG.carrier := iG.aCZ_chain_union.symm
  have ach (i : ℤ) (hi : i ∈ B.shape.active) : (B.b9 i).carrier ⊆ B.aeA :=
    fun _ hx => mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hNU : N.carrier ⊆ (B.aeA : Set M) := hsub.trans hBU.symm.subset
  obtain ⟨⟨i, hi⟩, hci⟩ := mem_iUnion.mp
    (hNU (N.abQ N.aay))
  obtain ⟨D, L, _, hLU, a4o, heS⟩ :=
    N.pV9 (B.b9 i) hN
      ((B.aaX i hi).trans_le ajU) hci
  let e := D.toHomeomorph
  change e '' (B.b9 i).lK = N.lK at heS
  have ddS : e '' connectedComponent (B.b9 i).center =
      connectedComponent N.center := by
    have himage := e.image_connectedComponentIn (s := univ)
      (x := (B.b9 i).center) (mem_univ _)
    simp only [image_univ, e.surjective.range_eq, connectedComponentIn_univ] at himage
    apply himage.trans
    symm
    apply connectedComponent_eq
    apply N.bhJ
    apply N.abQ
    rw [← heS]
    exact mem_image_of_mem e (B.b9 i).aay
  have ec4 : L ⊆ (B.aeA : Set M) :=
    hLU.trans (union_subset hNU (ach i hi))
  have heU : e '' (B.aeA : Set M) = B.aeA :=
    aEd.fn5 e
      (fun x hx => a4o x (fun h => hx (ec4 h)))
  have izm : (B.b9 i).IsSeparating :=
    ((B.b9 i).dqT N e ddS heS).mpr hsep
  have izn : ∀ j ∈ B.shape.active, (B.b9 j).IsSeparating := by
    intro j hj
    obtain ⟨D', _, _, _, _, _, hfS⟩ :=
      B.iAt ajU i hi j hj
    let f := D'.toHomeomorph
    change f '' (B.b9 i).lK = (B.b9 j).lK at hfS
    have hfcomp : f '' connectedComponent (B.b9 i).center =
        connectedComponent (B.b9 j).center := by
      have himage := f.image_connectedComponentIn (s := univ)
        (x := (B.b9 i).center) (mem_univ _)
      simp only [image_univ, f.surjective.range_eq, connectedComponentIn_univ] at himage
      apply himage.trans
      symm
      apply connectedComponent_eq
      apply (B.b9 j).bhJ
      apply (B.b9 j).abQ
      rw [← hfS]
      exact mem_image_of_mem f (B.b9 i).aay
    exact ((B.b9 i).dqT (B.b9 j) f hfcomp hfS).mp
      izm
  have yQ : e.symm '' (B.aeA : Set M) = B.aeA :=
    (congrArg (fun S => e.symm '' S) heU).symm.trans (e.symm_image_image _)
  have lP : e.symm '' K ⊆ (B.aeA : Set M) := by
    rw [← yQ]
    exact image_mono (hKsub.trans hBU.symm.subset)
  have arA : frontier (e.symm '' K) = (B.b9 i).lK := by
    rw [← e.symm.image_frontier, cW, ← heS]
    exact e.symm_image_image _
  have hint' : (interior (e.symm '' K)).Nonempty := by
    rw [← e.symm.image_interior]
    exact hint.image e.symm
  exact B.l7v ajU izn i hi _ lP arA hint'
    (hK.image e.symm.continuous)
end PoincareMT.auu
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T} (horn : apt E epsilon)
theorem yd2 : IsConnected horn.aa4 := by
  let : Qh aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  rw [horn.cKb]
  apply (isConnected_univ.prod (isConnected_singleton : IsConnected ({0} : Set ℝ))).image
  apply horn.chV.continuousOn.mono
  rintro ⟨q, t⟩ ⟨_, ht⟩
  have ht0 : t = 0 := ht
  subst t
  exact ⟨mem_univ _, neg_lt_zero.mpr horn.bm3, by norm_num⟩
theorem pW3 {delta : ℝ} (N : aIR E delta)
    (hdelta : delta < 1 / 2) (hN : N.carrier ⊆ horn.carrier) :
    ∃ U V : Set (E.extended.slice T).carrier,
      IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = connectedComponent N.center \ N.lK ∧
      frontier U = N.lK ∧ frontier V = N.lK ∧
      frontier (closure V) = N.lK ∧
      (interior (closure V)).Nonempty ∧ horn.aa4 ⊆ U ∧
      closure V ⊆ horn.carrier ∧
      (∀ p ∈ V, V = connectedComponentIn (horn.carrier \ N.lK) p) ∧
      (V = horn.fYO N.lK N.ctY ∨
        Qe (closure V)) := by
  have hcenter := hN (N.abQ N.aay)
  have jXM : horn.carrier ⊆ connectedComponent N.center :=
    horn.c06.subset_connectedComponent hcenter
  have kO : Disjoint N.lK horn.aa4 := by
    apply disjoint_left.mpr
    intro x hx hb
    exact horn.l4x hb
      (N.rO.subset_interior_iff.mpr hN (N.abQ hx))
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hdis, hcover, hfU, hfV, l79, l8a, hiU, hiV⟩ :=
    (N.atU hdelta).pO1
      (horn.pW2 N hdelta hN)
  have yd3 : horn.aa4 ⊆ U ∪ V := by
    rw [hcover]
    exact fun x hx => ⟨jXM (horn.l4w hx),
      fun hs => disjoint_left.mp kO hs hx⟩
  have hcase {U V : Set (E.extended.slice T).carrier}
      (hUo : IsOpen U) (hVo : IsOpen V) (hVc : IsConnected V)
      (hdis : Disjoint U V)
      (hcover : U ∪ V = connectedComponent N.center \ N.lK)
      (hfV : frontier V = N.lK) (fq : horn.aa4 ⊆ U) :
      closure V ⊆ horn.carrier ∧
      (∀ p ∈ V, V = connectedComponentIn (horn.carrier \ N.lK) p) ∧
      (V = horn.fYO N.lK N.ctY ∨
        Qe (closure V)) := by
    have nZ : (V ∩ horn.carrier).Nonempty := by
      have hc : N.center ∈ closure V :=
        frontier_subset_closure (hfV.symm ▸ N.aay)
      obtain ⟨x, hxN, hxV⟩ := mem_closure_iff.mp hc N.carrier N.rO
        (N.abQ N.aay)
      exact ⟨x, hxV, hN hxN⟩
    have hVH : V ⊆ horn.carrier := horn.pO0 hVc.isPreconnected
      nZ (hdis.symm.mono_right fq)
    have hVS : V ⊆ horn.carrier \ N.lK := by
      intro x hx
      exact ⟨hVH hx, (hcover ▸ (show x ∈ U ∪ V from Or.inr hx)).2⟩
    have heq : ∀ p ∈ V, V = connectedComponentIn (horn.carrier \ N.lK) p := by
      intro p hp
      apply Subset.antisymm (hVc.isPreconnected.subset_connectedComponentIn hp hVS)
      have hsubset : connectedComponentIn (horn.carrier \ N.lK) p ⊆ U ∪ V := by
        intro x hx
        rw [hcover]
        have hh := connectedComponentIn_subset _ _ hx
        exact ⟨jXM hh.1, hh.2⟩
      rcases isPreconnected_connectedComponentIn.subset_or_subset hUo hVo hdis hsubset with h | h
      · exact False.elim (disjoint_left.mp hdis (h (mem_connectedComponentIn (hVS hp))) hp)
      · exact h
    refine ⟨closure_minimal hVH horn.aoL, heq, ?_⟩
    by_cases hVe : V = horn.fYO N.lK N.ctY
    · exact Or.inl hVe
    · right
      obtain ⟨p, hp⟩ := hVc.nonempty
      obtain ⟨b, _, hb1, hprefix⟩ := horn.xRP
        N.lK N.ctY p (by rwa [← heq p hp])
      rw [← heq p hp] at hprefix
      exact (horn.jVF hb1).of_isClosed_subset isClosed_closure
        (closure_minimal hprefix (horn.jVF hb1).isClosed)
  rcases horn.yd2.isPreconnected.subset_or_subset
      hUo hVo hdis yd3 with hU | hV
  · obtain ⟨hcl, heq, halt⟩ := hcase hUo hVo hVc hdis hcover hfV hU
    exact ⟨U, V, hUo, hVo, hUc, hVc, hdis, hcover, hfU, hfV, l8a, hiV, hU, hcl, heq, halt⟩
  · have asK : V ∪ U = connectedComponent N.center \ N.lK :=
      union_comm V U ▸ hcover
    obtain ⟨hcl, heq, halt⟩ :=
      hcase hVo hUo hUc hdis.symm asK hfU hV
    exact ⟨V, U, hVo, hUo, hVc, hUc, hdis.symm, asK, hfV, hfU, l79, hiU, hV,
      hcl, heq, halt⟩
end PoincareMT.apt
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bk1
variable {M : Type u} [Qa M]
  [Qd (Qc ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qg M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {N : d9 g} (C : bk1 N)
omit [Qg M] [Qi M] [T2Space M] [T3Space M] in
theorem jXN : IsConnected C.tail := by
  rw [C.arX]
  exact isConnected_connectedComponentIn_iff.mpr
    (connectedComponentIn_subset _ _ (C.arX ▸ C.dDZ C.dDY))
theorem l8d : C.tail ⊆ connectedComponent N.center := by
  rw [connectedComponent_eq (N.bhJ C.dDY.1)]
  exact C.jXN.subset_connectedComponent (C.dDZ C.dDY)
include C in
theorem isSeparating : N.IsSeparating := by
  refine ⟨N.iy2, ?_⟩
  intro hconn
  have hi := inv_pos.mpr N.epsilon_pos
  obtain ⟨p, hp⟩ := (N.aXh le_rfl hi.le (neg_lt_zero.mpr hi)).nonempty
  have hpS : p ∉ N.lK := by
    intro hs
    have hz := ((N.aDr p).mp hs).2
    exact (ne_of_lt hp.2.2) hz
  have hqS : C.point ∉ N.lK :=
    disjoint_left.mp C.l7o (C.dDZ C.dDY)
  have hsub := hconn.isPreconnected.subset_connectedComponentIn
    (show C.point ∈ connectedComponent N.center \ N.lK from
      ⟨N.bhJ C.dDY.1, hqS⟩)
    (show connectedComponent N.center \ N.lK ⊆ N.lKᶜ from
      fun _ hx => hx.2)
  exact disjoint_left.mp C.lJz hp
    (C.arX.symm ▸ hsub ⟨N.bhJ hp.1, hpS⟩)
omit [Qd (Qc ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qg M] [Qi M] [T2Space M] [T3Space M] in
private theorem pW7 {A S : Set M} (hA : IsOpen A)
    (hc : IsConnected A) (hf : frontier A = S) {p : M} (hp : p ∈ A) :
    A = connectedComponentIn Sᶜ p := by
  have hAS : A ⊆ Sᶜ := fun _ hx hs => (hf.symm ▸ hs).2 (hA.interior_eq.symm ▸ hx)
  apply Subset.antisymm (hc.isPreconnected.subset_connectedComponentIn hp hAS)
  apply (Poincare.Topology.beV
    isPreconnected_connectedComponentIn ?_ ?_).trans interior_subset
  · exact disjoint_left.mpr fun _ hx hs => connectedComponentIn_subset _ _ hx (hf ▸ hs)
  · exact ⟨p, mem_connectedComponentIn (hAS hp), hA.interior_eq.symm ▸ hp⟩
theorem pW8 :
    IsConnected (connectedComponent N.center \ closure C.tail) := by
  obtain ⟨A, B, hAo, hBo, hAc, hBc, hdis, hab, hfA, hfB, _⟩ :=
    N.pO1 C.isSeparating
  have hq : C.point ∈ A ∪ B := by
    rw [hab]
    exact ⟨N.bhJ C.dDY.1,
      disjoint_left.mp C.l7o (C.dDZ C.dDY)⟩
  rcases hq with hq | hq
  · have heq : A = C.tail :=
      (pW7 hAo hAc hfA hq).trans C.arX.symm
    have hret : connectedComponent N.center \ closure C.tail = B := by
      rw [C.fZO, ← heq]
      ext x
      have hh := Set.ext_iff.mp hab x
      have hd : x ∈ A → x ∈ B → False := fun ha hb => Set.disjoint_left.mp hdis ha hb
      simp only [mem_sdiff, mem_union] at hh ⊢
      constructor
      · intro hx
        exact (hh.mpr ⟨hx.1, fun hs => hx.2 (Or.inr hs)⟩).resolve_left
          (fun ha => hx.2 (Or.inl ha))
      · intro hx
        exact ⟨(hh.mp (Or.inr hx)).1, fun h => h.elim (fun ha => hd ha hx)
          (hh.mp (Or.inr hx)).2⟩
    exact hret.symm ▸ hBc
  · have heq : B = C.tail :=
      (pW7 hBo hBc hfB hq).trans C.arX.symm
    have hret : connectedComponent N.center \ closure C.tail = A := by
      rw [C.fZO, ← heq]
      ext x
      have hh := Set.ext_iff.mp hab x
      have hd : x ∈ A → x ∈ B → False := fun ha hb => Set.disjoint_left.mp hdis ha hb
      simp only [mem_sdiff, mem_union] at hh ⊢
      constructor
      · intro hx
        exact (hh.mpr ⟨hx.1, fun hs => hx.2 (Or.inr hs)⟩).resolve_right
          (fun hb => hx.2 (Or.inl hb))
      · intro hx
        exact ⟨(hh.mp (Or.inl hx)).1, fun h => h.elim (hd hx)
          (hh.mp (Or.inl hx)).2⟩
    exact hret.symm ▸ hAc
theorem yed {p : M}
    (hp : p ∈ connectedComponent N.center \ closure C.tail) :
    connectedComponent N.center \ closure C.tail =
      connectedComponentIn N.lKᶜ p := by
  have hsub : connectedComponent N.center \ closure C.tail ⊆ N.lKᶜ := by
    intro x hx hs
    exact hx.2 (frontier_subset_closure (C.frontier_eq.symm ▸ hs))
  apply Subset.antisymm
    (C.pW8.isPreconnected.subset_connectedComponentIn hp hsub)
  intro x hx
  have xO : x ∈ connectedComponent N.center := by
    have hh := isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn (hsub hp)) hx
    rwa [← connectedComponent_eq hp.1] at hh
  refine ⟨xO, ?_⟩
  have kO : Disjoint (connectedComponentIn N.lKᶜ p) (frontier C.tail) := by
    rw [C.frontier_eq]
    exact disjoint_left.mpr fun _ hy => connectedComponentIn_subset _ _ hy
  have hout := Poincare.Topology.beV
    isPreconnected_connectedComponentIn (D := C.tailᶜ)
    (by simpa only [frontier_compl] using kO)
    (show (connectedComponentIn N.lKᶜ p ∩ interior C.tailᶜ).Nonempty from
      ⟨p, mem_connectedComponentIn (hsub hp), by
        simpa only [interior_compl, mem_compl_iff] using hp.2⟩)
  simpa only [interior_compl, mem_compl_iff] using hout hx
end PoincareMT.bk1
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem x0J (e : av6 K)
    (A : aKf.{u})
    {epsilon C B : ℝ} (hepsilon : 0 < epsilon) (hC : 0 < C)
    (hle : epsilon ≤ A.l8)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ D : Set ℝ, Qe D →
      Qe ((E.extended.connection T).aF ⁻¹' D))
    (ae8 : ∀ x : (E.extended.slice T).carrier,
      B < (E.extended.connection T).aF x →
        aRg (F := E.extended) T x epsilon C) (k : ℕ) :
    ∃ X : Set (E.extended.slice T).carrier,
      ∃ iG : auu (E.extended.metric T) X,
        iG.epsilon = epsilon ∧ ∃ side : Bool, ∃ a ∈ Ioo (0 : ℝ) 1,
          IsClosed (iG.cylinder.aN3 side a) ∧
          iG.cylinder.aN3 side a ⊆ Subtype.val '' e.tail k ∧
          ∀ b ∈ Ioo (0 : ℝ) 1, ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
            Subtype.val '' e.tail m ⊆ iG.cylinder.tail side b := by
  have hR : Qk (fun x : K.component =>
      (E.extended.connection T).aF x) :=
    (E.extended.connection T).ayr.comp continuous_subtype_val
  obtain ⟨D, hD⟩ := (e.exhaustion.isCompact k).bddAbove_image hR.continuousOn
  obtain ⟨n₀, Y, hY, cW, htail, _, hscalar, iG, ajU⟩ :=
    e.xZ4 A hepsilon hC hle jG kZ ae8 (D + 1)
  obtain ⟨side, a, ha, hclosure, hdir⟩ :=
    e.xZ3 n₀ hY cW htail iG
  let Q := iG.cylinder
  let b : ℝ := if side then (1 + a) / 2 else a / 2
  have hb : b ∈ Ioo (0 : ℝ) 1 := by
    cases side <;> dsimp [b] <;> constructor <;> linarith [ha.1, ha.2]
  have hab : if side then a < b else b < a := by
    cases side <;> dsimp [b] <;> linarith [ha.1, ha.2]
  have atN : Q.tail side a ⊆ Y := subset_closure.trans hclosure
  have x0K : Q.aN3 side b ⊆ Y :=
    (Q.pSg side ha hb hab).trans atN
  have hclosed : IsClosed (Q.aN3 side b) :=
    Q.x0v side hY iG.aCA ha hb hab atN
  obtain ⟨n₁, _, hn₁⟩ := hdir b hb
  let n := max k n₁
  have w7 : Subtype.val '' e.tail n ⊆ Q.aN3 side b :=
    (hn₁ n (le_max_right _ _)).trans (Q.jWs side hb)
  have kO : Disjoint (Q.aN3 side b)
      (Subtype.val '' (e.exhaustion k : Set K.component)) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨z, hz, rfl⟩
    have j4 := hD ⟨z, hz, rfl⟩
    have jG := hscalar z (x0K hx)
    linarith
  obtain ⟨x, hx⟩ := (e.jWq n).nonempty
  have hsub := e.l4E k
    (Q.x0u side hb).isPreconnected kO
    (e.nested (le_max_left k n₁) hx) (w7 ⟨x, hx, rfl⟩)
  refine ⟨Y, iG, ajU, side, b, hb, hclosed, hsub, ?_⟩
  intro c hc
  obtain ⟨n, _, hn⟩ := hdir c hc
  exact ⟨n, hn⟩
end PoincareMT.av6
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem wWz : auG := by
  let D16 : jQa.{0} 3 := Classical.choice
    (jQb 3 aXQ
      eT5 (cIH 3))
  let C22 : gFi.{0} 3 :=
    Classical.choice (jOX 3)
  refine {
    acO := @aO.dPh
    dA4 := @aO.aXU
    azp := @bY.bAa 3
    ay4 := @bY.dQG 3
    bSP := @bY.ffD 3
    e4_evolution := @bY.ibn 3
    bfE := jyD 3
    ibo := @bY.oI6
    dEa := ?_
    ev3 := (cIH 3).a4h
    ahx := ?_
    cS9 := ?_
    bmQ := ?_
    dp9 := ?_
    cSm := ?_
    isz := ?_
    iqf := ?_
  }
  · intro T' T _ _ H
    exact flA H
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (D16.structural M K).ahx
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (D16.structural M K).cS9
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (D16.structural M K).bmQ
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (D16.structural M K).dp9
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (isw
      (gF2 (N := M))).eT6 K
  · intro M _ _ _ _ _ _ _ _ _ K t ht
    obtain ⟨V⟩ := (pvA 3).slice K t ht
    exact V.isz
  · intro M _ _ _ _ _ _ _ _ _ K
    exact C22.iq7 K
theorem pvE (N : fSj) :
    Nonempty (fjH N) :=
  wWA N wWz
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
private theorem xcO (q : aZ) : ak1 q 0 = (q, 0) := by
  change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm (wP 0).1,
    (wP 0).2) = _
  rw [map_zero]
  apply Prod.ext
  · have h := (chartAt (Qc ℝ (Fin 2)) q).left_inv
      (mem_chart_source (Qc ℝ (Fin 2)) q)
    simpa only [aLa, Prod.fst_zero] using h
  · rfl
theorem xcP :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ (g : RiemannianMetric 3 cZ) (D : aO g)
        (x : cZ) (N : ah5 epsilon⁻¹ x) (q : aZ),
        acF epsilon 0 (oP g N.coordinate) →
          1 / 2 < D.iQ (N.coordinate (q, 0)) := by
  classical
  by_contra h
  push Not at h
  have hbad (n : ℕ) := h (min (1 / 4) (1 / ((n : ℝ) + 1))) (by positivity)
  choose epsilon he dqf g D x N q lZ cQ using hbad
  have xcQ (n : ℕ) : epsilon n ≤ 1 / 4 :=
    (dqf n).trans (min_le_left _ _)
  have hk (n : ℕ) : 2 ≤ ⌊(epsilon n)⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div, le_div_iff₀ (he n)]
    norm_num
    linarith [xcQ n]
  have as4 : Tendsto epsilon atTop (𝓝 0) :=
    squeeze_zero (fun n => (he n).le)
      (fun n => (dqf n).trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : (wP (0 : Qc ℝ (Fin 3))).2 ∈
      Ioo (-(epsilon n)⁻¹) (epsilon n)⁻¹ := by
    simp only [map_zero, Prod.snd_zero, mem_Ioo]
    exact ⟨neg_neg_of_pos (inv_pos.mpr (he n)), inv_pos.mpr (he n)⟩
  have hreal (n : ℕ) : ∃ (G : RiemannianMetric 3 (Qc ℝ (Fin 3)))
      (DG : aO G),
      (∀ᶠ y in 𝓝 (0 : Qc ℝ (Fin 3)), G.jd y =
        (g n).c7 ((N n).coordinate ∘ ak1 (q n)) y) ∧
      DG.iQ 0 = (D n).iQ ((N n).coordinate (q n, 0)) := by
    obtain ⟨G, DG, hG, hnorm⟩ :=
      (N n).lRj (g n) (D n) (q n) (hp n)
    exact ⟨G, DG, hG, hnorm.trans (congrArg (D n).iQ
      (congrArg (N n).coordinate (xcO (q n))))⟩
  choose G DG hG hnorm using hreal
  have abE := w7I G DG epsilon
    (fun n => oP (g n) (N n).coordinate) q he hk lZ as4
    (fun n i j => (N n).jQT
      (g n) (q n) (hp n) (G n) (hG n) i j)
  obtain ⟨n, hn⟩ := (abE.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hle := cQ n
  rw [← hnorm n] at hle
  exact (not_lt_of_ge hle) hn
theorem xcm (P : kD.{0}) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ (A : a4w) (g : RiemannianMetric 3 cZ)
        (D : aO g) (Q : ℝ), 0 < Q →
        ∀ (x : cZ) (N : ah5 epsilon⁻¹ x)
          (q : aZ), fUv A g epsilon Q N →
          (∀ v w : Ql (𝓡 3) (N.coordinate (q, 0)),
            0 ≤ D.jW (N.coordinate (q, 0)) v w v w) →
          Q / 2 < D.aF (N.coordinate (q, 0)) := by
  obtain ⟨delta, hdelta, hbound⟩ := xcP
  refine ⟨delta, hdelta, ?_⟩
  intro epsilon he bWZ A g D Q hQ x N q lZ hsec
  let G := M13.ado g Q hQ
  let DG := M13.aol D Q hQ
  have abK : acF epsilon 0
      (oP G N.coordinate) := lZ
  have h := hbound epsilon he bWZ G DG x N q abK
  have hnorm := M13.b4W g G
    (Diffeomorph.refl (𝓡 3) cZ ∞) Q hQ
    (M13.aNS g Q hQ) D DG (N.coordinate (q, 0))
  change DG.iQ (N.coordinate (q, 0)) =
    D.iQ (N.coordinate (q, 0)) / Q at hnorm
  rw [hnorm] at h
  have jG : Q / 2 < D.iQ (N.coordinate (q, 0)) := by
    have hmul := (lt_div_iff₀ hQ).mp h
    linarith
  exact jG.trans_le (D.lRk
    (P.acO 3 cZ g D) (N.coordinate (q, 0)) hsec)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.lN
theorem pzQ
    {M : Type u} [Qa M]
    [Qd (Qc ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [T3Space M] [Qh M] (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hR : Qk D.aF) (y : M) {r : ℝ} (hr : 0 < r)
    (jg : aem g D (g.ball y r) = r⁻¹ ^ 2) :
    r ^ 2 * D.aF y ≤ 1 := by
  let : MetricSpace M := Proofs.M09.btR g
  have hy : y ∈ g.ball y r := by
    change g.edist y y < ENNReal.ofReal r
    rw [← Proofs.M09.ebu g, edist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hcompact := Proofs.M09.bri g hcomplete y r
  have hbounded : BddAbove (range fun z : g.ball y r => D.aF z.1) := by
    rw [← image_eq_range]
    exact (hcompact.bddAbove_image hR.continuousOn).mono (image_mono subset_closure)
  have hcenter : D.aF y ≤ aem g D (g.ball y r) :=
    le_csSup hbounded ⟨⟨y, hy⟩, rfl⟩
  rw [jg] at hcenter
  have h := mul_le_mul_of_nonneg_left hcenter (sq_nonneg r)
  rwa [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow] at h
theorem w8r
    {M : Type u} [Qa M]
    [Qd (Qc ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [T3Space M] [Qh M] (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hR : Qk D.aF) (y : M) {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b)
    (jg : aem g D (g.ball y r) = r⁻¹ ^ 2)
    (hfloor : b⁻¹ ^ 2 ≤ D.aF y) : r ≤ b := by
  have hcenter := pzQ g D hcomplete hR y hr jg
  have aja : 0 < D.aF y := (sq_pos_of_pos (inv_pos.mpr hb)).trans_le hfloor
  have mD : 1 ≤ b ^ 2 * D.aF y := by
    have h := mul_le_mul_of_nonneg_left hfloor (sq_nonneg b)
    rwa [← mul_pow, mul_inv_cancel₀ hb.ne', one_pow] at h
  have hsq : r ^ 2 ≤ b ^ 2 :=
    (mul_le_mul_iff_of_pos_right aja).mp (hcenter.trans mD)
  nlinarith
end PoincareMT.lN
namespace PoincareMT.agj
theorem w8s
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀)
    (N : cSS E.flow) {t r : ℝ}
    (ht : t ∈ Ico 0 E.flow.base.lifetime) (gGG : 1 / 2 ≤ t) (hr : 0 < r)
    (y : cZ)
    (jg : aem (E.flow.metric t) (E.flow.connection t)
      ((E.flow.metric t).ball y r) = r⁻¹ ^ 2)
    (hfloor : max (N.radius⁻¹ ^ 2) 2 ≤ (E.flow.connection t).aF y) :
    ENNReal.ofReal (N.kappa / 8 * r ^ 3) ≤
      m7 (E.flow.metric t) ((E.flow.metric t).ball y r) := by
  have bFH : Qk (E.flow.connection t).aF :=
    (Proofs.M09.b1D P (E.flow.connection t)).continuous
  have hcomplete := E.complete t ht
  have aao := lN.w8r
    (E.flow.metric t) (E.flow.connection t) hcomplete bFH y hr N.radius_pos
    jg ((le_max_left _ _).trans hfloor)
  have hsize := lN.pzQ
    (E.flow.metric t) (E.flow.connection t) hcomplete bFH y hr jg
  have htwo := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hfloor) (sq_nonneg r)
  exact E.pzR P N ht hr aao (by nlinarith) y jg
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.Uniqueness
theorem xen
    (P : aov) {g₀ : k5}
    (E : agj g₀) (t Q : ℕ → ℝ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hQ : ∀ k, 0 < Q k)
    (htone : Tendsto t atTop (𝓝 1)) (iur : Tendsto Q atTop atTop)
    (F : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ k in atTop, ∀ C ≥ C₀,
      ∀ y : cZ, ∀ r : ℝ, 0 < r →
        r * Real.sqrt (Q k) ≤ F →
        aem (E.flow.metric (t k)) (E.flow.connection (t k))
          ((E.flow.metric (t k)).ball y r) = r⁻¹ ^ 2 →
        ENNReal.ofReal (C⁻¹ * r ^ 3) <
          m7 (E.flow.metric (t k)) ((E.flow.metric (t k)).ball y r) := by
  obtain ⟨NC⟩ := E.cSE
  have pBe : Tendsto (fun k => F / Real.sqrt (Q k)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp iur).const_div_atTop F
  let C₀ := 16 / NC.kappa + 1
  have hC₀ : 0 < C₀ := by
    have hk := NC.aqS
    dsimp only [C₀]
    positivity
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [pBe.eventually (eventually_lt_nhds NC.radius_pos),
    pBe.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    htone.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with k cQ kF htime
  intro C hC y r hr aSD bn5
  have dBQ : r ≤ F / Real.sqrt (Q k) :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (hQ k))).mpr aSD
  have hCpos : 0 < C := hC₀.trans_le hC
  have aHi : C⁻¹ < NC.kappa / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hC NC.aqS.le
    dsimp only [C₀] at hmul
    rw [mul_add, mul_div_cancel₀ 16 NC.aqS.ne', mul_one] at hmul
    apply (inv_lt_iff_one_lt_mul₀ hCpos).mpr
    nlinarith only [hmul, NC.aqS]
  have bOk : r ^ 2 ≤ t k := by
    have h := pow_le_pow_left₀ hr.le (dBQ.trans kF.le) 2
    norm_num at h
    linarith only [h, htime]
  have z9 := E.pzR P.curvature NC (ht k) hr
    (dBQ.trans cQ.le) bOk y bn5
  apply lt_of_lt_of_le _ z9
  have hk := NC.aqS
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < NC.kappa / 8 * r ^ 3)).mpr
    (mul_lt_mul_of_pos_right aHi (pow_pos hr 3))
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.agj
theorem w3a
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀)
    {A H : ℝ} (hA : 0 < A)
    (oR : ∀ t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
      H ≤ (E.flow.connection t).aF x →
      ∀ v : Ql (𝓡 3) x, (E.flow.metric t).inner x v v = 1 →
        |mvfderiv (𝓡 3) (E.flow.connection t).aF x v| ≤
          A * (E.flow.connection t).aF x ^ (3 / 2 : ℝ))
    (hoff : ∀ x : cZ, x ≠ 0 →
      Tendsto (fun t => (E.flow.connection t).aF x) (𝓝[<] 1) atTop) :
    Tendsto (fun t => (E.flow.connection t).aF 0) (𝓝[<] 1) atTop := by
  by_contra hnot
  obtain ⟨B, hB, hbound⟩ := E.pxN P 0 hnot
  let K := max B H
  have hK : 0 < K := hB.trans_le (le_max_left _ _)
  let r := K ^ (-1 / 2 : ℝ) / A
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos hK _) hA
  let g := E.flow.metric (1 / 2)
  have hball : g.ball 0 r ∈ 𝓝 (0 : cZ) := by
    let : Bundle.RiemannianBundle (Ql (𝓡 3) : cZ → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qc ℝ (Fin 3))
        (Ql (𝓡 3) : cZ → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    exact eventually_riemannianEDist_lt (𝓡 3) 0 (ENNReal.ofReal_pos.mpr hr)
  obtain ⟨y, hyne, azk⟩ := (dense_compl_singleton (0 : cZ)).exists_mem_open
    isOpen_interior ⟨0, mem_interior_iff_mem_nhds.mpr hball⟩
  have w3e : y ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hyne
  have hy : y ∈ g.ball 0 r := interior_subset azk
  have kF : (1 / 2 : ℝ) ∈ Ico 0 E.flow.base.lifetime := by
    rw [E.aNY]
    norm_num
  have mo : 0 < K ^ (-1 / 2 : ℝ) / 2 := half_pos (Real.rpow_pos_of_pos hK _)
  have hzero : Tendsto
      (fun t => (E.flow.connection t).aF y ^ (-1 / 2 : ℝ))
      (𝓝[<] 1) (𝓝 0) := by
    have hcomp :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp (hoff y w3e)
    convert hcomp using 1
    ext t
    simp only [Function.comp_apply, neg_div]
  have hle : K ^ (-1 / 2 : ℝ) / 2 ≤ 0 := by
    apply ge_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with t ht eTP
    have htmem : t ∈ Ico 0 E.flow.base.lifetime :=
      ⟨by linarith, E.aNY.symm ▸ ht⟩
    have itC : y ∈ (E.flow.metric t).ball 0 r :=
      E.w2V kF htmem eTP.le 0 r hy
    exact lN.pxL (E.flow.metric t) (E.flow.connection t)
      (E.ahx htmem) (Proofs.M09.b1D P (E.flow.connection t))
      hA hK (le_max_right _ _) (oR t htmem)
      ((hbound t ⟨eTP.le, ht⟩).trans (le_max_left _ _)) itC
  exact not_lt_of_ge hle mo
end PoincareMT.agj
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Rim" => sphere (0 : V2) 1
theorem abwe
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {K : Set A} (H : Rim ≃ₜ Rim) (hH : H.f8)
    {q : A → E} (hq : fF q K) (hqi : InjOn q K)
    (hmap : MapsTo q K (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))) :
    ∃ q' : A → E, fF q' K ∧ InjOn q' K ∧
      MapsTo q' K (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      ∀ p (hp : p ∈ K), q' p =
        ((H.symm ⟨(q p).1, (hmap hp).1⟩ : V2), (q p).2) := by
  let C := e3T H
  have hC : C.f8 := rer hH
  obtain ⟨k, hk, hkeq⟩ := hC.symm
  have hmem (p) (hp : p ∈ K) : q p ∈ bzo :=
    ⟨(hmap hp).1, (hmap hp).2.1.le, (hmap hp).2.2.le⟩
  have heq (p) (hp : p ∈ K) : k (q p) =
      ((H.symm ⟨(q p).1, (hmap hp).1⟩ : V2), (q p).2) :=
    (hkeq ⟨q p, hmem p hp⟩).symm
  refine ⟨k ∘ q, hk.comp hq hmem, ?_, ?_, heq⟩
  · intro p hp z hz h
    apply hqi hp hz
    have h' : C.symm ⟨q p, hmem p hp⟩ = C.symm ⟨q z, hmem z hz⟩ := by
      apply Subtype.ext
      exact (hkeq ⟨q p, hmem p hp⟩).trans
        (h.trans (hkeq ⟨q z, hmem z hz⟩).symm)
    exact congrArg Subtype.val (C.symm.injective h')
  · intro p hp
    change k (q p) ∈ _
    rw [heq p hp]
    exact ⟨(H.symm _).property, (hmap hp).2⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry CategoryTheory Limits
namespace PoincareMT.aY.aeQ
universe u v
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 4000000 in
theorem aaz5
    {E : Type u} {X : Type v} {A ι κ ν : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [Qa X] [T2Space X] [Qa A] [LocallyPathConnectedSpace A]
    [Finite κ] [Finite ν] {e : ι → Qb X V3} {R aXC : Set X}
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (g : E → X) (hg : e5 e g K.space) (hgR : MapsTo g K.space R)
    (F : X → E) (hFc : Qk F) (hFK : MapsTo F R K.space)
    (hFg : ∀ x ∈ K.space, F (g x) = x) (hgF : ∀ x ∈ R, g (F x) = x)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hmark : ∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ J.space)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (hSR : (⋃ i,S i) ⊆ interior R)
    (D : ∀ s : K.acf 3, axw K g (⋃ i,S i) s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (B : bgl K g (⋃ i,S i))
    (i₀ i₁ : ∀ j : auL K g (⋃ i,S i) D B.asI B.ball, B.bG4 j.1.1)
    (hne : ∀ j, i₀ j ≠ i₁ j)
    (hcap : ∀ j, B.cut j.1.1 (i₀ j) ⊆ B.boundary j.1.1 j.1.2 ∧
      B.cut j.1.1 (i₁ j) ⊆ B.boundary j.1.1 j.1.2)
    (H : ∀ j : auL K g (⋃ i,S i) D B.asI B.ball,
      (B.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ B.ball j.1.1 j.1.2)
    (hH : ∀ j, (H j).f8)
    (hzero : ∀ j y, (H j y : E) ∈ B.cut j.1.1 (i₀ j) ↔ (y : E × ℝ).2 = 0)
    (hone : ∀ j y, (H j y : E) ∈ B.cut j.1.1 (i₁ j) ↔ (y : E × ℝ).2 = 1)
    (flip : ∀ j : auL K g (⋃ i,S i) D B.asI B.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (B.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (B.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g (⋃ i,S i) D B.asI B.ball,
      (B.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hC : ∀ j, (C j).f8)
    (hCv : ∀ j x, (C j x : E) = H j (a56 (B.cut j.1.1 (i₀ j)) x))
    (O N : κ → Set X) (W : ∀ i, (A × unitInterval) ≃ₜ N i)
    (hO : ∀ i, IsOpen (O i)) (hON : ∀ i, O i ⊆ N i)
    (hOR : ∀ i, O i ⊆ R) (hSO : ∀ i, S i ⊆ O i)
    (hcenter : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (bad : Set (_root_.ConnectedComponents (K.space \ g ⁻¹' ⋃ i,S i : Set E)))
    (hbad : ∀ (s : K.acf 3)
      (y : (convexHull ℝ (s.1 : Set E) \ ⋃ i,(D s).arc i : Set E)),
      _root_.ConnectedComponents.mk y ∈ (D s).exceptional →
      ∀ hy : (y : E) ∈ K.space \ g ⁻¹' ⋃ i,S i,
        _root_.ConnectedComponents.mk (⟨y,hy⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∈ bad)
    (τ : (⋃ j,as0 (C j)) ≃ₜ (⋃ j,as0 (C j))) (hτ : Function.Involutive τ)
    (bzf : ∀ j (a : B.cut j.1.1 (i₀ j)) b,
      (τ (a8m C j a b) : E) = aEG (C j) a (!b))
    (p : (⋃ j,as0 (C j) : Set E))
    (iQb : ∀ hp : (p : E) ∈ K.space \ g ⁻¹' ⋃ i,S i,
      _root_.ConnectedComponents.mk (⟨p,hp⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉ bad)
    (bMe : ∀ hp : (p : E) ∈ K.space \ g ⁻¹' ⋃ i,S i,
      _root_.ConnectedComponents.mk (⟨p,hp⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉
        f6O K J g (⋃ i,S i))
    (hQ : Qe aXC) (akn : j3 e aXC) (hQR : aXC ⊆ R)
    (hQS : Disjoint aXC (⋃ i,S i)) (hno : ank e F aXC)
    (Sb : ν → Set X) (sSb : ∀ i, oG e (Sb i))
    (c3Z : Pairwise fun i j => Disjoint (Sb i) (Sb j))
    (cW : frontier aXC = frontier R ∪ ⋃ i,Sb i)
    (x : X) (hx : x ∈ aXC)
    (hxp : F x ∈ connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E))
    (bD7 : ModuleCat.{u} (ZMod 2)) [Nontrivial bD7] :
    ∃ (i : bD7 ⟶ (TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn (⋃ j,akL (H j)) (p : E)))).homology bD7 1)
      (r : (TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn (⋃ j,akL (H j)) (p : E)))).homology bD7 1 ⟶ bD7),
      i ≫ r = 𝟙 bD7 ∧ ¬ IsZero ((TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn (⋃ j,akL (H j)) (p : E)))).homology bD7 1) ∧
      ∃ (i' : bD7 ⟶ (TopCat.toSSet.obj
          (TopCat.of (connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E)))).homology bD7 1)
        (r' : (TopCat.toSSet.obj
          (TopCat.of (connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E)))).homology bD7 1 ⟶ bD7),
        i' ≫ r' = 𝟙 bD7 ∧ ¬ IsZero ((TopCat.toSSet.obj
          (TopCat.of (connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E)))).homology bD7 1) := by
  classical
  let : Finite (K.acf 4) := K.bwK hK 4
  let (t : K.acf 4) : Finite (B.asI t) := B.dIw t
  let : Finite (auL K g (⋃ i,S i) D B.asI B.ball) := by
    unfold auL
    infer_instance
  have hgi : InjOn g K.space := by
    intro y hy z hz he
    exact (hFg y hy).symm.trans ((congrArg F he).trans (hFg z hz))
  obtain ⟨r,hr,hrv,_,P,hP,_,_⟩ := aaUN K hK hpure
    g hg.continuousOn hgR F hFc hFK hFg hgF hF S sS hdis D G hW hZ hL axC B i₀ i₁
    hne hcap H hH hzero hone flip oA C hC hCv O N W hO hON hOR hSO hcenter bad hbad p iQb
  have hFQS : Disjoint (F '' aXC) (g ⁻¹' ⋃ i,S i) := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ hs
    exact disjoint_left.mp hQS hy (by simpa only [mem_preimage,hgF y (hQR hy)] using hs)
  obtain ⟨δ,hδ,kF,cQ,Cδ,hCδ,e1Z,gTh,_,aqt,_⟩ :=
    aaU7 K hK g hgi hpure D G hW hZ hL axC B bad
      (fun s y hy => hbad s y hy _) i₀ i₁ hne hcap H hH hzero hone flip oA
      (F '' aXC) (hQ.image hFc) hFQS
  have kO : Disjoint (⋃ j,akL (H j)) (g ⁻¹' ⋃ i,S i) :=
    gTh.mono_left (iUnion_mono (fun j => mNc (H j) cQ))
  obtain ⟨T,hT,_,_,aaWB⟩ := aaVS K hK g hgi D G
    hW hZ hL axC B i₀ H flip oA C hC hCv kO δ hδ.le kF Cδ hCδ e1Z gTh
  obtain ⟨L,daM,Wint,_,mM9,_⟩ := aaU1 K hK g hgi
    D G hW hZ hL axC B i₀ H flip oA C hCv kO τ hτ bzf
  have aqI := qYs K g hgi D G hW hZ hL axC
    B i₀ H flip oA C hCv kO
  have e1X : (p : E) ∈ K.space \ g ⁻¹' ⋃ i,S i :=
    connectedComponentIn_nonempty_iff.mp ⟨F x,hxp⟩
  obtain ⟨_,_,hsub,aor,agN⟩ := aqt ⟨p,e1X⟩ (iQb e1X)
  let ep := ciS C p
  have qY9 : (T ep : E) ∈ K.space \ g ⁻¹' ⋃ i,S i := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (T ep).property
    exact ⟨K.convexHull_subset_space j.1.1.2.1 (B.b3h j.1.1 j.1.2
      (cEt (H j) δ hj)),fun hs => disjoint_left.mp gTh (T ep).property hs⟩
  have hTp : (T ep : E) ∈ connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E) :=
    (aaWB ep).subset (mem_connectedComponentIn qY9)
  have aaWD : (T ep : E) ∈ ⋃ j : bKg D B (p : E),
      aJS (H j.1) δ := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (T ep).property
    exact mem_iUnion.mpr ⟨⟨j,⟨T ep,⟨cEt (H j) δ hj,qY9.2⟩,hTp⟩⟩,hj⟩
  have adD := agN (T ep) aaWD
  have qZa : connectedComponentIn (⋃ j,aJS (H j) δ) (T ep : E) ⊆
      connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E) := adD.subset.trans hsub
  have aaWE : connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E) ∩ F '' aXC ⊆
      connectedComponentIn (⋃ j,aJS (H j) δ) (T ep : E) :=
    aor.trans adD.symm.subset
  have hinterior := aazJ K J hK
    g (image_subset_iff.mpr hgR) hmark hSR ⟨p,e1X⟩ (bMe e1X)
  obtain ⟨i₀',r₀',qZb,f7W⟩ := aaV1 K g hg hgi F hF hFg hQ akn hno
    Sb sSb c3Z cW C hC L daM aqI τ hτ bzf Wint mM9 T hT p P hP
    (qZa.trans ((connectedComponentIn_subset _ _).trans sdiff_subset))
    (fun _ hy => hinterior (subset_closure (qZa hy))) hx
    (aaWe g F hFc hFK hgF hQR hQS (p : E)
      aaWE x hx hxp) bD7
  obtain ⟨gTb,fut,_⟩ := qYi.{0} K hK g hgi D G
    hW hZ hL axC B i₀ i₁ hne hcap H hzero hone flip oA C hCv r hr.continuousOn hrv
  have hV : ((⋃ j : auL K g (⋃ i,S i) D B.asI B.ball,
      B.ball j.1.1 j.1.2) \ g ⁻¹' ⋃ i,S i : Set E) ⊆ K.space \ g ⁻¹' ⋃ i,S i := by
    rintro y ⟨hy,hs⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact ⟨K.convexHull_subset_space j.1.1.2.1 (B.b3h j.1.1 j.1.2 hj),hs⟩
  have aIF : (⋃ j,akL (H j)) ⊆ K.space \ g ⁻¹' ⋃ i,S i := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact hV ⟨mem_iUnion.mpr ⟨j,bul (H j) hj⟩,
      fun hs => disjoint_left.mp kO hy hs⟩
  have hcover : connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E) ⊆
      (⋃ j : auL K g (⋃ i,S i) D B.asI B.ball,
        B.ball j.1.1 j.1.2) \ g ⁻¹' ⋃ i,S i := by
    intro y hy
    have kgB := connectedComponentIn_subset _ _ hy
    have alR := (Topology.cU7 e1X kgB).mp hy
    have bZA : _root_.ConnectedComponents.mk (⟨y,kgB⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉ bad := by
      simpa only [alR] using iQb e1X
    obtain ⟨j,hj⟩ := kdX K g hgi hpure D B bad
      (fun s y hy => hbad s y hy _) ⟨y,kgB⟩ bZA
    exact ⟨mem_iUnion.mpr ⟨j,hj⟩,kgB.2⟩
  obtain ⟨i₁',r₁',qZc⟩ := aaAZ H C hCv L daM r hrv
    gTb fut aIF hV p hcover bD7 i₀' r₀' qZb
  refine ⟨i₀',r₀',qZb,f7W,i₁',r₁',qZc,?_⟩
  intro hzero
  have hi : i₁' = 0 := hzero.eq_of_tgt i₁' 0
  have hid : 𝟙 bD7 = 0 := qZc.symm.trans (by rw [hi,zero_comp])
  have : Subsingleton bD7 := ModuleCat.isZero_iff_subsingleton.mp
    ((IsZero.iff_id_eq_zero bD7).mpr hid)
  exact false_of_nontrivial_of_subsingleton bD7
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
theorem aa8.ab6u
    {X Y ι κ : Type*} [Qa X] [Qa Y]
    {e : ι → Qb X (Fin 3 → ℝ)}
    {d : κ → Qb Y (Fin 3 → ℝ)}
    {P : Set X} {T : Set Y} {f : C(P, T)} (hf : aa8 e d f)
    (hinj : IsLocallyInjective f)
    {p : ℝ} [Fact (0 < p)] (phase : C(Y, Qj p)) (hopen : IsOpenMap phase)
    {a b : ℝ} (hab : a ≤ b) (hw : b < a + p)
    (hmap : ∀ x : P, phase (f x) ∈ AddCircle.nV p a b)
    (x : P) (j6 : phase (f x) ∈ ({(a : Qj p), (b : Qj p)} : Set (Qj p))) :
    (x : X) ∈ frontier P := by
  apply (mem_frontier_iff_notMem_interior x.property).mpr
  intro hx
  have htarget : (f x : Y) ∈ interior (phase ⁻¹' AddCircle.nV p a b) :=
    interior_mono (by rintro _ ⟨y, rfl⟩; exact hmap y)
      (hf.ab6v hinj x hx)
  have cW : (f x : Y) ∈ frontier (phase ⁻¹' AddCircle.nV p a b) := by
    rw [← hopen.preimage_frontier_eq_frontier_preimage phase.continuous,
      AddCircle.d0i p (c := (a + b - p) / 2)
        (by linarith) hab (by linarith)]
    exact j6
  exact cW.2 htarget
theorem na5
    (p : ℝ) [Fact (0 < p)] {a b : ℝ} (hab : a < b) (hw : b < a + p) :
    AddCircle.nV p a b ∩ AddCircle.nV p b (a + p) =
      {(a : Qj p), (b : Qj p)} := by
  ext x
  constructor
  · rintro ⟨⟨s, hs, hsx⟩, ⟨t, ht, htx⟩⟩
    by_cases htop : t = a + p
    · exact Or.inl (htx.symm.trans (htop ▸ AddCircle.coe_add_period p a))
    · have htI : t ∈ Ico a (a + p) := ⟨hab.le.trans ht.1, lt_of_le_of_ne ht.2 htop⟩
      have hsI : s ∈ Ico a (a + p) := ⟨hs.1, hs.2.trans_lt hw⟩
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hsI htI).mp (hsx.trans htx.symm)
      have hsb : s = b := le_antisymm hs.2 (heq ▸ ht.1)
      exact Or.inr (hsx.symm.trans (congrArg (fun r : ℝ => (r : Qj p)) hsb))
  · rintro (rfl | rfl)
    · exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩,
        ⟨a + p, ⟨hw.le, le_rfl⟩, AddCircle.coe_add_period p a⟩⟩
    · exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨b, ⟨le_rfl, hw.le⟩, rfl⟩⟩
theorem rsG
    (p : ℝ) [Fact (0 < p)] (a b : ℝ) :
    AddCircle.nV p a b ∪ AddCircle.nV p b (a + p) = univ := by
  apply eq_univ_of_forall
  intro x
  let t := AddCircle.equivIco p a x
  have ht : (t : ℝ) ∈ Ico a (a + p) := t.property
  have htx : ((t : ℝ) : Qj p) = x := AddCircle.coe_equivIco
  by_cases htb : (t : ℝ) ≤ b
  · exact Or.inl ⟨t, ⟨ht.1, htb⟩, htx⟩
  · exact Or.inr ⟨t, ⟨(lt_of_not_ge htb).le, ht.2.le⟩, htx⟩
theorem ab6w
    {X Y : Type*} [Qa X] {p : ℝ} [Fact (0 < p)]
    {S P Q B : Set X} (hP : IsClosed P) (hQ : IsClosed Q) (hcover : S ⊆ P ∪ Q)
    {a b : ℝ} (hab : a < b) (hw : b < a + p)
    (f : X → Y) (phase : Y → Qj p)
    (i1f : MapsTo (phase ∘ f) P (AddCircle.nV p a b))
    (dZD : MapsTo (phase ∘ f) Q (AddCircle.nV p b (a + p)))
    (hmark : ∀ x ∈ P,
      phase (f x) ∈ ({(a : Qj p), (b : Qj p)} : Set (Qj p)) → x ∈ B)
    (hBQ : B ⊆ Q)
    (amM : IsLocallyInjective (fun x : P => f x))
    (aOO : IsLocallyInjective (fun x : Q => f x)) :
    IsLocallyInjective (fun x : S => f x) := by
  apply rsI hP hQ hcover amM aOO
  intro x hx y hy hxQ hxy
  rcases hcover hy with hyP | hyQ
  · apply hBQ (hmark y hyP ?_)
    rw [← na5 p hab hw]
    exact ⟨i1f hyP, hxy ▸ dZD hxQ⟩
  · exact hyQ
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab6x
    {ι κ : Type*} {e : ι → Qb X0 (Fin 3 → ℝ)}
    {d : κ → Qb X0 (Fin 3 → ℝ)} {psi : C(H0, H0)}
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    {P : Set X0} (he : j3 e P) (hP : Qe P)
    (hinj : IsLocallyInjective (fun x : P => q5 psi x))
    (phase : C(X0, C0)) (hopen : IsOpenMap phase)
    {a b : ℝ} (hab : a ≤ b) (hw : b < a + p)
    (hmap : MapsTo (phase ∘ q5 psi) P (AddCircle.nV p a b))
    {x : X0} (hx : x ∈ P)
    (j6 : phase (q5 psi x) ∈ ({(a : C0), (b : C0)} : Set C0)) :
    x ∈ frontier P := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hPR : P ⊆ p7 (Fin 0) (Fin 3) L0 := by
    rw [br7]
    exact subset_univ _
  have hf := aad.rsH he hP ⟨x, hx⟩ hPR
  have hi : IsLocallyInjective
      ((acD (Fin 0) (Fin 3) L0 psi).comp
        (ContinuousMap.inclusion hPR)) := by
    intro y
    obtain ⟨U, hU, hy, hi⟩ := hinj y
    exact ⟨U, hU, hy, fun z hz w hw hzw => hi hz hw (congrArg Subtype.val hzw)⟩
  exact hf.ab6u hi phase hopen hab hw
    (fun y => hmap y.property) ⟨x, hx⟩ j6
theorem rsE
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 (Fin 3 → ℝ)}
    {d : κ → OpenPartialHomeomorph X0 (Fin 3 → ℝ)} {oF psi : C(H0, H0)}
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    {R : Set X0} (hR : IsClosed R)
    (phase : C(X0, C0)) (hopen : IsOpenMap phase)
    {a b : ℝ} (hab : a < b) (hw : b < a + p) :
    let q := phase.comp (q5 oF)
    let N := fun side : Bool => R ∩ q ⁻¹' AddCircle.nV p
      (if side then b else a) (if side then a + p else b)
    j3 e (N false) →
    EqOn (q5 psi) (q5 oF) (frontier (N false)) →
    (∀ side : Bool, MapsTo (phase ∘ q5 psi) (N side)
      (AddCircle.nV p (if side then b else a) (if side then a + p else b))) →
    (∀ side : Bool, IsLocallyInjective (fun x : N side => q5 psi x)) →
    IsLocallyInjective (fun x : R => q5 psi x) := by
  intro q N he nT hmap hinj
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := (Q0).symm.compactSpace
  have hclosed (side : Bool) : IsClosed (N side) :=
    hR.inter ((AddCircle.br5 p _ _).isClosed.preimage q.continuous)
  have hcover : R ⊆ N false ∪ N true := by
    intro x hx
    have h := (rsG p a b).symm.subset (mem_univ (q x))
    exact h.elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  apply ab6w (hclosed false) (hclosed true)
    hcover hab hw (q5 psi) phase (hmap false) (hmap true)
    (B := N true) ?_ Subset.rfl (hinj false) (hinj true)
  intro x hx j6
  have ag8 := ab6x
    aad he (hclosed false).isCompact (hinj false) phase hopen hab.le hw (hmap false) hx j6
  rw [nT ag8] at j6
  refine ⟨hx.1, ?_⟩
  exact ((na5 p hab hw).symm.subset j6).2
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => wZ.m9 8 1
local notation "Q0" => afz.trans ahg
def i1e {ι : Type*}
    (e : ι → Qb X0 V3) (phi : C(H0, H0))
    (T : Set X0) (u v a b alpha beta : ℝ) : Prop :=
  ∃ aCm : C(frontier T, frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)),
    (∀ x : frontier T, Q0 (q5 phi x) =
      (((((aCm x : E3).1.1) : C0), (((aCm x : E3).1.2) : C0)),
        (((aCm x : E3).2) : C0))) ∧ IsCoveringMap aCm ∧
    ∃ (n : ℕ) (S : Fin n → Set X0),
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (⋃ i, S i) = frontier T ∧
      ∀ i, Qe (S i) ∧ (S i).Nonempty ∧
        Nonempty (oG e (S i)) ∧
        ∀ x ∈ S i, connectedComponentIn (frontier T) x = S i
theorem ab6k
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {N : Set X0} (hN : IsClosed N) {eta psi : C(H0, H0)}
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    {u v a b alpha beta : ℝ}
    (terminal : cFd e N eta u v)
    (apq : aau psi = aau eta)
    (huv : u < v) (na9 : v < u + p)
    (hab : a < b) (fyt : b < a + p)
    (aal : alpha < beta) (nbb : beta < alpha + p)
    (fO : N ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : N ⊆ wM psi ⁻¹' AddCircle.nV p a b)
    (cW : ∀ x ∈ frontier N,
      (wM psi x = (a : C0) ∨
        wM psi x = (b : C0)) ∨
      (rG psi x = (alpha : C0) ∨
        rG psi x = (beta : C0)))
    (hinj : ∀ side : Bool,
      let T := N ∩ aau psi ⁻¹'
        AddCircle.nV p (if side then v else u) (if side then u + p else v)
      IsLocallyInjective (fun x : frontier T => q5 psi x)) :
    ∀ side : Bool,
      let T := N ∩ aau psi ⁻¹'
        AddCircle.nV p (if side then v else u) (if side then u + p else v)
      j3 e T ∧ IsCompact T ∧ T.Nonempty ∧ alo e T ∧
        i1e e psi T
          (if side then v else u) (if side then u + p else v) a b alpha beta := by
  have geometry : cFe e N psi u v := by
    constructor
    · intro side
      dsimp only
      rw [apq]
      exact terminal.geometry.aHW side
    · intro theta lX
      rw [apq]
      exact terminal.geometry.groups theta lX
  intro side T
  have hPL : j3 e T := (geometry.aHW side).1
  have hcompact : IsCompact T := a09.of_isClosed_subset
    hPL.closed (subset_univ _)
  have hne : T.Nonempty := by
    obtain ⟨x, ag8, bzu⟩ := terminal.boundary (u : C0)
    obtain ⟨hSN, _⟩ := (geometry.aHW side).2.2 u (by simp)
    exact ⟨x, hSN ⟨hN.frontier_subset ag8, by simpa only [apq] using bzu⟩⟩
  have hI : alo e T := by
    simpa only [T, apq] using terminal.irreducible side
  have hpos : (if side then v else u) < (if side then u + p else v) := by
    cases side <;> dsimp <;> linarith
  have o8 : (if side then u + p else v) < (if side then v else u) + p := by
    cases side <;> dsimp <;> linarith
  obtain ⟨aCm, hvalue⟩ := ab50 geometry
    huv na9 nbb fyt fO kJ cW side
  have hc := ab5W hd aad hPL hcompact hne
    hpos hab aal o8 fyt nbb aCm hvalue (hinj side)
  exact ⟨hPL, hcompact, hne, hI, aCm, hvalue, hc,
    rsA hd aad hPL hcompact hne
      hpos hab aal o8 fyt nbb aCm hvalue hc⟩
theorem d0p.ab6l
    {ι κ E : Type*} [TopologicalSpace E]
    {e : ι → OpenPartialHomeomorph X0 V3} {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)} {R : Set X0} {alpha beta : ℝ}
    (data : d0p e d phi R alpha beta)
    (hab : alpha < beta) (oT : beta < alpha + p)
    {K : Set E} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) (c0 : E × ℝ → X0)
    (hc0 : ContinuousOn c0 (K ×ˢ Icc (-r) r))
    (hi0 : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c0 z))
    (hzero : c0 '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, (Q0 (q5 phi (c0 (x, 0)))).1 = g x) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ (oF eta : C(H0, H0)),
        aa8 e d (acD (Fin 0) (Fin 3) L0 oF) ∧
        aa8 e d (acD (Fin 0) (Fin 3) L0 eta) ∧
        Nonempty (phi.HomotopyRel eta B0) ∧
        Nonempty ((q5 phi).HomotopyRel
          (q5 eta) (interior R)ᶜ) ∧
        R ⊆ rG eta ⁻¹' AddCircle.nV p alpha beta ∧
        R ⊆ rG oF ⁻¹' AddCircle.nV p alpha beta ∧
        frontier R ⊆ rG oF ⁻¹' {(alpha : C0), (beta : C0)} ∧
        b3M e R oF a b ∧
        ∀ s : Bool,
          let N := R ∩ wM oF ⁻¹'
            AddCircle.nV p (if s then b else a) (if s then a + p else b)
          ∃ u ∈ Ioo (p / 4) (p / 3), ∃ v ∈ Ioo (2 * p / 3) (3 * p / 4),
            cFd e N eta u v ∧
            ∃ psi : C(H0, H0),
              aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
              Nonempty (phi.HomotopyRel psi B0) ∧
              Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
              aau psi = aau eta ∧
              N ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta ∧
              N ⊆ wM psi ⁻¹'
                AddCircle.nV p (if s then b else a) (if s then a + p else b) ∧
              Nonempty ((q5 eta).HomotopyRel
                (q5 psi) (interior N)ᶜ) ∧
              EqOn (q5 psi) (q5 oF) (frontier N) ∧
              IsLocallyInjective (fun x : (⋃ side : Bool, frontier
                (N ∩ aau psi ⁻¹'
                  AddCircle.nV p (if side then v else u) (if side then u + p else v))) =>
                q5 psi x) ∧
              ∀ side : Bool,
                let T := N ∩ aau psi ⁻¹'
                  AddCircle.nV p (if side then v else u) (if side then u + p else v)
                j3 e T ∧ IsCompact T ∧ T.Nonempty ∧ alo e T ∧
                  (∀ x : T, Subsingleton (FundamentalGroup T x)) ∧
                  IsLocallyInjective (fun x : frontier T => q5 psi x) ∧
                  i1e e psi T
                    (if side then v else u) (if side then u + p else v)
                    (if s then b else a) (if s then a + p else b) alpha beta := by
  obtain ⟨a, ha, b, hb, oF, eta, alb, jh, buz, d0q, b2b, c7p, bex, geometry, rP⟩ :=
    data.ab6m hab oT hK hr c0 hc0 hi0 hzero g hg ad7
  refine ⟨a, ha, b, hb, oF, eta, alb, jh, buz, d0q, b2b, c7p, bex, geometry, ?_⟩
  intro s N
  obtain ⟨u, hu, v, hv, terminal, bUb, psi, aad, aXE, auY, apq,
    fO, kJ, eEz, nT, hunion, hlocal⟩ := rP s
  refine ⟨u, hu, v, hv, terminal, psi, aad, aXE, auY, apq,
    fO, kJ, eEz, nT, hunion, ?_⟩
  have huv : u < v := by linarith [hu.2, hv.1]
  have ab6n : v < u + p := by linarith [hu.1, hv.2]
  have i1d : (if s then b else a) < (if s then a + p else b) := by
    cases s <;> dsimp <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have fyt : (if s then a + p else b) < (if s then b else a) + p := by
    cases s <;> dsimp <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have cW : ∀ x ∈ frontier N,
      (wM psi x = ((if s then b else a : ℝ) : C0) ∨
        wM psi x = ((if s then a + p else b : ℝ) : C0)) ∨
      (rG psi x = (alpha : C0) ∨
        rG psi x = (beta : C0)) := by
    intro x hx
    have h := geometry.rrR bex s x hx
    have hq := congrArg Q0 (nT hx)
    have h1 : rG psi x = rG oF x :=
      congrArg Prod.snd hq
    have h2 : wM psi x = wM oF x :=
      congrArg (fun z => z.1.2) hq
    rw [h1, h2]
    rcases h with h | h
    · exact Or.inr (by simpa only [mem_insert_iff, mem_singleton_iff] using h)
    · exact Or.inl (by simpa only [mem_insert_iff, mem_singleton_iff] using h)
  have cbC := ab6k hd
    (geometry.aHW s).1.closed aad terminal apq huv ab6n i1d fyt
    hab oT fO kJ cW hlocal
  intro side T
  obtain ⟨hT, hcompact, hne, hI, cOi⟩ := cbC side
  refine ⟨hT, hcompact, hne, hI, ?_, hlocal side, cOi⟩
  have aeF : ∀ M : Set X0,
      M = N ∩ aau eta ⁻¹'
        AddCircle.nV p (if side then v else u) (if side then u + p else v) →
      ∀ x : M, Subsingleton (FundamentalGroup M x) := by
    intro M hM
    subst M
    exact bUb side
  exact aeF T (by dsimp only [T]; rw [apq])
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr bsa aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem ackk {r : ℝ} (hr : 0 ≤ r) (side : Bool)
    {z : P2 × ℝ} (hz : z ∈ arn r)
    (hdiag : z.1.2 = if side then -z.1.1 else z.1.1) :
    ∃ b : Bool, bEl r (bKv side b) (0,z.2)=z := by
  have hf := hz.1
  rw [bbB,cji (by linarith) (by linarith)] at hf
  have hx : z.1.1= -r ∨ z.1.1=r := by
    rcases hf with (h | h) | (h | h)
    · have he : z.1.2= -r := h.2
      cases side <;> simp only [Bool.false_eq_true,if_false,if_true] at hdiag
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · have he : z.1.2=r := h.2
      cases side <;> simp only [Bool.false_eq_true,if_false,if_true] at hdiag
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · exact Or.inl h.1
    · exact Or.inr h.1
  rcases hx with hx | hx
  · refine ⟨true,?_⟩
    cases side <;> simp_all [bEl,bKv,sign,Prod.ext_iff]
  · refine ⟨false,?_⟩
    cases side <;> simp_all [bEl,bKv,sign,Prod.ext_iff]
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
omit [T2Space X] in
theorem ackl
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (side : Bool) :
    (if side then f₁ '' T else f₀ '' S) ∩ (U.map '' arn r) ⊆
      ⋃ b : Bool, a2n U r (bKv side b) '' ({0} ×ˢ J) := by
  rintro y ⟨hy,⟨z,hz,rfl⟩⟩
  have hzt := bHl hr1 (b3Q r hz)
  have hd : z.1.2=if side then -z.1.1 else z.1.1 := by
    cases side
    · exact (U.cVr z hzt).mp hy
    · exact (U.cVs z hzt).mp hy
  obtain ⟨b,hb⟩ := ackk hr side hz hd
  exact mem_iUnion.mpr ⟨b,(0,z.2),⟨rfl,hz.2⟩,congrArg U.map hb⟩
omit [T2Space X] in
theorem ackm
    (U : af0 e R W S T C D f₀ f₁)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1) (side : Bool) :
    Disjoint (if side then f₁ '' T else f₀ '' S)
      (U.map '' d0y r ρ side) := by
  apply disjoint_left.mpr
  intro y hy awd
  have ayS : y ∈ U.map '' arn r := image_mono sdiff_subset awd
  obtain ⟨b,hb⟩ := mem_iUnion.mp
    (ackl U (hρ.trans hρr).le hr1 side ⟨hy,ayS⟩)
  exact disjoint_left.mp ((rxu U hρ hρr hr1 side).2.2 b) hb awd
theorem acj2
    (U : af0 e R W S T C D f₀ f₁)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1) (side : Bool)
    {F : E → X} (hF : ContinuousOn F (Rim ×ˢ I))
    (hcenter : ∀ z ∈ Rim, F (z,0) ∈ (if side then f₁ '' T else f₀ '' S)) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧
      MapsTo F (Rim ×ˢ Icc (-a) a) (U.map '' d0y r ρ side)ᶜ := by
  let f : Rim × I → X := fun p => F (p.1,p.2)
  have hf : Qk f := hF.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property,p.2.property⟩)
  have hopen := (rxu U hρ hρr hr1 side).1.isClosed.isOpen_compl
  have hbase (z : Rim) : f (z,⟨0,by norm_num⟩) ∈
      (U.map '' d0y r ρ side)ᶜ :=
    disjoint_left.mp (ackm U hρ hρr hr1 side)
      (hcenter z z.property)
  let : CompactSpace Rim := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V2) 1)
  obtain ⟨a,ha,a8q,aG1⟩ := hf.ciJ hopen hbase
  refine ⟨a,ha,a8q,?_⟩
  intro p hp
  have hs : p.2 ∈ I := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  exact aG1 ⟨p.1,hp.1⟩ ⟨p.2,hs⟩ (abs_le.mpr hp.2)
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric
namespace PoincareMT.aY.dO.Annuli.b8i
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
def cdz : V2 ≃L[ℝ] P2 := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
theorem nd5 (z : V2) : ‖cdz z‖ = ‖z‖ := by
  change max ‖z 0‖ ‖z 1‖ = ‖z‖
  apply le_antisymm
  · exact max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
theorem fyD (z : V2) :
    z ∈ sphere (0 : V2) 1 ↔ cdz z ∈ sphere (0 : P2) 1 := by
  simp only [mem_sphere, dist_zero_right, nd5]
theorem rys (z : sphere (0 : P2) 1) :
    ∃ v : sphere (0 : V2) 1, cdz v = z := by
  refine ⟨⟨cdz.symm z, ?_⟩, cdz.apply_symm_apply z⟩
  apply (fyD _).mpr
  simpa only [cdz.apply_symm_apply] using z.property
end PoincareMT.aY.dO.Annuli.b8i
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology Metric
namespace PoincareMT.aY.dO.Annuli.bw8
variable {X E : Type*} [Qa X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
private theorem acnp
    (K : SimplicialComplex ℝ E) {S : Set X} (H : K.space ≃ₜ S)
    (a : E → X) (axv : ∀ x : K.space, a x = (H x : X))
    {T : Set E} (hTK : T ⊆ K.space) {B : Set X}
    (hT : (Subtype.val : K.space → E) ⁻¹' T =
      H ⁻¹' ((Subtype.val : S → X) ⁻¹' B)) :
    T = K.space ∩ a ⁻¹' B := by
  ext x
  constructor
  · intro hx
    refine ⟨hTK hx,?_⟩
    have h := hT.subset (show (⟨x,hTK hx⟩ : K.space) ∈ Subtype.val ⁻¹' T from hx)
    change (H ⟨x,hTK hx⟩ : X) ∈ B at h
    rwa [← axv] at h
  · rintro ⟨hxK,hxB⟩
    have h : (⟨x,hxK⟩ : K.space) ∈ H ⁻¹' ((Subtype.val : S → X) ⁻¹' B) := by
      change (H ⟨x,hxK⟩ : X) ∈ B
      rwa [← axv]
    exact hT.symm.subset h
theorem acm6
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    {S Q A : Set X} (H : K.space ≃ₜ S) (a : E → X)
    (axv : ∀ x : K.space, a x = (H x : X)) (O : Set S)
    (hN : N.space = K.space ∩ a ⁻¹' Q)
    (hclosure : closure O = (Subtype.val : S → X) ⁻¹' Q)
    (hinterior : interior (closure O) = O)
    (afW : frontier (closure O) = (Subtype.val : S → X) ⁻¹' A) :
    (K.auK N).space =
        K.space ∩ a ⁻¹' ((Subtype.val : S → X) '' Oᶜ) ∧
      (N ⊓ K.auK N).space = K.space ∩ a ⁻¹' A := by
  have ryT : (Subtype.val : K.space → E) ⁻¹' N.space = H ⁻¹' closure O := by
    rw [hclosure]
    ext x
    simp only [mem_preimage,hN,mem_inter_iff,x.property,true_and,axv]
  constructor
  · apply acnp K H a axv
      (SimplicialComplex.zV (K.egW N))
    rw [K.mLg N hK hNK,ryT,
      ← preimage_compl,← H.preimage_closure,closure_compl,hinterior]
    congr 1
    exact (preimage_image_eq _ Subtype.val_injective).symm
  · rw [K.qVd N hK hNK,
      ryT,← H.preimage_frontier,afW]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,by simpa only [mem_preimage,axv] using hy⟩
    · rintro ⟨hxK,hxA⟩
      refine ⟨⟨x,hxK⟩,?_,rfl⟩
      change (H ⟨x,hxK⟩ : X) ∈ A
      rwa [← axv]
omit [FiniteDimensional ℝ E] in
theorem ryM
    (K : SimplicialComplex ℝ E) {S A : Set X} (H : K.space ≃ₜ S)
    (a : E → X) (axv : ∀ x : K.space, a x = (H x : X)) (hAS : A ⊆ S) :
    a '' (K.space ∩ a ⁻¹' A) = A := by
  apply Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact hx.2
  · intro y hy
    let z : S := ⟨y,hAS hy⟩
    have hval : a (H.symm z) = y := by rw [axv,H.apply_symm_apply]
    exact ⟨H.symm z,⟨(H.symm z).property,by change a (H.symm z) ∈ A; rwa [hval]⟩,hval⟩
omit [FiniteDimensional ℝ E] in
theorem acm7
    (K : SimplicialComplex ℝ E) {S : Set X} (H : K.space ≃ₜ S)
    (a : E → X) (axv : ∀ x : K.space, a x = (H x : X))
    {B : Set S} (hB : IsConnected B) :
    IsConnected (K.space ∩ a ⁻¹' ((Subtype.val : S → X) '' B)) := by
  let q : S → E := fun z => (H.symm z : E)
  have hq : Qk q := continuous_subtype_val.comp H.symm.continuous
  have himage : q '' B = K.space ∩ a ⁻¹' ((Subtype.val : S → X) '' B) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(H.symm z).property,⟨z,hz,?_⟩⟩
      change (z : X) = a (H.symm z)
      rw [axv,H.apply_symm_apply]
    · rintro ⟨hyK,z,hz,hzy⟩
      have heq : H ⟨y,hyK⟩ = z :=
        Subtype.ext ((axv ⟨y,hyK⟩).symm.trans hzy.symm)
      refine ⟨z,hz,?_⟩
      change (H.symm z : E) = y
      rw [← heq,H.symm_apply_apply]
  exact himage ▸ hB.image q hq.continuousOn
theorem acm9
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {e : ι → Qb X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K T : SimplicialComplex ℝ E) {S A : Set X} (H : K.space ≃ₜ S)
    (a : E → X) (ha : e5 e a K.space)
    (axv : ∀ x : K.space, a x = (H x : X))
    (hT : T.space = K.space ∩ a ⁻¹' A)
    (c : (Fin 2 → ℝ) → X) (hc : e5 e c (sphere 0 1))
    (hci : InjOn c (sphere 0 1)) (hcS : MapsTo c (sphere 0 1) S)
    (hcA : c '' sphere 0 1 = A) :
    ∃ γ : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ T.space,
      γ.f8 ∧ ∀ z, a (γ z) = c z := by
  obtain ⟨J,hJ,hJs⟩ := a2d (ι := Fin 2)
  obtain ⟨g,hg,hgi,hgK,hgv⟩ := ryB lV
    K H a ha axv J hJ c (hJs.symm ▸ hc) (hJs.symm ▸ hci) (hJs.symm ▸ hcS)
  have hg' : fF g (sphere (0 : Fin 2 → ℝ) 1) := hJs ▸ hg
  have d3S : InjOn g (sphere (0 : Fin 2 → ℝ) 1) := hJs ▸ hgi
  have hai : InjOn a K.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((axv ⟨x,hx⟩).symm.trans (hxy.trans (axv ⟨y,hy⟩)))))
  have himage : g '' sphere (0 : Fin 2 → ℝ) 1 = T.space := by
    rw [hT,← hcA]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hgK (hJs.symm.subset hz),⟨z,hz,(hgv z (hJs.symm.subset hz)).symm⟩⟩
    · rintro ⟨hyK,z,hz,hzy⟩
      exact ⟨z,hz,hai (hgK (hJs.symm.subset hz)) hyK
        ((hgv z (hJs.symm.subset hz)).trans hzy)⟩
  obtain ⟨G,hG,axV⟩ := hg'.akI d3S
  let γ := G.trans (Homeomorph.setCongr himage)
  refine ⟨γ,?_,?_⟩
  · exact ⟨g,hg',fun z => axV z⟩
  · intro z
    change a (G z) = c z
    rw [axV]
    exact hgv z (hJs.symm.subset z.property)
end PoincareMT.aY.dO.Annuli.bw8
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open aht aht.aAr aqN aef
open bgt bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem acnG
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r < 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    (Subtype.val : connectedComponentIn (frontier R) (U.map ((0,0),t)) → X) ⁻¹'
      (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {(t : ℝ)})) ⊆
    closure (Subtype.val ⁻¹'
      (U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR))ᶜ) := by
  have hr : 0 < r := (hρ false).trans (hρr false)
  have hwr : w/2 < r := by
    have hwρ' := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  have kL (b : Bool) : (P b).wR ⊆ (P b).map '' (Disk ×ˢ J) := by
    apply image_mono
    rintro ⟨z,s⟩ ⟨hz,hs⟩
    exact ⟨hz,by linarith [hs.1],by linarith [hs.2]⟩
  have hclosed : Disjoint (P false).wR (P true).wR :=
    hdis.mono (kL false) (kL true)
  obtain ⟨H,hvalue,_,_⟩ := ry3 U hR he hw hr1.le
    P F ρ hρ hρr hwρ hmark amI ahi hclosed
  intro x hx
  obtain ⟨i,z,hz,hzx⟩ := mem_iUnion.mp hx
  have hzt : z.2 = (t : ℝ) := hz.2
  obtain ⟨k,q,hq,abR⟩ := i2j U P hw hwr i hz.1
  have hxt : a0g U P r k (⟨q,hq⟩,t) = (x : X) := by
    change bgv U P k (q,t) = _
    exact (abR t).symm.trans ((congrArg (aOc U (P false) (P true) r w i)
      (show (z.1,(t : ℝ)) = z from Prod.ext rfl hzt.symm)).trans hzx)
  have ahb (l : Option Bool) (p : bRp r l) (u : I)
      (hpx : a0g U P r l (p,u) = (x : X)) : u = t := by
    have hh := (hvalue l p u).trans
      (hpx.trans (hxt.symm.trans (hvalue k ⟨q,hq⟩ t).symm))
    exact congrArg Prod.snd (H.injective (Subtype.ext hh))
  have hcap (b : Bool) (hxb : (x : X) ∈ (P b).agy) :
      x ∈ closure (Subtype.val ⁻¹'
        (U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR))ᶜ) := by
    rw [← nek] at hxb
    obtain ⟨s,hs,p,hp,hpx⟩ : ∃ s : ℝ, (s = -(1/2) ∨ s = 1/2) ∧
        ∃ p ∈ I ×ˢ I, a8t (P b) s p = (x : X) := by
      rcases hxb with hxb | hxb
      · obtain ⟨p,hp,hpx⟩ := hxb
        exact ⟨-(1/2),Or.inl rfl,p,hp,hpx⟩
      · obtain ⟨p,hp,hpx⟩ := hxb
        exact ⟨1/2,Or.inr rfl,p,hp,hpx⟩
    have hsb : s ∈ Icc (-(1/2 : ℝ)) (1/2) := by
      rcases hs with rfl | rfl <;> norm_num
    have hu := ahb (some b) ⟨(p.1,s),hp.1,hsb⟩ ⟨p.2,hp.2⟩ hpx
    have hut : p.2 = (t : ℝ) := congrArg Subtype.val hu
    have dZZ : a40 (P b) ((p.1,s),t) = (x : X) := by
      change a8t (P b) s (p.1,t) = _
      exact (congrArg (a8t (P b) s)
        (show (p.1,(t : ℝ)) = p from Prod.ext rfl hut.symm)).trans hpx
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      Subtype.image_preimage_coe]
    change (x : X) ∈ closure _
    rw [← dZZ]
    convert acnC U hR he hw hr1.le P F ρ hρ hρr
      hwρ hmark amI ahi hdis b hp.1 hs t ht using 1
    rfl
  have aJB : (x : X) ∈ (⋃ a : Bool × Bool, U.map '' panel r (w/2) a) ∪
      ((P false).agy ∪ (P true).agy) := by
    rw [← krK U (P false) (P true) hR he hw hwr hr1.le]
    exact mem_iUnion.mpr ⟨i,z,⟨hz.1,hzt ▸ t.property⟩,hzx⟩
  rcases aJB with ry4 | aLX
  · by_cases ry5 : (x : X) ∈ (P false).wR ∪ (P true).wR
    · have kO := ((i2k U hR he hw hr1.le P F ρ hρ hρr
        hwρ hmark amI ahi).symm.subset ry4).2
      rcases ry5 with biw | biw
      · exact hcap false ((P false).b7A.subset
          ⟨biw,fun h ↦ kO (Or.inl h)⟩)
      · exact hcap true ((P true).b7A.subset
          ⟨biw,fun h ↦ kO (Or.inr h)⟩)
    · obtain ⟨a,p,hp,hpx⟩ := mem_iUnion.mp ry4
      have ayS := gdY (half_pos hw) hwr a hp
      have cvg := b3Q r ayS
      have hu := ahb none ⟨p.1,cvg.1⟩ ⟨p.2,cvg.2⟩ hpx
      have hut : p.2 = (t : ℝ) := congrArg Subtype.val hu
      have dZZ : U.map (p.1,t) = (x : X) :=
        (congrArg U.map (show (p.1,(t : ℝ)) = p from Prod.ext rfl hut.symm)).trans hpx
      have hB : IsClosed ((P false).wR ∪ (P true).wR) :=
        ((P false).brI (by norm_num : (1/2 : ℝ) ≤ 1)).isClosed.union
          ((P true).brI (by norm_num : (1/2 : ℝ) ≤ 1)).isClosed
      exact acnF U hr hr1 t ht ayS.1 hB
        (dZZ ▸ ry5) x dZZ.symm
  · rcases aLX with aLX | aLX
    · exact hcap false aLX
    · exact hcap true aLX
end PoincareMT.aY.dO.Annuli.bw8
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
omit [T2Space X] in
theorem acmY
    (U : af0 e R W S T C D f₀ f₁) (r : ℝ)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b)) (t : I) :
    b3R U r P t ⊆
      ⋃ i, range (fun z => a0g U P r i (z, t)) := by
  rw [ned]
  apply union_subset_union
  · apply image_mono
    rintro z ⟨⟨hx, hy⟩, ht⟩
    exact ⟨⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩, ht⟩
  · apply iUnion_mono
    intro b
    apply image_mono
    rintro z ⟨⟨hx, hs⟩, ht⟩
    exact ⟨⟨hx, by linarith [hs.1], hs.2.le⟩, ht⟩
variable (U : af0 e R W S T C D f₀ f₁)
  (hR : Qe R) (he : j3 e R)
  {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
  {j : Bool → V2 → X}
  (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
  (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
  (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w / ρ b ≤ 1)
  (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
    (P b).map (z, s) = F b (z, (w / ρ b) * s))
  (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
    F side (aCo b t, s) = aIW U r (ρ side) 0 1 side b (s, t))
  (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
    F side (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
include hR he hw hr1 F ρ hρ hρr hwρ hmark amI ahi
theorem ryK
    (t : ℝ) (ht : t = 0 ∨ t = 1) :
    b3R U r P t ⊆
      connectedComponentIn (frontier R) (U.map ((0, 0), t)) := by
  have htI : t ∈ I := by rcases ht with rfl | rfl <;> norm_num
  exact (acmY U r P ⟨t, htI⟩).trans
    (gd4 U hR he hw hr1 P F ρ hρ hρr hwρ
      hmark amI ahi ⟨t, htI⟩ ht)
theorem ryE
    (aDj : connectedComponentIn (frontier R) (U.map ((0, 0), 0)) ≠
      connectedComponentIn (frontier R) (U.map ((0, 0), 1)))
    (t : ℝ) (ht : t = 0 ∨ t = 1) :
    (U.map '' akT r ∪ (P false).acw ∪ (P true).acw) ∩
      connectedComponentIn (frontier R) (U.map ((0, 0), t)) =
        b3R U r P t := by
  have hsplit := acmZ U hR he hw hr1
    P F ρ hρ hρr hwρ hmark amI ahi
  have bBh := ryK U hR he hw hr1
    P F ρ hρ hρr hwρ hmark amI ahi
  ext x
  constructor
  · intro hx
    have hboth := hsplit.subset ⟨hx.1, connectedComponentIn_subset _ _ hx.2⟩
    have hneq (hs : x ∈ connectedComponentIn (frontier R) (U.map ((0, 0), 0)))
        (ht : x ∈ connectedComponentIn (frontier R) (U.map ((0, 0), 1))) : False :=
      aDj ((connectedComponentIn_eq hs).trans (connectedComponentIn_eq ht).symm)
    rcases ht with rfl | rfl
    · exact hboth.elim id (fun h => False.elim (hneq hx.2 (bBh 1 (Or.inr rfl) h)))
    · exact hboth.elim (fun h => False.elim (hneq (bBh 0 (Or.inl rfl) h) hx.2)) id
  · intro hx
    refine ⟨?_, bBh t ht hx⟩
    apply (hsplit.symm.subset ?_).1
    rcases ht with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aaaN :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 1000 ∧
      ∀ (A : l5.{u}) (g : RiemannianMetric 3 A.carrier)
        (C : aKh g), C.cap.epsilon ≤ oB →
        Nonempty (ak4 A A C.carrier C.cap.carrier) := by
  obtain ⟨oB, hpos, cQ, b9n⟩ :=
    PoincareMT.baL.qGx.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro A g C hepsilon
  obtain ⟨_, _, D, _, _⟩ := b9n C.aJb hepsilon
  let U : TopologicalSpace.Opens A.carrier := ⟨C.cap.carrier, C.cap.rO⟩
  let V : TopologicalSpace.Opens A.carrier := ⟨C.iG.carrier, C.iG.rO⟩
  let p : U := ⟨C.cap.j9.center,
    C.cap.aoh
      (C.cap.j9.abQ C.cap.j9.aay)⟩
  have E : ak4 A A (C.cap.carrier ∪ C.iG.carrier) C.cap.carrier :=
    kay (U ⊔ V) U D.symm (D p)
  rw [← C.aCZ_union] at E
  exact ⟨E⟩
theorem aaaO :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 1000 ∧
      ∀ (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
        [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
        (x : azS F T hT) (t : Ico (F.event T hT).kQ T)
        (C : aKh (F.metric t.val)), C.cap.epsilon ≤ oB →
        (F.event T hT).abr t ''
          closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ C.carrier →
        let A := av7 (aN6 F T hT P)
          (azT F T hT P x)
        Nonempty (a4J A) ∧
          Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  obtain ⟨oB, hpos, cQ, acM⟩ :=
    aaaN.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro F T hT _ P x t C hepsilon hsource
  obtain ⟨E⟩ := acM (F.slice t.val) (F.metric t.val) C hepsilon
  have hC : IsOpen C.carrier := by
    rw [C.aCZ_union]
    exact C.cap.rO.union C.iG.rO
  exact aaaP F T hT P x t C.cap hC E hsource
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] bvX.az6
  bvX.aEV bvX.aKT
theorem aabN
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (t : Ico (F.event T hT).kQ T)
    {U : Set (F.slice t.val).carrier}
    (C : aDp .cmQ U)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ U) :
    ∃ n : ℕ, ∃ D : Fin n → l5.{u},
      (∀ j, Qe (univ : Set (D j).carrier)) ∧
      (∀ j, IsConnected (univ : Set (D j).carrier)) ∧
      (∀ j, Nonempty (aYj (D j)) ∨ Nonempty (a4J (D j))) ∧
      Nonempty (aAG D
        (av7 (aN6 F T hT P)
          (azT F T hT P x))) := by
  obtain ⟨y, hU⟩ := C.component
  have C' : aDp .cmQ (connectedComponent y) :=
    hU ▸ C
  let Q := qH7 (F.slice t.val) y C'.bI9
  let d₀ := bM7
    (bYu (eA0 (F.slice t.val) y))
    (bDL (F.slice t.val) y).isOpen isOpen_univ
  let d₁ := iKw (F.slice t.val) y C'.bI9
  let d := d₀.trans d₁.toPartialDiffeomorph
  let e := ((F.event T hT).abr t).toPartialDiffeomorph.trans d
  apply aads F T hT P x Q
    C'.bI9.aZO.some e.toOpenPartialHomeomorph
    e.contMDiffOn_toFun e.contMDiffOn_invFun
  intro z hz
  exact ⟨mem_univ _, hU.subset (hsource ⟨z, hz, rfl⟩), mem_univ _⟩
end PoincareMT.M38
end
