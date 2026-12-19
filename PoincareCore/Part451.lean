/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PoincareCore.Part450
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => IsCompact
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n m : ℕ} {M : Type*} [Qa M] [CompactSpace M] [T2Space M]
  [Qd (Qc ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ovt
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
    (hA : ContinuousOn A.annulus.map S)
    (hH0 : ∀ y, H0 (y + c9) = H0 y + degree)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + degree)
    (dyF : ∀ y, P.circle.quotient (H0 y) = (ad9 y).2)
    (eMO : ∀ y, P.circle.quotient (H1 y) = (agM y).2)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point) (LC : aO g)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Qi B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hsymm : ∀ q v w, B q v w = B q w v) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : Q.charts.Point) (v : E),
      v ∈ range (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : Qh (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ W : ah9 (n := (n + 1) + 1) e axK
          (anB Q q0 ∘ ad9) (anB Q q1 ∘ agM)
          H0 H1 (c9 / circumference) degree,
        A.annulus.anI B modulus ≤ W.annulus.anI B s) :
    ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1
      (csJ A.annulus.map
        ((anB Q q0 ∘ ad9) ∘ A.arz)
        ((anB Q q1 ∘ agM) ∘ A.aBB))
      {p : aW | p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Icc (0 : ℝ) 1} := by
  have hc0 : Qi (e ∘ (anB Q q0 ∘ ad9)) :=
    he.continuous.comp ((csI Q q0).continuous.comp
      axj.continuous)
  have hc1 : Qi (e ∘ (anB Q q1 ∘ agM)) :=
    he.continuous.comp ((csI Q q1).continuous.comp
      aTx.continuous)
  have hp0' : Function.Periodic (anB Q q0 ∘ ad9) c9 :=
    fun x => congrArg (anB Q q0) (hp0 x)
  have hp1' : Function.Periodic (anB Q q1 ∘ agM) c9 :=
    fun x => congrArg (anB Q q1) (hp1 x)
  have hdegree := k7M P.circle (fun x => (ad9 x).2)
    (fun x => congrArg Prod.snd (hp0 x)) H0 hH0 dyF
  have hsm := fKf P Q e (he.of_le (by simp))
    hei.isEmbedding yA axK bb9 A g B hB hb hdiag hmod (ai4 modulus hmod) hA
  apply ugO _ _ _ (hsm.of_le (by simp))
  · intro x hx
    obtain ⟨r, hr, U, hU, heq, htrace⟩ :=
      ovu P Q time ad9 axj
        hp0 a5p q0 he hei yA bb9 A hA hc1 hp1' hH0 hH1 dyF hdegree
        g LC B hB hb hsymm hpos hC atg hdiag hmod ai4 hx
    exact ovv _ _ _ x
      (Real.sqrt_pos.mpr hmod) hr U hU heq htrace
  · intro x hx
    obtain ⟨r, hr, U, hU, heq, htrace⟩ :=
      ugP P Q time agM aTx
        hp1 bku q1 he hei yA bb9 A hA hc0 hp0' hH0 hH1 eMO hdegree
        g LC B hB hb hsymm hpos hC atg hdiag hmod ai4 hx
    exact ugQ _ _ _ x
      (Real.sqrt_pos.mpr hmod) hr U hU heq htrace
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Strip" => Set.preimage (fun p : Plane => p 1) (Ioo (0 : ℝ) 1)
theorem ulN
    {M : Type*} {f : Plane → M} {F : Plane → M}
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = d6v f z)
    {p : Plane} (hp : p ∈ Strip) : (F ∘ caz) p = f p := by
  have hP : c9 ≠ 0 := by unfold c9; positivity
  rw [Function.comp_apply, caz, hdesc _ (by
    change 0 < p 1 + 1
    linarith [hp.1])]
  unfold d6v dmz
  simp only [feu, Prod.fst_add, Prod.snd_add, add_zero,
    add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ hP, one_mul,
    projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1)
      (show p 1 ∈ Icc (0 : ℝ) 1 from ⟨hp.1.le, hp.2.le⟩)]
  congr 1
  ext i
  fin_cases i <;> rfl
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qc ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oxm
    (g : RiemannianMetric n M) {f : Plane → M} {F : Plane → M}
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = d6v f z)
    {p : Plane} (hp : p ∈ Strip) :
    |(fderiv ℝ caz p).det| *
      abV g F (caz p) = abV g f p := by
  rw [← jvb g F
    (ju8.contDiffAt.of_le (by simp))
    (oxg hp)]
  apply cOx
  filter_upwards [(isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous).mem_nhds hp]
    with q hq
  exact ulN hdesc hq
theorem ulO
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    {F : Plane → M}
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = d6v A.map z) :
    IntegrableOn (abV g F) aaP ∧
      (∫ p in aaP, abV g F p) = A.area := by
  have hD (p : Plane) : HasFDerivAt caz
      (fderiv ℝ caz p) p :=
    (ju8.differentiable (by simp) p).hasFDerivAt
  have apo := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    csO (fun p _ => (hD p).hasFDerivWithinAt)
    ju9 (abV g F)
  rw [jva] at apo
  have hAI : IntegrableOn (abV g A.map) bqA :=
    (integrableOn_congr_set_ae ju7).mpr A.a2y
  have hFI : IntegrableOn (abV g F) aaP := by
    apply apo.mpr
    apply hAI.congr_fun _ csO
    intro p hp
    simpa only [smul_eq_mul] using (oxm g hdesc hp.1).symm
  refine ⟨hFI, ?_⟩
  have hi := integral_image_eq_integral_abs_det_fderiv_smul volume
    csO (fun p _ => (hD p).hasFDerivWithinAt)
    ju9 (abV g F)
  rw [jva] at hi
  calc
    (∫ p in aaP, abV g F p) =
        ∫ p in bqA,
          |(fderiv ℝ caz p).det| *
            abV g F (caz p) := by
      simpa only [smul_eq_mul] using hi
    _ = ∫ p in bqA, abV g A.map p :=
      setIntegral_congr_fun csO
        (fun _ hp => oxm g hdesc hp.1)
    _ = A.area := setIntegral_congr_set ju7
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
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M]
  [Qd (Qc ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ul7
    (g : RiemannianMetric n M) (f : Plane → M)
    {U : Set Plane} (hU : IsOpen U) (hf : ContMDiffOn (𝓡 2) (𝓡 n) 1 f U)
    {K : ℝ≥0} {F : Plane → Plane} (hF : LipschitzWith K F)
    (hmaps : MapsTo F pJ U) :
    ∃ L : ℝ≥0, ∀ x y : pJ,
      g.edist (f (F x)) (f (F y)) ≤
        (L : ℝ≥0∞) * ENNReal.ofReal ‖(x : Plane) - y‖ := by
  apply otD g
    (hf.continuousOn.comp hF.continuous.continuousOn hmaps)
  intro p hp
  obtain ⟨C, V, hV, hC⟩ := h6G g
    (hf.contMDiffAt (hU.mem_nhds (hmaps hp)))
  refine ⟨C * K, F ⁻¹' V, hF.continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
  intro y hy z hz
  have hdist : ENNReal.ofReal ‖F y - F z‖ ≤
      (K : ℝ≥0∞) * ENNReal.ofReal ‖y - z‖ := by
    simpa only [edist_dist, dist_eq_norm] using hF y z
  calc
    g.edist (f (F y)) (f (F z)) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖F y - F z‖ :=
      hC (F y) hy (F z) hz
    _ ≤ (C : ℝ≥0∞) * ((K : ℝ≥0∞) * ENNReal.ofReal ‖y - z‖) :=
      mul_le_mul_right hdist _
    _ = ((C * K : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖y - z‖ := by
      rw [ENNReal.coe_mul, mul_assoc]
theorem ul8
    (g : RiemannianMetric n M) (f : Plane → M)
    {U : Set Plane} (hU : IsOpen U) (hf : ContMDiffOn (𝓡 2) (𝓡 n) 1 f U)
    {K : ℝ≥0} {F : Plane → Plane} (hF : LipschitzWith K F)
    (hmaps : MapsTo F pJ U)
    (p8 : ∀ x s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      F (g8 (x + c9) s) = F (g8 x s))
    (aie ajd : aZI)
    (hzero : ∀ x : ℝ,
      F (g8 x 0) = afM (1, aie.map x / c9))
    (hone : ∀ x : ℝ,
      F (g8 x 1) = afM (2, ajd.map x / c9)) :
    ∃ A : agw g
      ((fun x => f (afM (1, x / c9))) ∘ aie.map)
      ((fun x => f (afM (2, x / c9))) ∘ ajd.map),
      EqOn A.map (f ∘ F) pJ := by
  have fq (r : ℝ) (sigma : aZI) :
      Function.Periodic
        ((fun x => f (afM (r, x / c9))) ∘ sigma.map) c9 := by
    intro x
    dsimp only [Function.comp_apply]
    rw [sigma.bz4]
    exact ull f r (sigma.map x)
  obtain ⟨L, hL⟩ := ul7 g f hU hf hF hmaps
  apply k7g g
    (fq 1 aie) (fq 2 ajd) (f ∘ F)
    (hf.continuousOn.comp hF.continuous.continuousOn hmaps)
  · intro s hs
    exact congrArg f (by simpa only [zero_add] using p8 0 s hs)
  · intro x _
    exact congrArg f (hzero x)
  · intro x _
    exact congrArg f (hone x)
  · exact L.coe_nonneg
  · simpa only [ENNReal.ofReal_coe_nnreal, Function.comp_apply] using! hL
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
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qc ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ulU
    (g : RiemannianMetric n M) (f : Plane → M) {r : ℝ} (hr : 0 < r) (p : Plane)
    (hc : r * xZ g f p 0 0 = r⁻¹ * xZ g f p 1 1)
    (ho : xZ g f p 0 1 = 0) :
    aE9 g r f p = abV g f p := by
  let a := xZ g f p 0 0
  let b := xZ g f p 1 1
  have jg : b = r ^ 2 * a := by
    have h := congrArg (fun x : ℝ => r * x) hc
    rw [← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne', one_mul] at h
    nlinarith
  have hdet : Matrix.det (xZ g f p) = (r * a) ^ 2 := by
    rw [Matrix.det_fin_two, d3x g f p 1 0, ho]
    simp only [zero_mul, sub_zero]
    change a * b = (r * a) ^ 2
    rw [jg]
    ring
  have ha : 0 ≤ r * a := mul_nonneg hr.le (bZU g f p 0)
  have aeW : abV g f p = r * a := by
    unfold abV
    rw [hdet, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg ha]
  rw [aeW, aE9, ← hc]
  dsimp only [a]
  ring
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory InnerProductGeometry
open scoped ENNReal Topology
namespace PoincareMT
theorem oDG
    {R : ℝ} (hR : 0 < R) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hangle : angle x y ∈ Ioo (0 : ℝ) Real.pi) :
    volume {z : ℂ | ‖z‖ < R ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z = s • x + t • y} =
        ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal (angle x y) := by
  obtain ⟨E, hEx, hEy⟩ := uD6 hx hy hangle
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at hEy
  have hnx := norm_pos_iff.mpr hx
  have hny := norm_pos_iff.mpr hy
  let v : ℂ := (Real.cos (angle x y) : ℂ) +
    (Real.sin (angle x y) : ℂ) * Complex.I
  change E y = (‖y‖ : ℂ) * v at hEy
  have hcone (z : ℂ) :
      (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z = s • x + t • y) ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ E z = (s : ℂ) + (t : ℂ) * v := by
    constructor
    · rintro ⟨s, t, hs, ht, rfl⟩
      refine ⟨s * ‖x‖, t * ‖y‖, mul_pos hs hnx, mul_pos ht hny, ?_⟩
      rw [map_add, map_smul, map_smul, hEx, hEy]
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    · rintro ⟨s, t, hs, ht, heq⟩
      refine ⟨s / ‖x‖, t / ‖y‖, div_pos hs hnx, div_pos ht hny, ?_⟩
      apply E.injective
      rw [heq, map_add, map_smul, map_smul, hEx, hEy]
      simp only [Complex.real_smul, Complex.ofReal_div]
      have hnx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
      have hny' : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hny.ne'
      field_simp
  let C : Set ℂ := {z | ‖z‖ < R ∧
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z = (s : ℂ) + (t : ℂ) * v}
  have hset : {z : ℂ | ‖z‖ < R ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z = s • x + t • y} = E ⁻¹' C := by
    ext z
    change (‖z‖ < R ∧ _) ↔ (‖E z‖ < R ∧ _)
    rw [E.norm_map, hcone]
  rw [hset, E.measurePreserving.measure_preimage_emb E.toHomeomorph.measurableEmbedding]
  exact uEd hR hangle
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
theorem uMs
    {F : Qb d6 d6}
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F lo a b ua wa ub wb ra rb)
    (p : Fin B.interface.count × Bool) (c : AffineBasis (Fin 3) ℝ Plane)
    (aGe : convexHull ℝ (range c) ⊆ convexHull ℝ (range (B.aa5 p)))
    (hone : ∃ i : Fin 3, convexHull ℝ (range c) ∩
      frontier (convexHull ℝ (range (B.aa5 p))) ⊆
        affineSegment ℝ (B.aa5 p (i.succAbove 0)) (B.aa5 p (i.succAbove 1)))
    (aeu : ∀ i j : Fin 3, B.aa5 p i ∈ convexHull ℝ (range c) →
      B.aa5 p j ∈ convexHull ℝ (range c) → i = j)
    (ahw : ∀ right : Bool, ∃ u v : d6,
      (B.ajE right).map '' Icc (0 : ℝ) 1 = segment ℝ u v)
    (G : Qb Plane d6)
    (d : AffineBasis (Fin 3) ℝ Plane)
    (abZ : convexHull ℝ (range d) ⊆ G.source)
    (j : Fin 3) (u v : d6)
    (ahd : G '' affineSegment ℝ (d (j.succAbove 0)) (d (j.succAbove 1)) = segment ℝ u v)
    (o9 : B.carrier ∩ (G '' convexHull ℝ (range d)) ⊆ B.akV ∪ B.ajW)
    (hcap : B.carrier ∩ (G '' convexHull ℝ (range d)) ⊆
      G '' affineSegment ℝ (d (j.succAbove 0)) (d (j.succAbove 1))) :
    aqX (B.adI p) G c d := by
  classical
  let X := (B.adI p '' convexHull ℝ (range c)) ∩
    (G '' convexHull ℝ (range d))
  have hsource := B.bdy p
  have hcin := aGe.trans hsource
  have bkd : B.adI p '' convexHull ℝ (range c) ⊆ (B.face p).carrier := by
    rw [B.aLP]
    exact image_mono aGe
  have sW : (B.face p).carrier ⊆ B.carrier :=
    fun _ hx => mem_iUnion.mpr ⟨p, hx⟩
  have aYU {x : d6} (hx : x ∈ X) : x ∈ B.carrier :=
    sW (bkd hx.1)
  have cW {x : d6} (hx : x ∈ X) : x ∈ frontier (B.face p).carrier := by
    have uMt := o9 ⟨aYU hx, hx.2⟩
    have a6D : x ∈ frontier B.carrier := B.b9t
      (by
        rcases uMt with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)
    exact ⟨subset_closure (bkd hx.1), fun hi => a6D.2 (interior_mono sW hi)⟩
  have jx2 {x : d6} (hx : x ∈ X)
      {z : Plane} (hz : z ∈ convexHull ℝ (range c)) (hzx : B.adI p z = x) :
      z ∈ frontier (convexHull ℝ (range (B.aa5 p))) := by
    have h := cW hx
    rw [B.c0p] at h
    obtain ⟨w, hw, hwx⟩ := h
    have c0c : w ∈ (B.adI p).source :=
      hsource (((finite_range (B.aa5 p)).isCompact_convexHull ℝ).isClosed.frontier_subset hw)
    exact (B.adI p).injOn (hcin hz) c0c (hzx.trans hwx.symm) ▸ hw
  obtain ⟨i, hi⟩ := hone
  have hleft : X ⊆ B.adI p ''
      affineSegment ℝ (B.aa5 p (i.succAbove 0)) (B.aa5 p (i.succAbove 1)) := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hx.1
    exact ⟨z, hi ⟨hz, jx2 hx hz hzx⟩, hzx⟩
  have hright : X ⊆ G '' affineSegment ℝ (d (j.succAbove 0)) (d (j.succAbove 1)) :=
    fun _ hx => hcap ⟨aYU hx, hx.2⟩
  by_cases aeG : ∃ right : Bool,
      p = (if right then (B.agp, false) else (B.agr, true)) ∧
        i = (if right then 0 else 2)
  · obtain ⟨right, hp, hi⟩ := aeG
    obtain ⟨s, t, j8⟩ := ahw right
    have u6 : B.adI p ''
        affineSegment ℝ (B.aa5 p (i.succAbove 0)) (B.aa5 p (i.succAbove 1)) =
          (B.ajE right).map '' Icc (0 : ℝ) 1 := by
      rw [← Euler.b9v, ← image_comp, ← B.ckQ]
      subst p
      subst i
      cases right <;> rfl
    exact uMu (B.adI p) G
      (B.aa5 p) c d hsource aGe abZ i j s t u v
      (u6.trans j8).subset ahd hleft hright
  · have aij : X ⊆ range (fun k : Fin 3 => B.adI p (B.aa5 p k)) := by
      intro x hx
      apply uMv B p i
        (fun right h => aeG ⟨right, h⟩)
      refine ⟨?_, o9 ⟨aYU hx, hx.2⟩⟩
      rw [B.ckQ, image_comp, Euler.b9v]
      exact hleft hx
    have hpoint : X.Subsingleton := by
      intro x hx y hy
      obtain ⟨k, hk⟩ := aij hx
      obtain ⟨l, hl⟩ := aij hy
      have hmem {z : d6} (hz : z ∈ X) (k : Fin 3)
          (hk : B.adI p (B.aa5 p k) = z) :
          B.aa5 p k ∈ convexHull ℝ (range c) := by
        obtain ⟨w, hw, hwz⟩ := hz.1
        have he := (B.adI p).injOn
          (hsource (subset_convexHull ℝ _ (mem_range_self k))) (hcin hw) (hk.trans hwz.symm)
        exact he.symm ▸ hw
      have hkl := aeu k l (hmem hx k hk) (hmem hy l hl)
      exact hk.symm.trans (hkl ▸ hl)
    by_cases hne : X.Nonempty
    · obtain ⟨x, hx⟩ := hne
      apply aqX.point x
      · obtain ⟨z, hz, hzx⟩ := hx.1
        refine ⟨z, ⟨subset_closure hz, ?_⟩, hzx⟩
        intro hzi
        exact (jx2 hx hz hzx).2 (interior_mono aGe hzi)
      · exact image_mono (Euler.hr5 d j) (hright hx)
      · intro y hy
        exact mem_singleton_iff.mpr (hpoint hy hx)
    · exact aqX.disjoint
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne))
theorem oHi
    {F : Qb d6 d6}
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F lo a b ua wa ub wb ra rb)
    (ahw : ∀ right : Bool, ∃ u v : d6,
      (B.ajE right).map '' Icc (0 : ℝ) 1 = segment ℝ u v)
    {J : Type*} (G : J → Qb Plane d6)
    (d : J → AffineBasis (Fin 3) ℝ Plane)
    (abZ : ∀ j, convexHull ℝ (range (d j)) ⊆ (G j).source)
    (k : J → Fin 3) (u v : J → d6)
    (ahd : ∀ j, G j '' affineSegment ℝ (d j ((k j).succAbove 0))
      (d j ((k j).succAbove 1)) = segment ℝ (u j) (v j))
    (o9 : ∀ j, B.carrier ∩ (G j '' convexHull ℝ (range (d j))) ⊆
      B.akV ∪ B.ajW)
    (hcap : ∀ j, B.carrier ∩ (G j '' convexHull ℝ (range (d j))) ⊆
      G j '' affineSegment ℝ (d j ((k j).succAbove 0)) (d j ((k j).succAbove 1))) :
    ∃ M : (Fin B.interface.count × Bool) → vE,
      (∀ p, (M p).tobzA.support = convexHull ℝ (range (B.aa5 p))) ∧
      (∀ p, (M p).tobzA.caI
        (vE.single (B.aa5 p) (B.aa5 p).ind).tobzA) ∧
      ∀ p (t : (M p).Triangle) j,
        aqX (B.adI p) (G j)
          (acE (M p) t) (d j) := by
  classical
  choose M hsupport iaI hone aeu using fun p : Fin B.interface.count × Bool =>
    uLv (B.aa5 p)
  refine ⟨M, hsupport, iaI, ?_⟩
  intro p t j
  have o7 : (M p).azs t.1 =
      convexHull ℝ (range (acE (M p) t)) := by
    rw [vE.azs, aJD]
  apply uMs B p (acE (M p) t)
    ?_ ?_ ?_ ahw (G j) (d j) (abZ j) (k j) (u j) (v j)
    (ahd j) (o9 j) (hcap j)
  · rw [← hsupport p]
    exact aMZ (M p) t
  · simpa only [o7] using hone p t
  · simpa only [o7] using aeu p t
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uKZ
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, ContDiff ℝ ∞ (gamma e))
    (hs : Qi sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e)))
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
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (acX : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma e t + z • ajJ (deriv (gamma e) t) ∈ U)
    (C : bFA gamma sigma T S U) :
    ∃ b : Bool → ℝ, Nonempty (eNN C b) := by
  classical
  obtain ⟨b, hb, o8, P, _, bWL⟩ := uKM
    gamma sigma T hg hs hT hS oM hinj hjoin hreg aks hab has hbs
    (l7 false) hU hV hUV cW hfV (acX false) C
  have hrest (e : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (T e)) :
      gamma e t ∉ gamma (!e) '' Icc 0 (T (!e)) ∪ sigma '' Icc 0 S := by
    cases e
    · rintro (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
      · exact ht.2.ne (hab t (Ioo_subset_Icc_self ht) y hy he.symm).1
      · exact ht.1.ne' (has t (Ioo_subset_Icc_self ht) y hy he.symm).1
    · rintro (⟨x, hx, he⟩ | ⟨y, hy, he⟩)
      · exact ht.1.ne' (hab x hx t (Ioo_subset_Icc_self ht) he).2
      · exact ht.2.ne (hbs t (Ioo_subset_Icc_self ht) y hy he.symm).1
  have hpK : gamma false (T false) ∉ sigma '' Icc 0 S := by
    rintro ⟨y, hy, he⟩
    exact (hT false).ne' (has (T false) ⟨(hT false).le, le_rfl⟩ y hy he.symm).1
  obtain ⟨delta, hdelta, ake⟩ := uGV gamma T b hg hb
    oM hinj hjoin hreg aks hab l7 (isCompact_Icc.image hs) hpK
    (fun e t ht h => hrest e t ht (Or.inr h)) hU hV hUV cW hfV P
  have htip (e : Bool) : (C.radius e, (0 : ℝ)) ∈ (C.chart e).source := by
    simpa only [awP, if_true, Prod.fst_zero, Prod.snd_zero,
      zero_add, one_mul, add_zero] using
      (C.d7g e (true, true) (C.radius e) ⟨(C.radius_pos e).le, le_rfl⟩).1
  obtain ⟨E, uK5, eHA, _, apq⟩ := uKH
    gamma sigma T C.radius b hg hs hT hS hdelta C.radius_pos C.cHP hb o8
    hinj l7 hjoin hab has hbs hU hV hUV cW hfV acX
    C.chart C.cap C.positive
    (fun e i => ⟨C.erR e i, C.erS e i, C.cHO e i,
      C.dQv e i, C.dQw e i, C.erT e i, C.erU e i⟩)
    C.c0e htip P.frame P.graph P.left P.right
    (fun e => ((P.frame e).symm P.direction).1)
    (fun e => ((P.frame e).symm P.direction).2)
    (fun e => ((P.frame e).symm P.direction).1)
    (fun e => ((P.frame e).symm P.direction).2)
    (fun e => if e then P.d68 else P.cfV)
    (fun e => if e then P.cfW else P.d68)
    P.increasing P.rE P.uHw P.tangent
    (by
      intro e
      simpa only [Prod.eta, ContinuousLinearEquiv.apply_symm_apply, ite_self] using
        P.transverse e)
    P.dAN P.cQP C.occupied bWL
    (fun e => (C.b5F e).subset)
    (fun e => ⟨C.neighborhood e, C.a5x e, C.aKG e, C.gv1 e⟩)
  choose hell cQ uK6 hdir oGI _ abZ kS hcover using uK5
  have aEn (e : Bool) :
      (E e).length * (if e then P.cfW else P.cfV) < delta := by
    cases e <;> exact cQ _
  have ffq (e : Bool) : (E e).direction (b e) =
      (if e then P.cfW else P.cfV) • P.direction := by
    cases e
    · simpa only [Prod.eta, ContinuousLinearEquiv.apply_symm_apply,
        Bool.false_eq_true, if_false, if_true] using hdir false
    · simpa only [Prod.eta, ContinuousLinearEquiv.apply_symm_apply,
        Bool.false_eq_true, if_false, if_true] using hdir true
  have hleft : (E false).length * P.cfV ∈ Ioo (0 : ℝ) delta :=
    ⟨mul_pos (E false).length_pos (P.oFs false), aEn false⟩
  have hright : (E true).length * P.cfW ∈ Ioo (0 : ℝ) delta :=
    ⟨mul_pos (E true).length_pos (P.oFs true), aEn true⟩
  obtain ⟨Q, ldQ, hQl, _, hQr, _, a1B, iaJ, fLU⟩ :=
    ake _ hleft (delta / 2) ⟨half_pos hdelta, half_lt_self hdelta⟩ _ hright
  have ctc (e : Bool) : C.carrier e ⊆ C.carrier false ∪ C.carrier true := by
    cases e
    · exact subset_union_left
    · exact subset_union_right
  have hCP (e : Bool) : Disjoint (C.carrier e)
      ((P.rE e).carrier ∪ (P.rE (!e)).carrier) := by
    apply disjoint_left.mpr
    rintro p hpC (hp | hp)
    · exact bWL e hp (Or.inl (ctc e hpC))
    · exact bWL (!e) hp (Or.inl (ctc e hpC))
  have dm3 (e : Bool) := uGY P Q e (E e)
    (hell e) (by cases e <;> rfl)
    (by cases e <;> exact ffq _) ldQ
    (by
      cases e
      · exact hQl
      · exact hQr)
    (by cases e <;> exact oGI _) (hCP e) a1B (iaJ e) (kS e)
  have j8 (e : Bool) :
      (if e then (Q.rE e).ajW else (Q.rE e).akV) =
        segment ℝ (gamma e (b e)) (gamma e (b e) + (E e).length • (E e).direction (b e)) := by
    cases e <;> exact (dm3 _).1
  have arA (e : Bool) : frontier U = gamma e '' Icc 0 (T e) ∪
      (gamma (!e) '' Icc 0 (T (!e)) ∪ sigma '' Icc 0 S) := by
    cases e
    · change frontier U = gamma false '' Icc 0 (T false) ∪
        (gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
      exact cW.trans (union_assoc _ _ _)
    · change frontier U = gamma true '' Icc 0 (T true) ∪
        (gamma false '' Icc 0 (T false) ∪ sigma '' Icc 0 S)
      rw [cW]
      ac_rfl
  let R := (C.carrier false ∪ C.carrier true) ∪ ffh E Q
  have uK7 (e : Bool) : C.carrier e ⊆ R := (ctc e).trans subset_union_left
  have oGJ (e : Bool) : (⋃ i, ((E e).rE i).carrier) ⊆ R :=
    fun _ hp => Or.inr (mem_iUnion.mpr ⟨e, Or.inl hp⟩)
  have lfJ (e : Bool) : (Q.rE e).carrier ⊆ R :=
    fun _ hp => Or.inr (mem_iUnion.mpr ⟨e, Or.inr hp⟩)
  have fLV (e : Bool) : ∃ W : Set d6, IsOpen W ∧
      gamma e (b e) ∈ W ∧ W ∩ closure U ⊆ R := by
    have ha : 0 < (if e then b e else C.radius e) := by
      cases e
      · exact C.radius_pos false
      · exact (hb true).1
    have hd : (if e then T e - C.radius e else b e) < T e := by
      cases e
      · exact (hb false).2
      · exact sub_lt_self _ (C.radius_pos true)
    have jG : (Q.rE e).akz ⊆ gamma e '' Icc 0 (T e) := by
      rw [Q.dAN]
      cases e
      · exact image_mono (Icc_subset_Icc (hb false).1.le le_rfl)
      · exact image_mono (Icc_subset_Icc le_rfl (hb true).2.le)
    obtain ⟨W, hW, hpW, hcov⟩ := uK8 (hg e) ha hd
      (hinj e) (l7 e)
      ((isCompact_Icc.image (hg (!e)).continuous).union (isCompact_Icc.image hs))
      (hrest e) hU hV hUV (arA e) hfV (E e) e (Q.rE e)
      (by cases e <;> exact Q.uHx _)
      (dm3 e).1 (fun i => ((dm3 e).2 i).2.1) jG (Q.occupied e)
    refine ⟨W, hW, ?_, hcov.trans (union_subset (oGJ e) (lfJ e))⟩
    cases e <;> exact hpW
  have oGK (e : Bool) (p : ℝ)
      (hp : p ∈ if e then Ioc (b e) (T e) else Ico 0 (b e)) :
      ∃ W : Set d6, IsOpen W ∧ gamma e p ∈ W ∧ W ∩ closure U ⊆ R := by
    obtain ⟨W, hW, hpW, hcov⟩ := hcover e p hp
    exact ⟨W, hW, hpW, hcov.trans (union_subset (uK7 e) (oGJ e))⟩
  have oGL (e : Bool) (p : ℝ)
      (hp : p ∈ if e then Ico 0 (b e) else Ioc (b e) (T e)) :
      ∃ W : Set d6, IsOpen W ∧ gamma e p ∈ W ∧ W ∩ closure U ⊆ R := by
    obtain ⟨W, hW, hpW, hcov⟩ := fLU e p hp
    exact ⟨W, hW, hpW, hcov.trans (union_subset (lfJ false) (lfJ true))⟩
  refine ⟨b, ⟨{
    aJb := hb
    chain := E
    patch := Q
    uGT := uK6
    uGU := oGI
    ldK := ?_
    dAG := ?_
    ldL := ?_
    oFd := fun e i => ((dm3 e).2 i).2.2
    oFe := j8
    ldM := ?_
    ldN := eHA
    oFf := ?_
    covered := ?_ }⟩⟩
  · intro e i
    exact (disjoint_left.mpr fun _ hp => abZ e i hp).symm
  · intro e i
    cases e <;> exact ((dm3 _).2 i).1
  · intro e i
    cases e <;> exact ((dm3 _).2 i).2.1
  · intro e f
    exact disjoint_left.mpr fun _ hpC hpQ =>
      bWL f (a1B f hpQ) (Or.inl (ctc e hpC))
  · apply disjoint_left.mpr
    intro p hpS hp
    obtain ⟨e, hp⟩ := mem_iUnion.mp hp
    rcases hp with hpE | hpQ
    · cases e
      · exact apq hpS (Or.inl hpE)
      · exact apq hpS (Or.inr hpE)
    · exact bWL e (a1B e hpQ) (Or.inr hpS)
  · intro e p hp
    cases e
    · rcases lt_trichotomy p (b false) with hlt | heq | hgt
      · exact oGK false p ⟨hp.1, hlt⟩
      · simpa only [heq] using fLV false
      · exact oGL false p ⟨hgt, hp.2⟩
    · rcases lt_trichotomy p (b true) with hlt | heq | hgt
      · exact oGL true p ⟨hp.1, hlt⟩
      · simpa only [heq] using fLV true
      · exact oGK true p ⟨hgt, hp.2⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
structure b0U
    {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
    (C : dQC base alpha beta D A B U) where
  bWN : dam C (fun e => if e then 1 else 0) base D
  a7B : dam C (fun e => if e then 2 else 0) alpha A
  a7C : dam C (fun e => if e then 2 else 1) beta B
  lgy : Disjoint bWN.bands (C.carrier 2)
  lgz : Disjoint a7B.bands (C.carrier 1)
  lgA : Disjoint a7C.bands (C.carrier 0)
  oHF : Disjoint bWN.bands a7B.bands
  oHG : Disjoint bWN.bands a7C.bands
  oHH : Disjoint a7B.bands a7C.bands
namespace b0U
variable {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
  {C : dQC base alpha beta D A B U} (P : b0U C)
abbrev carrier : Set d6 :=
  (⋃ j, C.carrier j) ∪ (P.bWN.bands ∪ (P.a7B.bands ∪ P.a7C.bands))
theorem occupied : P.carrier ⊆ closure U :=
  union_subset (iUnion_subset C.occupied) (union_subset P.bWN.lcI
    (union_subset P.a7B.lcI P.a7C.lcI))
theorem iaz
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B)) :
    ∀ p ∈ frontier U, ∃ W : Set d6, IsOpen W ∧ p ∈ W ∧
      W ∩ closure U ⊆ P.carrier := by
  have hcap (j : Fin 3) : C.carrier j ⊆ P.carrier :=
    (subset_iUnion (fun k => C.carrier k) j).trans subset_union_left
  intro p hp
  rw [cW] at hp
  rcases hp with ⟨t, ht, rfl⟩ | (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · obtain ⟨W, hW, hpW, hcov⟩ := P.bWN.covered t ht
    exact ⟨W, hW, hpW, hcov.trans (union_subset (union_subset (hcap 0) (hcap 1))
      (subset_union_left.trans subset_union_right))⟩
  · obtain ⟨W, hW, hpW, hcov⟩ := P.a7B.covered t ht
    exact ⟨W, hW, hpW, hcov.trans (union_subset (union_subset (hcap 0) (hcap 2))
      (subset_union_left.trans (subset_union_right.trans subset_union_right)))⟩
  · obtain ⟨W, hW, hpW, hcov⟩ := P.a7C.covered t ht
    exact ⟨W, hW, hpW, hcov.trans (union_subset (union_subset (hcap 1) (hcap 2))
      (subset_union_right.trans (subset_union_right.trans subset_union_right)))⟩
end b0U
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem wa6
    (P : aXn.{u}) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M),
        ¬ aWx K → Qf (univ : Set M) →
        (∀ x : M, au4 (K.flow.metric 0) univ <
          D * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)) →
        Nonempty (fjE K C) := by
  obtain ⟨C, hC, apj⟩ := wa7 P hD
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aLq hcompact hdiam
  exact apj K aLq hcompact
    (P.jKN K hcompact aLq) hdiam
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aFB.Positive
variable {M : Type u} [Qa M]
  [Qd (Qc ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {delta D R : ℝ}
structure cJb (G : a9e K S delta D R) (epsilon : ℝ) where
  epsilon_pos : 0 < epsilon
  source : d9 (K.flow.metric 0)
  pa9 : source.epsilon = delta
  pbl : source.carrier = G.b9.adU.carrier
  eSc : source.lK = G.b9.adU.lK
  v8h : source.connection = K.flow.connection 0
  pba : source.scale = G.b9.adU.scale
  gCR : ∀ y ∈ source.carrier,
    y ∈ closure G.inside ↔ (source.dD y).2 ≤ 0
  a : ℝ
  b : ℝ
  im7 : a ∈ Icc (4 / 5) (6 / 5)
  pbm : b ∈ Icc (4 / 5) (6 / 5)
  jKm : 2 * a * epsilon⁻¹ < source.epsilon⁻¹
  boundary : d9 (K.flow.metric 0)
  a5K : d9 (K.flow.metric 0)
  lC6 : boundary.epsilon = epsilon
  pbg : a5K.epsilon = epsilon
  pbi : boundary.connection = K.flow.connection 0
  pbh : a5K.connection = K.flow.connection 0
  bLg : boundary.carrier = source.region (-b * epsilon⁻¹) (b * epsilon⁻¹)
  im8 : a5K.carrier = source.region 0 (2 * a * epsilon⁻¹)
  aa4 : boundary.lK = source.lK
  pbn : a5K.dD =
    bF2.dDk a (a * epsilon⁻¹) ∘ source.dD
namespace cJb
variable {G : a9e K S delta D R} {epsilon : ℝ} (H : cJb G epsilon)
def carrier : Set M := G.inside ∪ H.source.region (-H.source.epsilon⁻¹) (2 * H.a * epsilon⁻¹)
theorem fSF : 0 < 2 * H.a * epsilon⁻¹ := by
  have ha : 0 < H.a := by linarith [H.im7.1]
  exact mul_pos (mul_pos (by norm_num) ha) (inv_pos.mpr H.epsilon_pos)
theorem c1g : H.carrier ⊆ G.inside ∪ G.b9.adU.carrier := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr (H.pbl ▸ hx.1)
theorem rO : IsOpen H.carrier := G.cl3.union (H.source.a5F _ _)
theorem pbp : Qf (closure H.carrier) := by
  obtain ⟨F, hF, _, _⟩ := G.pbq H.source H.eSc
    H.gCR H.fSF H.jKm
  change IsCompact (closure (G.inside ∪ H.source.region _ _))
  rw [← hF]
  have hcl : F '' closure G.inside = closure (F '' G.inside) :=
    F.toHomeomorph.image_closure _
  rw [← hcl]
  exact G.gCN.image F.continuous
theorem aoY : H.boundary.carrier ⊆ H.carrier := by
  intro x hx
  have hxN := H.bLg ▸ hx
  apply Or.inr
  refine ⟨hxN.1, (H.source.aa3 x hxN.1).2.1, ?_⟩
  have hb : H.b < 2 * H.a := by linarith [H.im7.1, H.pbm.2]
  exact hxN.2.2.trans (mul_lt_mul_of_pos_right hb (inv_pos.mpr H.epsilon_pos))
theorem eSd : H.a5K.carrier ⊆ H.carrier := by
  intro x hx
  have hxN := H.im8 ▸ hx
  exact Or.inr ⟨hxN.1, (H.source.aa3 x hxN.1).2.1, hxN.2.2⟩
theorem v8d (p : akp) :
    Nonempty (aRl .euclidean p H.carrier) :=
  G.v8i H.source H.eSc H.gCR
    H.fSF H.jKm p
theorem im6 (hle : delta ≤ epsilon) (kF : epsilon < 1 / 2)
    (x : M) (hx : x ∉ G.inside) : ∃ N : amh K 0 epsilon, N.center = x := by
  obtain ⟨N, hN⟩ := G.im6 x (fun hi => hx (interior_subset hi).1)
  exact ⟨jKc N hle kF, hN⟩
end cJb
theorem pbj {epsilon : ℝ}
    (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 200) :
    ∃ a2X : ℝ, 0 < a2X ∧ a2X ≤ epsilon / 4 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qg M] [BorelSpace M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
        {K : oz 3 M}
        {S : RiemannianMetric.aHG (K.flow.metric 0)} {delta D R : ℝ},
        (G : a9e K S delta D R) → delta ≤ a2X →
          Nonempty (cJb G epsilon) := by
  obtain ⟨a2X, hd, hde, aHH⟩ := v7N.{u} he aZV
  refine ⟨a2X, hd, hde, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S delta D R G hdelta
  obtain ⟨N, hNe, hNc, hNs, hND, bSY, ju⟩ := G.pbr
  obtain ⟨q⟩ : Nonempty aZ := inferInstance
  obtain ⟨a, b, B, E, ha, hb, hBe, hEe, hBD, hED, _, _, hBc, hEc, hBs, _, hEi⟩ :=
    aHH N (hNe.trans_le hdelta) q
  have hi : (epsilon / 4)⁻¹ = 4 * epsilon⁻¹ := by field_simp
  have emR : 4 * epsilon⁻¹ ≤ N.epsilon⁻¹ := by
    rw [← hi]
    exact (inv_le_inv₀ (by positivity) N.epsilon_pos).mpr
      (hNe.trans_le (hdelta.trans hde))
  have o9 : 2 * a * epsilon⁻¹ < N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right ha.2 (inv_pos.mpr he).le
    linarith [inv_pos.mpr he]
  exact ⟨{ epsilon_pos := he
           source := N
           pa9 := hNe
           pbl := hNc
           eSc := hNs
           v8h := hND
           pba := bSY
           gCR := ju
           a := a
           b := b
           im7 := ha
           pbm := hb
           jKm := o9
           boundary := B
           a5K := E
           lC6 := hBe
           pbg := hEe
           pbi := hBD.trans hND
           pbh := hED.trans hND
           bLg := hBc
           im8 := hEc
           aa4 := hBs
           pbn := hEi }⟩
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
private theorem vpS
    {M : Type u} [Qa M]
    [Qd (Qc ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (Q : ℝ) (hQ : 0 < Q)
    {U : Set M} {p q : M} :
    adk (M13.ado g Q hQ) U p q =
      ENNReal.ofReal (Real.sqrt Q) * adk g U p q := by
  let h : RiemannianMetric 3 M := M13.ado g Q hQ
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt Q)
  have hc0 : c ≠ 0 := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ) |>.ne'
  have hct : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  change adk (M13.ado g Q hQ) U p q =
    c * adk g U p q
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hdist : adk g U p q < r / c :=
      (ENNReal.lt_div_iff_mul_lt (.inl hc0) (.inl hct)).mpr (by
        simpa [mul_comm] using hr)
    obtain ⟨γ, hγ0, hγ1, hγ, hγU, caR⟩ :=
      dRK g hdist
    have jg := M13.dkN g h
      (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
      (M13.aNS g Q hQ) γ 0 1 hγ
    change h.pathELength γ 0 1 =
      c * g.pathELength γ 0 1 at jg
    have hle := bIS
      h zero_le_one hγ hγU
    rw [hγ0, hγ1] at hle
    exact (calc
      adk h U p q ≤ h.pathELength γ 0 1 := hle
      _ = c * g.pathELength γ 0 1 := jg
      _ < r := ENNReal.mul_lt_of_lt_div' caR).le
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨γ, hγ0, hγ1, hγ, hγU, caR⟩ :=
      dRK h hr
    have jg := M13.dkN g h
      (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
      (M13.aNS g Q hQ) γ 0 1 hγ
    change h.pathELength γ 0 1 =
      c * g.pathELength γ 0 1 at jg
    have hle := bIS g zero_le_one hγ hγU
    rw [hγ0, hγ1] at hle
    exact (calc
      c * adk g U p q ≤ c * g.pathELength γ 0 1 :=
        by simpa only [mul_comm] using (mul_le_mul_left hle c)
      _ = h.pathELength γ 0 1 := jg.symm
      _ < r := caR).le
theorem ifS (H : adv E) (k : ℕ)
    (U : Set ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier)
    (p q : ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier) :
    adk (H.aBk k) U p q =
      ENNReal.ofReal (Real.sqrt ((E (k + H.shift)).flow.scalar
        ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩)) *
        adk ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
          U p q :=
  vpS _ _ (H.aez k)
theorem vlW
    (H : adv E) (k : ℕ) :
    (H.aBk k).pathELength (H.segment k).path 0 1 ≠ ⊤ ∧
      (H.aBk k).pathELength (H.segment k).path 0 1 =
        adk (H.aBk k)
          (H.segment k).aGk.carrier
          ((H.segment k).path 0) ((H.segment k).path 1) := by
  let S := H.segment k
  let g := (E (k + H.shift)).flow.metric (E (k + H.shift)).time
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hnorm := M13.dkN g (H.aBk k)
    (Diffeomorph.refl (𝓡 3) _ ∞) Q (H.aez k)
    (M13.aNS g Q (H.aez k)) S.path 0 1
    S.byp
  change (H.aBk k).pathELength S.path 0 1 =
    ENNReal.ofReal (Real.sqrt Q) * g.pathELength S.path 0 1 at hnorm
  constructor
  · rw [hnorm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top S.aGk.etP
  · rw [hnorm, H.ifS]
    rw [S.aGk.minimizing]
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vjN (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ (T : aqf S) (K : nJ (E.flow.metric E.time)),
          K.epsilon = epsilon → K.aan ≤ C →
          Disjoint K.vQ (T.aeb : Set _) := by
  obtain ⟨bg9, hCpos, _, kS⟩ := vjO.{u}
  obtain ⟨bPd, am1, fOQ, adr⟩ := vjP P
  obtain ⟨baE, bbN, _, bbG⟩ := vjQ.{u}
  let l8 := min bg9 (min bPd baE)
  refine ⟨l8, lt_min hCpos (lt_min am1 bbN),
    ((min_le_right _ _).trans (min_le_left _ _)).trans fOQ, ?_⟩
  intro epsilon C A D₀ D E S hQ cQ T K hepsilon hKC
  have hεC : epsilon ≤ bg9 := cQ.trans (min_le_left _ _)
  have hεB : epsilon ≤ bPd :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεG : epsilon ≤ baE :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  apply disjoint_left.mpr
  intro x hxK hxT
  obtain ⟨⟨z, hzT, hzK⟩, kO⟩ := kS E S hQ hεC T K hepsilon hKC x hxT hxK
  obtain ⟨N, hN, hzN⟩ := T.fOR hzT
  obtain ⟨W, t, ht, hWε, hcenter, hWU, hzero, hone, hzW, mJ⟩ :=
    adr E S hQ hεB N hN z hzN
  obtain ⟨v, hv, hvK⟩ := bbG (E.flow.slice E.time).carrier
    (E.flow.metric E.time) (E.flow.connection E.time) K W
    (by rw [hepsilon]; exact hεG) (by rw [hWε]; exact hεG)
    S.aGk.carrier hWU ht.1 ht.2 S.byp S.aGk.cmc
    S.aGk.minimizing hcenter hzero hone z hzK hzW mJ
  exact disjoint_left.mp kO (K.ln8 hvK)
    (mem_image_of_mem S.path ⟨hv.1.le, hv.2.le⟩)
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vka :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E),
        epsilon ≤ l8 →
        ∃ T : ∀ k, aqf (H.segment k),
          ∃ A₁ : ℝ, 0 < A₁ ∧ (4 * max C 2)⁻¹ * epsilon⁻¹ / 8 ≤ A₁ ∧
            A₁ ≤ A + 2 * bhq epsilon C ∧
            (∀ r < A₁, iG.cAR
              (fun k x => ((H.aAj T k).edist (H.aGj T k) x).toReal)
              (fun k x => (H.bCP T k).aF x) r) ∧
            ∃ φ : ℕ → ℕ, StrictMono φ ∧
              ∃ x : ∀ j, (T (φ j)).aeb, ∀ j,
                ((H.aAj T (φ j)).edist (H.aGj T (φ j)) (x j)).toReal <
                    A₁ + 1 / ((j : ℝ) + 1) ∧
                  (j : ℝ) < (H.bCP T (φ j)).aF (x j) := by
  obtain ⟨byq, aIi, dL7, hT⟩ := vjM.{u}
  obtain ⟨bPd, am1, _, hB⟩ := vj1.{u}
  refine ⟨min byq bPd, lt_min aIi am1,
    (min_le_left _ _).trans dL7, ?_⟩
  intro epsilon C A E H cQ
  obtain ⟨T⟩ := hT H (cQ.trans (min_le_left _ _))
  obtain ⟨hr₀, hbound⟩ := hB H T (cQ.trans (min_le_right _ _))
  let d : ∀ k, (T k).aeb → ℝ :=
    fun k x => ((H.aAj T k).edist (H.aGj T k) x).toReal
  let q : ∀ k, (T k).aeb → ℝ :=
    fun k x => (H.bCP T k).aF x
  have hlocal : iG.cAR d q
      ((4 * max C 2)⁻¹ * epsilon⁻¹ / 8) := by
    refine ⟨32 * (max C 2) ^ 2, Eventually.of_forall ?_⟩
    intro k x hx
    apply hbound k x
    change (H.aAj T k).edist (H.aGj T k) x < _
    have h := (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hx
    simpa only [d, ENNReal.ofReal_toReal (H.ePX T k _ _)] using h
  have tW : ∀ K : ℝ, ∃ᶠ k in atTop, ∃ x : (T k).aeb,
      d k x < A + 2 * bhq epsilon C ∧ K < q k x := by
    intro K
    have hq := (H.oTT T).eventually (eventually_gt_atTop K)
    apply (hq.mono ?_).frequently
    intro k hk
    exact ⟨H.etG T k,
      ENNReal.toReal_lt_of_lt_ofReal (H.vj0 T k), hk⟩
  obtain ⟨A₁, hA₁, hAL, hinterior, φ, hφ, x, hx⟩ :=
    iG.vkb d q hr₀ hlocal tW
  have hbase : (4 * max C 2)⁻¹ * epsilon⁻¹ / 8 ≤ A₁ := by
    by_contra hnot
    have hAr := lt_of_not_ge hnot
    obtain ⟨K, hK⟩ := hlocal
    have cQ : ∀ᶠ j : ℕ in atTop,
        A₁ + 1 / ((j : ℝ) + 1) < (4 * max C 2)⁻¹ * epsilon⁻¹ / 8 := by
      have ht : Tendsto (fun j : ℕ => A₁ + 1 / ((j : ℝ) + 1))
          atTop (𝓝 A₁) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := A₁)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ht.eventually (gt_mem_nhds hAr)
    have abo : ∀ᶠ j : ℕ in atTop, K < (j : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop K)
    obtain ⟨j, hk, hs, hl⟩ :=
      ((hφ.tendsto_atTop.eventually hK).and (cQ.and abo)).exists
    exact (not_lt_of_ge (hk (x j) ((hx j).1.trans hs))) (hl.trans (hx j).2)
  exact ⟨T, A₁, hA₁, hbase, hAL, hinterior, φ, hφ, x, hx⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal BigOperators
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
def baG (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) (i : ℤ) : ℝ :=
  Real.sqrt ((E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) *
      ((T k).list.node i).2.scale
variable (H : adv E)
  (T : ∀ k, aqf (H.segment k)) (k : ℕ)
theorem gyB (i : ℤ) : 0 < H.baG T k i :=
  mul_pos (Real.sqrt_pos.mpr (H.aez k)) ((T k).list.node i).2.iO
theorem oTL {i : ℤ} (hi : i ∈ (T k).list.active) :
    H.baG T k i ≤ (4 * max C 2)⁻¹ := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  let N := ((T k).list.node i).2
  have hQ : 0 < Q := H.aez k
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have sW := ((H.segment k).gyC ((T k).list.node i).1
    ((T k).list.dRB hi)).1
  rw [(T k).list.fhp hi] at sW
  have jg := iG.c0X N
    ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
  have aek : (Real.sqrt Q * N.scale * (4 * max C 2)) ^ 2 ≤ 1 := by
    calc
      _ = N.scale ^ 2 * (16 * (max C 2) ^ 2 * Q) := by
        simp only [mul_pow, Real.sq_sqrt hQ.le]
        ring
      _ ≤ N.scale ^ 2 * (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, N.center⟩ :=
        mul_le_mul_of_nonneg_left sW (sq_nonneg _)
      _ = 1 := jg
  have ad7 : Real.sqrt Q * N.scale * (4 * max C 2) ≤ 1 := by
    nlinarith only [aek, sq_nonneg (Real.sqrt Q * N.scale * (4 * max C 2) - 1)]
  change Real.sqrt Q * N.scale ≤ (4 * max C 2)⁻¹
  rw [inv_eq_one_div]
  exact (le_div_iff₀ (by positivity : 0 < 4 * max C 2)).mpr ad7
theorem vjD {i : ℤ} (hi : i ∈ (T k).list.active)
    (hnext : i + 1 ∈ (T k).list.active) :
    ENNReal.ofReal ((0.99 : ℝ) * H.baG T k i * epsilon⁻¹) ≤
      (H.aBk k).pathELength (H.segment k).path
        ((T k).list.node i).1 ((T k).list.node (i + 1)).1 := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have htime := ((T k).list.fOO hi hnext (by omega)).le
  have hstart := (T k).list.dRB hi
  have j6 := (T k).list.dRB hnext
  have abf := (H.segment k).byp.mono
    (Icc_subset_Icc ((H.segment k).cRH.le.trans hstart.1)
      (j6.2.trans (H.segment k).cRI.le))
  obtain ⟨_, _, _, J⟩ := (T k).list.ePV hi hnext
  have u6 := J.bkI.1.trans
    (M13.dNB ((E (k + H.shift)).flow.metric
      (E (k + H.shift)).time) abf ((T k).list.fhp hi)
        ((T k).list.fhp hnext) htime)
  have uj := M13.dkN
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    (H.aBk k) (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
    (M13.aNS _ Q hQ) (H.segment k).path
    ((T k).list.node i).1 ((T k).list.node (i + 1)).1 abf
  change (H.aBk k).pathELength (H.segment k).path _ _ = _ at uj
  rw [uj]
  calc
    _ = ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal
        ((0.99 : ℝ) * ((T k).list.node i).2.scale * epsilon⁻¹) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
      congr 1
      dsimp only [baG, Q]
      ring
    _ ≤ _ := mul_le_mul_right u6 _
theorem oTM (n : ℕ) (hn : n < (T k).list.nodes.length) :
    ENNReal.ofReal (∑ i ∈ Finset.range n,
      (0.99 : ℝ) * H.baG T k (i : ℤ) * epsilon⁻¹) ≤
        (H.aBk k).pathELength (H.segment k).path
          (H.segment k).lower ((T k).list.node (n : ℤ)).1 := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) :
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier → Type _) :=
    ⟨(H.aBk k).toRiemannianMetric⟩
  have oQ : 0 < epsilon := (H.segment k).byi ▸ (H.segment k).cover.epsilon_pos
  have aUe (i : ℕ) : 0 ≤ (0.99 : ℝ) * H.baG T k (i : ℤ) * epsilon⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) (H.gyB T k _).le)
      (inv_pos.mpr oQ).le
  induction n with
  | zero => simp only [Finset.sum_range_zero, ENNReal.ofReal_zero, zero_le]
  | succ n ih =>
    have hi : (n : ℤ) ∈ (T k).list.active := by
      change 0 ≤ (n : ℤ) ∧ (n : ℤ) ≤ ((T k).list.nodes.length : ℤ) - 1
      omega
    have hnext : (n : ℤ) + 1 ∈ (T k).list.active := by
      change 0 ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ ((T k).list.nodes.length : ℤ) - 1
      omega
    rw [Finset.sum_range_succ, ENNReal.ofReal_add
      (Finset.sum_nonneg (fun i _ => aUe i)) (aUe n)]
    have hadd := Manifold.pathELength_add (I := 𝓡 3) (γ := (H.segment k).path)
      ((T k).list.dRB hi).1
      (((T k).list.fOO hi hnext (by omega)).le)
    exact (add_le_add (ih (by omega))
      (H.vjD T k hi hnext)).trans_eq (by
        simpa only [RiemannianMetric.pathELength, Nat.cast_add, Nat.cast_one] using hadd)
theorem oTN :
    ∑ i ∈ Finset.range ((T k).list.nodes.length - 1),
        H.baG T k (i : ℤ) <
      epsilon * (A + 2 * bhq epsilon C) / (0.99 : ℝ) := by
  let m := (T k).list.nodes.length - 1
  have hlen : 0 < (T k).list.nodes.length := List.length_pos_iff.mpr (T k).list.nonempty
  have hm : m < (T k).list.nodes.length := by omega
  have aaD : (m : ℤ) ∈ (T k).list.active := by
    change 0 ≤ (m : ℤ) ∧ (m : ℤ) ≤ ((T k).list.nodes.length : ℤ) - 1
    omega
  let : Bundle.RiemannianBundle (Qh (𝓡 3) :
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier → Type _) :=
    ⟨(H.aBk k).toRiemannianMetric⟩
  have uj := (H.oTM T k m hm).trans
    (Manifold.pathELength_mono le_rfl ((T k).list.dRB aaD).2)
  have hreal := (ENNReal.ofReal_lt_ofReal_iff'.mp
    (uj.trans_lt (H.oTO k))).1
  have oQ : 0 < epsilon := (H.segment k).byi ▸ (H.segment k).cover.epsilon_pos
  have hsum : (∑ i ∈ Finset.range m,
      (0.99 : ℝ) * H.baG T k (i : ℤ) * epsilon⁻¹) =
        (0.99 : ℝ) * (∑ i ∈ Finset.range m, H.baG T k (i : ℤ)) *
          epsilon⁻¹ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum] at hreal
  have h := mul_lt_mul_of_pos_right hreal oQ
  rw [mul_assoc, inv_mul_cancel₀ oQ.ne', mul_one] at h
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.99)).mpr (by nlinarith only [h])
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
theorem xqE
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p)
    (A : ℕ → ℝ) (hA : ∀ j, 0 < A j)
    (hno : ¬ Nonempty (bMu p (Classical.choice (N.induction p hp)))) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∃ tau K duration : ℕ → ℝ,
      (∀ j, 0 < tau j ∧ tau j ≤ 1 ∧ 0 < K j) ∧
      (∀ m, 0 < duration m ∧ duration m ≤ 1) ∧
      ∀ c : ℕ → ℝ, (∀ n, 0 < c n) →
      ∃ (n0 : ℕ) (r delta : ℕ → ℝ) (F : ℕ → kW.{u})
        (O : ∀ n, adG (F n)) (t : ℕ → ℝ)
        (W : ∀ n, al9 (F n))
        (H : ∀ n, apc (W n))
        (ht : ∀ n, t n ∈ (H n).generalized.interval)
        (y : ∀ n, ((H n).generalized.slice (t n)).carrier),
      ∃ (al4 : ∀ n, 0 < ((F n).connection (t n)).aF
          ((H n).history.forward (t n) (ht n) (y n)))
        (alf : Tendsto (fun n => ((F n).connection (t n)).aF
          ((H n).history.forward (t n) (ht n) (y n))) atTop atTop),
        Tendsto r atTop (𝓝 0) ∧ Tendsto delta atTop (𝓝 0) ∧
        (∀ n, r n = p.r (Fin.last p.i) / ((n + n0 : ℕ) + 1 : ℝ) ∧
          (W n).interval = Icc 0 (t n) ∧
          0 < r n ∧ r n ≤ p.r (Fin.last p.i) ∧
          0 < delta n ∧ delta n ≤ c (n + n0) ∧
          delta n ≤ (Classical.choice (N.induction p hp)).cutoff (r n) ∧
          bMw p (O n) ∧ apF p (F n) (O n) ∧
          ayj (F n) ∧ ai7 (F n) ∧
          aIo (F n) (abg (O n)) ∧
          aJk p (F n) (O n) (r n) (delta n) ∧
          (∀ s ∈ abg (O n) ∩
            Ico (wO (p.i - 1)) (O n).H, (F n).parameters.delta s ≤ delta n) ∧
          t n ∈ Ico (wO p.i) (O n).H ∧
          t n = sInf (Proofs.je.cCi (F n) (O n) (r n)) ∧
          apl (F n) (Ico 0 (t n)) (r n) ∧
          (r n)⁻¹ ^ 2 ≤ ((F n).connection (t n)).aF
            ((H n).history.forward (t n) (ht n) (y n)) ∧
          ¬ ajR (F n) (t n)
            ((H n).history.forward (t n) (ht n) (y n))
            (F n).parameters.epsilon (F n).parameters.C ∧
          cu2 (F n) (Icc (wO p.i - 1 / 128) (t n)) kappa
            (fun _ _ => True)) ∧
        let V := aDa F W H t ht y al4 alf
        (∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ n in atTop,
          ENNReal.ofReal (v / (Real.sqrt (V.scale n)) ^ 3) ≤
            m7 ((V.flow n).metric (V.base n).1) (V.aj2 n rho)) ∧
        (∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∀ k j, j ≤ k →
          ∃ e : rJ (F (sigma k)) ((F (sigma k)).slice (t (sigma k)))
              (t (sigma k)) (V.scale (sigma k)) (Icc (-(tau j)) 0)
              (((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k)))),
            (∀ hs z, z ∈ ((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k))) → HEq (e.forward 0 hs z) z) ∧
            ∀ s hs z, z ∈ ((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k))) →
              ((F (sigma k)).connection (t (sigma k) + s / V.scale (sigma k))).iQ
                (e.forward s hs z) ≤ K j * V.scale (sigma k)) ∧
        (∀ (sigma : ℕ → ℕ) (oO : StrictMono sigma) (m : ℕ),
          (∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
            ∀ z ∈ ((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (a / Real.sqrt (V.scale (sigma k))),
              ((F (sigma k)).connection (t (sigma k))).aF z ≤
                (2 * ((m : ℝ) + 1)) * V.scale (sigma k)) →
          cu5 (bJA V sigma oO)
            (duration m / 2)) ∧
        ∀ (sigma : ℕ → ℕ), StrictMono sigma → ∀ j : ℕ, ∀ᶠ k in atTop,
          ∀ (C : l5.{u}) {U : Set C.carrier}, IsOpen U →
          ∀ {a : ℝ} (ha : a ∈ Ico (-((j : ℝ) + 1)) 0),
          ∀ E : rJ (F (sigma k)) C (t (sigma k))
              (V.scale (sigma k)) (Icc a 0) U,
            (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
              ((F (sigma k)).connection (t (sigma k) + s / V.scale (sigma k))).aF
                (E.forward s hs x) ≤ ((j : ℝ) + 1) * V.scale (sigma k)) →
            let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
            let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
            let a9j := t (sigma k) + a / V.scale (sigma k)
            ∀ (aAm : a9j ∈ (F (sigma k)).lG),
            ∀ [Nonempty ((F (sigma k)).slice a9j).carrier],
            ∀ (i : Fin ((F (sigma k)).event a9j aAm).w6) (contact : C.carrier),
              contact ∈ U →
              E.forward a bottom contact ∈ (((F (sigma k)).event a9j aAm).caps i).carrier →
              (∀ x ∈ U, ((F (sigma k)).metric a9j).edist
                (E.forward a bottom contact) (E.forward a bottom x) ≤
                  ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (V.scale (sigma k)))) →
              ∀ y ∈ U,
                ((F (sigma k)).connection (t (sigma k) + 0 / V.scale (sigma k))).aF
                  (E.forward 0 zero y) = V.scale (sigma k) →
                ajR (F (sigma k)) (t (sigma k) + 0 / V.scale (sigma k))
                  (E.forward 0 zero y) (F (sigma k)).parameters.epsilon
                  (F (sigma k)).parameters.C := by
  classical
  choose xqF afdS _hQcapScale factory using fun j : ℕ =>
    xqG P S B p hp
      (T := (j : ℝ) + 1) (K := (j : ℝ) + 1) (D := (j : ℝ) + 1)
      (by positivity) (by positivity) (by positivity)
  let r0 : ℕ → ℝ := fun n => p.r (Fin.last p.i) / ((n : ℝ) + 1)
  have hr0 (n : ℕ) : 0 < r0 n ∧ r0 n ≤ p.r (Fin.last p.i) :=
    Proofs.je.ivg (p.r_pos _) n
  choose ivh dNM _hdcapLast xqH using fun j n =>
    factory j (r0 n) (hr0 n).1 (hr0 n).2
  obtain ⟨kappa, aaS, tau, K, duration, gHr, ddv, sequence⟩ :=
    xqI P S B N p hp A hA
      (fun _ lX _ hv z =>
        xqJ P S B p hp lX hv z) hno
  refine ⟨kappa, aaS, tau, K, duration, gHr, ddv, ?_⟩
  intro c hc
  let stages (n : ℕ) := Finset.range (n + 1)
  have chL (n : ℕ) : (stages n).Nonempty := ⟨0, by simp [stages]⟩
  let cutoff : ℕ → ℝ := fun n =>
    min (c n) ((stages n).inf' (chL n) (fun j => ivh j n))
  have aix (n : ℕ) : 0 < cutoff n := by
    apply lt_min (hc n)
    exact (Finset.lt_inf'_iff (chL n)).mpr (fun j _ => dNM j n)
  have ivi (n j : ℕ) (hj : j ≤ n) : cutoff n ≤ ivh j n := by
    exact (min_le_right _ _).trans (Finset.inf'_le (fun j => ivh j n)
      (show j ∈ stages n from Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨n0, r, delta, F, O, t, W, H, ht, y, al4, alf,
    fXd, fXe, data, volume, source, common⟩ := sequence cutoff aix
  let V := aDa F W H t ht y al4 alf
  have jg (n : ℕ) : ((F n).connection (t n)).aF
      ((H n).history.forward (t n) (ht n) (y n)) = V.scale n :=
    (H n).aBH (t n) (ht n) (y n)
  refine ⟨n0, r, delta, F, O, t, W, H, ht, y, al4, alf,
    fXd, fXe, ?_, volume, source, common, ?_⟩
  · intro n
    rcases data n with ⟨cJS, hW, hr, akr, hdelta, j8, hN,
      hnext, old, aGd, ab5, a5O, scales, overlap,
      hbase, hinf, past, high, bad, vol⟩
    exact ⟨cJS, hW, hr, akr, hdelta, j8.trans (min_le_left _ _), hN,
      hnext, old, aGd, ab5, a5O, scales, overlap,
      hbase, hinf, past, high, bad, vol⟩
  · intro sigma oO j
    have aG4 := V.bts.comp oO.tendsto_atTop
    filter_upwards [aG4.eventually (eventually_ge_atTop (xqF j)),
      oO.tendsto_atTop.eventually (eventually_ge_atTop j)] with k aAE gHs
    rcases data (sigma k) with ⟨cJS, _hW, _hr, _hrLast, _hdelta, j8, _hN,
      hnext, old, aGd, ab5, _hpolicy, scales, overlap,
      hbase, _hinf, past, high, _bad, _vol⟩
    have ecg : r (sigma k) = r0 (sigma k + n0) := cJS
    have hdj : delta (sigma k) ≤ ivh j (sigma k + n0) :=
      j8.trans (ivi (sigma k + n0) j (gHs.trans (Nat.le_add_right _ _)))
    have hpost : aJk p (F (sigma k)) (O (sigma k))
        (r0 (sigma k + n0)) (ivh j (sigma k + n0)) := by
      rw [← ecg]
      exact scales.bwg hdj
    have hfloor : (r0 (sigma k + n0))⁻¹ ^ 2 ≤ V.scale (sigma k) := by
      simpa only [← ecg, ← jg (sigma k)] using high
    have axr : apl (F (sigma k))
        (abg (O (sigma k)) ∩ Iio (t (sigma k)))
        (r0 (sigma k + n0)) := by
      rw [← ecg]
      exact fun s hs hsF z hz => past s ⟨hs.1.1, hs.2⟩ hsF z hz
    exact xqH j (sigma k + n0) (F (sigma k)) (O (sigma k)) hnext.2 old
      aGd ab5 hpost
      (fun s hs => (overlap s ⟨hs.1, hs.2.1, hs.1.2⟩).trans hdj)
      hbase aAE hfloor axr
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem ycf :
    ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
        (N : d9 g), ε ≤ 1 / 200 → N.epsilon ≤ 1 / 200 →
        N.carrier ⊆ C.aeA → N.IsSeparating →
        ∃ D : Diffeomorph CylModel (𝓡 3) e8 C.aeA ∞,
          range (fun q : aZ => (D (q, 0) : M)) = N.lK := by
  intro M _ _ _ _ _ _ _ g ε C N hε hN hNU ig8
  have fZc := hNU (N.abQ N.aay)
  obtain ⟨⟨i, hi⟩, hcenter⟩ := mem_iUnion.mp fZc
  have hsub (j : ℤ) (hj : j ∈ C.shape.active) : (C.b9 j).carrier ⊆ C.aeA :=
    fun _ hx => mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  let a := ((C.b9 i).dD N.center).2
  have ha : a ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ :=
    ((C.b9 i).aa3 N.center hcenter).2
  have aRG := (C.b9 i).l7D N
    ((C.aaX i hi).symm ▸ hε) hN hcenter
  obtain ⟨F, L, hL, hLU, arE, fZd⟩ := N.jXy (C.b9 i) hN
    ((C.aaX i hi).symm ▸ hε) ha aRG
  have ec4 : L ⊆ C.aeA := hLU.trans (union_subset hNU (hsub i hi))
  have aeF (j : ℤ) (hj : j ∈ C.shape.active) :
      ∃ (D : Diffeomorph (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
        Qf K ∧ K ⊆ C.aeA ∧ (∀ x, x ∉ K → D x = x) ∧
        D '' (C.b9 j).lK = N.lK := by
    obtain ⟨D, K, hK, hKU, aUU, _, fZe⟩ := C.iAt hε j hj i hi
    refine ⟨D.trans F, K ∪ L, hK.union hL, union_subset hKU ec4, ?_, ?_⟩
    · intro x hx
      change F (D x) = x
      rw [aUU x (fun h => hx (Or.inl h)), arE x (fun h => hx (Or.inr h))]
    · change (F ∘ D) '' (C.b9 j).lK = N.lK
      rw [image_comp, fZe, fZd]
  have hsep (j : ℤ) (hj : j ∈ C.shape.active) : (C.b9 j).IsSeparating := by
    obtain ⟨D, K, _, hKU, hfix, aaW⟩ := aeF j hj
    have xO : D '' connectedComponent (C.b9 j).center =
        connectedComponent N.center := by
      exact (Homeomorph.l4L D.toHomeomorph
        C.exT.isPreconnected
        (fun x hx => hfix x (fun h => hx (hKU h))) _).trans
          (connectedComponent_eq (C.pSf hj fZc))
    exact ((C.b9 j).dqT N D.toHomeomorph
      xO aaW).mpr ig8
  obtain ⟨D, j, hj, c, hc, asP⟩ := pWp C hε hsep
  have hc' : c ∈ Ioo (-(C.b9 j).epsilon⁻¹) (C.b9 j).epsilon⁻¹ := by
    simpa only [C.aaX j hj] using hc
  obtain ⟨G, K₀, hK₀, fn6, atp, _, fZf⟩ :=
    (C.b9 j).fn7 (fun _ => c) contMDiff_const (fun _ => hc')
  obtain ⟨E, K₁, _, l4M, ec5, c1Y⟩ := aeF j hj
  let H := G.symm.trans E
  have auH (x : M) (hx : x ∉ (C.aeA : Set M)) : H x = x := by
    have hG : G x = x := atp x (fun h => hx (hsub j hj (fn6 h)))
    have apS : G.symm x = x := (congrArg G.symm hG).symm.trans (G.symm_apply_apply x)
    change E (G.symm x) = x
    rw [apS, ec5 x (fun h => hx (l4M h))]
  let H₀ := H.izi C.aeA subset_rfl auH
  refine ⟨D.trans H₀, ?_⟩
  change range (fun q : aZ => H (D (q, 0))) = N.lK
  rw [show (fun q : aZ => H (D (q, 0))) =
      H ∘ (fun q : aZ => (D (q, 0) : M)) from rfl, range_comp,
    asP, ← fZf]
  change (E ∘ G.symm) '' (G '' (C.b9 j).lK) = N.lK
  have hcancel : G.symm '' (G '' (C.b9 j).lK) = (C.b9 j).lK :=
    G.toEquiv.symm_image_image _
  rw [image_comp, hcancel, c1Y]
theorem pWb :
    ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
        (N : d9 g), ε ≤ 1 / 200 → N.epsilon ≤ 1 / 200 →
        N.carrier ⊆ C.aeA → N.IsSeparating →
        ∃ Q : ae2 (C.aeA : Set M), Q.asu = N.lK := by
  intro M _ _ _ _ _ _ _ g ε C N hε hN hNU hsep
  obtain ⟨D, hD⟩ := ycf C N hε hN hNU hsep
  obtain ⟨E, hE⟩ := N.etU
  let q₀ := (N.dD N.center).1
  refine ⟨ae2.dCe C.aeA (E.trans D) q₀, ?_⟩
  rw [ae2.fPw, ← hD]
  congr 1
  funext q
  change (D (E ⟨(q, 1 / 2), mem_univ _, by norm_num⟩) : M) = _
  rw [hE]
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem l7v :
    ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ 1 / 200 → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ i ∈ C.shape.active, ∀ K : Set M, K ⊆ C.aeA →
          frontier K = (C.b9 i).lK → (interior K).Nonempty → ¬ Qf K := by
  intro M _ _ _ _ _ _ _ g ε C hε hsep i hi K hKU cW hint hK
  obtain ⟨D, j, hj, c, hc, hD⟩ := pWp C hε hsep
  obtain ⟨D₀, L, _, hLU, a4o, heU, heS⟩ :=
    C.iAt hε i hi j hj
  let e := D₀.toHomeomorph
  change e '' (C.aeA : Set M) = C.aeA at heU
  change e '' (C.b9 i).lK = (C.b9 j).lK at heS
  have hc' : c ∈ Ioo (-(C.b9 j).epsilon⁻¹) (C.b9 j).epsilon⁻¹ := by
    simpa only [C.aaX j hj] using hc
  obtain ⟨r, hr, hrN, hbound⟩ :=
    (C.b9 j).bPw (fun _ => c) continuous_const (fun _ => hc')
  let f := (C.b9 j).bv1 hr hrN (fun _ => c) continuous_const hbound
  have l4y : (C.b9 j).carrier ⊆ (C.aeA : Set M) :=
    fun _ hx => mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  have hfU : f '' (C.aeA : Set M) = C.aeA := by
    apply aEd.fn5
    intro x hx
    exact (C.b9 j).bXx hr hrN (fun _ => c) continuous_const hbound
      (fun h => hx (l4y ((C.b9 j).bAR hrN h)))
  have hfS : f '' (C.b9 j).lK =
      range (fun q : aZ => (D (q, 0) : M)) := by
    rw [hD]
    exact (C.b9 j).b1S hr hrN
      (fun _ => c) continuous_const hbound
  let a := e.trans f
  have haU : a '' (C.aeA : Set M) = C.aeA := by
    change (f ∘ e) '' (C.aeA : Set M) = _
    rw [image_comp, heU, hfU]
  have haS : a '' (C.b9 i).lK =
      (fun z : e8 => (D z : M)) '' (univ ×ˢ {0}) := by
    change (f ∘ e) '' (C.b9 i).lK = _
    rw [image_comp, heS, hfS]
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      exact ⟨q, by rw [show t = 0 from ht]⟩
  have haK : a '' K ⊆ (C.aeA : Set M) := by
    rw [← haU]
    exact image_mono hKU
  have exQ : frontier (a '' K) =
      (fun z : e8 => (D z : M)) '' (univ ×ˢ {0}) := by
    rw [← a.image_frontier, cW, haS]
  have l4z : (interior (a '' K)).Nonempty := by
    rw [← a.image_interior]
    exact hint.image a
  exact aEd.pRG D.toHomeomorph
    haK exQ l4z (hK.image a.continuous)
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aEd
theorem gIV
    {M : Type*} [Qa M] [LocallyConnectedSpace M]
    {S : Set M} (hS : IsClosed S) {p : M} (hp : p ∈ Sᶜ) :
    frontier (connectedComponentIn Sᶜ p) ⊆ S := by
  intro x hx
  by_contra hxS
  have hmem : (⟨x, hxS⟩ : ↥(Sᶜ)) ∈ connectedComponent (⟨p, hp⟩ : ↥(Sᶜ)) := by
    rw [← (isClosed_connectedComponent (x := (⟨p, hp⟩ : ↥(Sᶜ)))).closure_eq]
    apply closure_subtype.mpr
    rw [← connectedComponentIn_eq_image hp]
    exact hx.1
  have hxC : x ∈ connectedComponentIn Sᶜ p := by
    rw [connectedComponentIn_eq_image hp]
    exact ⟨⟨x, hxS⟩, hmem, rfl⟩
  exact hx.2 ((hS.isOpen_compl.connectedComponentIn).interior_eq.symm ▸ hxC)
end PoincareMT.aEd
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qd (Qc ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pO1 (N : d9 g)
    (hN : N.IsSeparating) :
    ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = connectedComponent N.center \ N.lK ∧
      frontier A = N.lK ∧ frontier B = N.lK ∧
      frontier (closure A) = N.lK ∧ frontier (closure B) = N.lK ∧
      (interior (closure A)).Nonempty ∧ (interior (closure B)).Nonempty := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qc ℝ (Fin 3)) M
  have hi := inv_pos.mpr N.epsilon_pos
  obtain ⟨p, hp⟩ := (N.aXh le_rfl hi.le (neg_lt_zero.mpr hi)).nonempty
  obtain ⟨q, hq⟩ := (N.aXh (neg_nonpos.mpr hi.le) le_rfl hi).nonempty
  let A := connectedComponentIn N.lKᶜ p
  let B := connectedComponentIn N.lKᶜ q
  obtain ⟨hAo, hBo, hAc, hBc, hdis, hneg, hpos, hfA, hfB, hiA, hiB⟩ :=
    N.pO2 hN hp hq
  have hpS : p ∈ N.lKᶜ := (connectedComponentIn_subset _ _ (hneg hp))
  have hqS : q ∈ N.lKᶜ := (connectedComponentIn_subset _ _ (hpos hq))
  have bkB : frontier A = N.lK :=
    Subset.antisymm (aEd.gIV N.cl2 hpS)
      (hfA ▸ frontier_closure_subset)
  have a6D : frontier B = N.lK :=
    Subset.antisymm (aEd.gIV N.cl2 hqS)
      (hfB ▸ frontier_closure_subset)
  have ctP : closure A = A ∪ N.lK := by
    rw [closure_eq_self_union_frontier, bkB]
  have cAJ : closure B = B ∪ N.lK := by
    rw [closure_eq_self_union_frontier, a6D]
  have o7 : N.carrier ⊆ A ∪ N.lK ∪ B := by
    intro x hx
    rcases N.c01 hx with (hn | hs) | hp
    · exact Or.inl (Or.inl (hneg hn))
    · exact Or.inl (Or.inr hs)
    · exact Or.inr (hpos hp)
  have hUeq : closure A ∪ closure B = A ∪ N.carrier ∪ B := by
    rw [ctP, cAJ]
    apply Subset.antisymm
    · intro x hx
      rcases hx with (ha | hs) | (hb | hs)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr (N.abQ hs))
      · exact Or.inr hb
      · exact Or.inl (Or.inr (N.abQ hs))
    · intro x hx
      rcases hx with (ha | hn) | hb
      · exact Or.inl (Or.inl ha)
      · rcases o7 hn with (ha | hs) | hb
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hs)
        · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inl hb)
  have hUo : IsOpen (closure A ∪ closure B) := by
    rw [hUeq]
    exact (hAo.union N.rO).union hBo
  have hCU : connectedComponent N.center ⊆ closure A ∪ closure B :=
    (show IsClopen (closure A ∪ closure B) from
      ⟨isClosed_closure.union isClosed_closure, hUo⟩).connectedComponent_subset
        (by rw [ctP]; exact Or.inl (Or.inr N.aay))
  have hAC : A ⊆ connectedComponent N.center := by
    rw [connectedComponent_eq (N.bhJ hp.1)]
    exact hAc.isPreconnected.subset_connectedComponent (hneg hp)
  have hBC : B ⊆ connectedComponent N.center := by
    rw [connectedComponent_eq (N.bhJ hq.1)]
    exact hBc.isPreconnected.subset_connectedComponent (hpos hq)
  refine ⟨A, B, hAo, hBo, hAc, hBc, hdis, ?_, bkB, a6D, hfA, hfB, hiA, hiB⟩
  apply Subset.antisymm
  · intro x hx
    rcases hx with ha | hb
    · exact ⟨hAC ha, connectedComponentIn_subset _ _ ha⟩
    · exact ⟨hBC hb, connectedComponentIn_subset _ _ hb⟩
  · intro x hx
    have hh := hCU hx.1
    rw [ctP, cAJ] at hh
    rcases hh with (ha | hs) | (hb | hs)
    · exact Or.inl ha
    · exact False.elim (hx.2 hs)
    · exact Or.inr hb
    · exact False.elim (hx.2 hs)
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.av6
theorem x0e :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {T : ℝ}
        (E : awo F T) (K : aRs E)
        (e : av6 K) (A : aKf.{u})
        {epsilon C B : ℝ},
        0 < epsilon → 0 < C → epsilon ≤ ε₀ → epsilon ≤ A.l8 →
        (∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x) →
        (∀ D : Set ℝ, Qf D →
          Qf ((E.extended.connection T).aF ⁻¹' D)) →
        (∀ x : (E.extended.slice T).carrier,
          B < (E.extended.connection T).aF x →
            aRg (F := E.extended) T x epsilon C) →
        ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ x ∈ e.tail m,
          ∃ N : aIR E epsilon, N.center = x.val := by
  obtain ⟨ε₀, hε₀, cQ, hno⟩ := nJ.x0g.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro F T E K e A epsilon C B hepsilon hC hε hA jG kZ ae8
  obtain ⟨k, iG, ajU⟩ := e.x0h A
    hepsilon hC hA jG kZ ae8
  obtain ⟨n, _, hn⟩ := e.x0c
    jG kZ hC iG.aCA
  obtain ⟨p, hp⟩ := e.izd jG kZ B
  refine ⟨max n p, fun m hnm x hx => ?_⟩
  cases ae8 x (hp m ((le_max_right _ _).trans hnm) x hx) with
  | b9 N hcenter => exact ⟨N, hcenter⟩
  | cap N he hconstant aeS hxN =>
      exact (hno N iG (he.trans_le hε) (ajU.trans_le hε)
        (hn m ((le_max_left _ _).trans hnm) x hx N hconstant
          (N.aWy hxN))).elim
  | component N hxN => exact (e.pRZ N x.property hxN).elim
  | round N hxN => exact (e.pR0 N x.property hxN).elim
end PoincareMT.av6
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wWp (n : ℕ) :
    b2k.{u} n := by
  have h12 : aaM.{u} 3 :=
    etr 3
  have h13 : avd.{u} 3 :=
    cIH 3
  have h14 : cAx.{u} 3 :=
    oXG h12 h13 aXQ
  have O : b1b.{u} 3 := jOY 3
  have h17 : lPm.{u} 3 := by
    refine wWh 3 ?_ h13
    intro M _ _ _ _ _ _ _ _ _ K _reference
    exact (lPq K).cAZ
  refine {
    acO := @aO.dPh
    dA4 := @aO.aXU
    azp := @bY.bAa
    ay4 := @bY.dQG
    bSP := @bY.ffD
    e4_evolution := @bY.ibn
    bfE := @jyD
    fkA :=
      eT5.fkA
    fkB :=
      eT5.fkB
    dEa := ?_
    eTv := O
    dno := h12.a4h
    ev3 := ?_
    bkE := ?_
    exponential := ?_
    d7W := ?_
    cnb_generalized :=
      (ipE 3).generalized.uniform
    imr := h17
    wWq := ?_
    ims := ?_
    wWr := pvA
  }
  · intro d T' T _ _ H
    exact flA H
  · intro d
    exact (cIH d).a4h
  · intro d
    exact (cIH d).bkE
  · intro X _ time I G
    obtain ⟨Q⟩ := h14.conclusion X time I G
    exact ⟨Q.exponential⟩
  · intro X _ time I G O'
    obtain ⟨Q⟩ := h14.conclusion X time I G
    exact Q.d7W O'
  · intro M _ _ _ _ _ _ _ _ _ K
    obtain ⟨C⟩ :=
      (isw
        (gF2 (N := M))).eT6 K
    exact C.compact
  · intro M _ _ _ _ _ _ _ _ _ K S
    obtain ⟨A⟩ := (wWs (M := M)).lPn K
    exact A.classify S
theorem jOX (n : ℕ) :
    Nonempty (gFi.{u} n) :=
  wWt n (wWp n)
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aO
theorem lRk
    {M : Type u} [Qa M]
    [Qd (Qc ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (hD : D.adt)
    (x : M) (hsec : ∀ v w : Qh (𝓡 3) x,
      0 ≤ D.jW x v w v w) : D.iQ x ≤ D.aF x := by
  obtain ⟨a, b, c, hab, hbc, asM, hscalar, hnorm⟩ :=
    D.eHK hD x
  have hc : 0 ≤ c := by
    rw [← asM]
    apply Real.sInf_nonneg
    rintro k ⟨v, w, _, rfl⟩
    exact hsec v w
  have hb : 0 ≤ b := hc.trans hbc
  have ha : 0 ≤ a := hb.trans hab
  have fes : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  rw [hscalar]
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
end PoincareMT.aO
namespace PoincareMT.agj
theorem pzR (P : kD.{0})
    {g₀ : k5} (E : agj g₀)
    (N : cSS E.flow) {t r : ℝ}
    (ht : t ∈ Ico 0 E.flow.base.lifetime) (hr : 0 < r) (aao : r ≤ N.radius)
    (hrt : r ^ 2 ≤ t) (y : cZ)
    (jg : aem (E.flow.metric t) (E.flow.connection t)
      ((E.flow.metric t).ball y r) = r⁻¹ ^ 2) :
    ENNReal.ofReal (N.kappa / 8 * r ^ 3) ≤
      m7 (E.flow.metric t) ((E.flow.metric t).ball y r) := by
  have htpos : 0 < t := (sq_pos_of_pos hr).trans_le hrt
  have bFH : Qi (E.flow.connection t).aF :=
    (Proofs.M09.b1D P (E.flow.connection t)).continuous
  have hcompact := Proofs.M09.bri (E.flow.metric t)
    (E.complete t ht) y r
  have hbounded : BddAbove (range fun z : (E.flow.metric t).ball y r =>
      (E.flow.connection t).aF z.1) := by
    rw [← image_eq_range]
    exact (hcompact.bddAbove_image bFH.continuousOn).mono (image_mono subset_closure)
  have yP (z : cZ) (hz : z ∈ (E.flow.metric t).ball y (r / 2)) :
      (E.flow.connection t).aF z ≤ r⁻¹ ^ 2 := by
    rw [← jg]
    exact le_csSup hbounded ⟨⟨z, hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩, rfl⟩
  have kF : 0 < r / 2 := half_pos hr
  have w8J : r / 2 ≤ N.radius := (by linarith : r / 2 ≤ r).trans aao
  have w8K : (r / 2) ^ 2 ≤ t := by nlinarith
  have fTD : ∀ s ∈ Ioc (t - (r / 2) ^ 2) t,
      ∀ z ∈ (E.flow.metric t).ball y (r / 2),
        |(E.flow.connection s).iQ z| ≤ (r / 2)⁻¹ ^ 2 := by
    intro s hs z hz
    have agR : 0 < s := by nlinarith [sq_nonneg r, hs.1]
    have hsmem : s ∈ Ico 0 E.flow.base.lifetime := ⟨agR.le, hs.2.trans_lt ht.2⟩
    have hscalar : (E.flow.connection s).aF z ≤ 2 * r⁻¹ ^ 2 := by
      rcases hs.2.eq_or_lt with rfl | hst
      · exact (yP z hz).trans (by nlinarith [sq_nonneg r⁻¹])
      · have hH := E.lRc P agR hst (E.aNY ▸ ht.2) z
        have hnonneg := (E.ahx hsmem z).le
        have htime : t / 2 ≤ s := by nlinarith [sq_nonneg r, hs.1]
        have fO := mul_le_mul_of_nonneg_left htime hnonneg
        have hlast := mul_le_mul_of_nonneg_right (yP z hz) htpos.le
        nlinarith
    have hnorm := (E.flow.connection s).lRk
      (P.acO 3 cZ _ _) z (E.bk5 s hsmem z)
    rw [abs_of_nonneg (show 0 ≤ (E.flow.connection s).iQ z from
      Real.sqrt_nonneg _)]
    refine (hnorm.trans hscalar).trans ?_
    rw [inv_div, div_eq_mul_inv, mul_pow]
    norm_num
    nlinarith [inv_nonneg.mpr (sq_nonneg r)]
  have hvol := N.bound t ht y (r / 2) kF w8J w8K fTD
  have hball : (E.flow.metric t).ball y (r / 2) ⊆ (E.flow.metric t).ball y r :=
    fun z hz => hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have aB6 : N.kappa * (r / 2) ^ 3 = N.kappa / 8 * r ^ 3 := by ring
  rw [aB6] at hvol
  exact hvol.trans (measure_mono hball)
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
theorem w2Z
    {n : ℕ} {M : Type*} [Qa M]
    [Qd (Qc ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T2Space M] {J : Set ℝ} (F : bY n M J) {s t K : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x : M)
    (hsec : ∀ u ∈ Icc s t, ∀ v w : Qh (𝓡 n) x,
      0 ≤ (F.connection u).jW x v w v w)
    (hscalar : ∀ u ∈ Icc s t, (F.connection u).aF x ≤ K)
    (v : Qh (𝓡 n) x) :
    Real.exp (-2 * K * (t - s)) * (F.metric s).inner x v v ≤
      (F.metric t).inner x v v := by
  let q (u : ℝ) := (F.metric u).inner x v v
  let f (u : ℝ) := Real.exp (2 * K * (u - s)) * q u
  have hJ : Icc s t ⊆ J := F.interval.out hs ht
  have hq (u : ℝ) : 0 ≤ q u := by
    by_cases hv : v = 0
    · simp [q, hv]
    · exact ((F.metric u).pos x v hv).le
  have hderiv (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivWithinAt f
        (Real.exp (2 * K * (u - s)) *
          (2 * K * q u - 2 * (F.connection u).e4 x v v)) (Icc s t) u := by
    convert! ((((hasDerivAt_id u).sub_const s).const_mul (2 * K)).exp.hasDerivWithinAt.mul
      ((F.equation u (hJ hu) x v v).mono hJ)) using 1
    dsimp only [f, q, id, Pi.neg_apply]
    ring
  have hmono : MonotoneOn f (Icc s t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun u hu => (hderiv u hu).continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).mono interior_subset)
    intro u hu
    apply mul_nonneg (Real.exp_pos _).le
    have m5 := (F.connection u).pxM
      x (hsec u (interior_subset hu)) v
    have hbound := mul_le_mul_of_nonneg_right (hscalar u (interior_subset hu)) (hq u)
    change (F.connection u).e4 x v v ≤ (F.connection u).aF x * q u at m5
    linarith
  have h := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul] at h
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-2 * K * (t - s))).le
  have hcancel : Real.exp (-2 * K * (t - s)) * Real.exp (2 * K * (t - s)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  rwa [← mul_assoc, hcancel, one_mul] at hmul
end PoincareMT.bY
namespace PoincareMT.agj
theorem pxN
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) (x : cZ)
    (hnot : ¬ Tendsto (fun t => (E.flow.connection t).aF x)
      (𝓝[<] 1) atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ico (1 / 2 : ℝ) 1,
      (E.flow.connection t).aF x ≤ K := by
  by_contra hbounded
  push Not at hbounded
  apply hnot
  apply tendsto_atTop.2
  intro B
  obtain ⟨s, hs, hRs⟩ := hbounded (2 * (max B 0 + 1)) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hs.2).filter_mono nhdsWithin_le_nhds] with t ht hst
  have hs0 : 0 < s := by linarith [hs.1]
  have hscalar := E.lRc P hs0 hst ht x
  have htmem : t ∈ Ico 0 E.flow.base.lifetime := by
    exact ⟨hs0.le.trans hst.le, E.aNY.symm ▸ ht⟩
  have htpos := E.ahx htmem x
  have agR : 0 < (E.flow.connection s).aF x := by
    linarith [le_max_right B 0]
  have jG : max B 0 + 1 < (E.flow.connection s).aF x * s := by
    nlinarith [mul_nonneg agR.le (sub_nonneg.mpr hs.1)]
  have j4 : (E.flow.connection t).aF x * t ≤
      (E.flow.connection t).aF x :=
    mul_le_of_le_one_right htpos.le ht.le
  linarith [le_max_left B 0]
theorem w20
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) (x : cZ)
    (hnot : ¬ Tendsto (fun t => (E.flow.connection t).aF x)
      (𝓝[<] 1) atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico (1 / 2 : ℝ) 1,
      ∀ v : Qh (𝓡 3) x,
        c * (E.flow.metric (1 / 2)).inner x v v ≤ (E.flow.metric t).inner x v v := by
  obtain ⟨K, hK, hbound⟩ := E.pxN P x hnot
  refine ⟨Real.exp (-K), Real.exp_pos _, ?_⟩
  intro t ht v
  have kF : (1 / 2 : ℝ) ∈ Ico 0 E.flow.base.lifetime := by
    rw [E.aNY]
    norm_num
  have htmem : t ∈ Ico 0 E.flow.base.lifetime :=
    ⟨(by linarith [ht.1]), E.aNY.symm ▸ ht.2⟩
  have h := E.flow.base.flow.w2Z
    kF htmem ht.1 x
    (fun u hu => E.bk5 u
      ⟨by linarith [hu.1], hu.2.trans_lt htmem.2⟩ x)
    (fun u hu => hbound u ⟨hu.1, hu.2.trans_lt ht.2⟩) v
  have hexp : Real.exp (-K) ≤ Real.exp (-2 * K * (t - 1 / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr ht.2.le)]
  have hv : 0 ≤ (E.flow.metric (1 / 2)).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((E.flow.metric (1 / 2)).pos x v hv).le
  exact (mul_le_mul_of_nonneg_right hexp hv).trans h
theorem w21
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) (x : cZ)
    (v : Qh (𝓡 3) x) (hv : v ≠ 0)
    (hzero : Tendsto (fun t => (E.flow.metric t).inner x v v) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun t => (E.flow.connection t).aF x) (𝓝[<] 1) atTop := by
  by_contra hnot
  obtain ⟨c, hc, jG⟩ := E.w20 P x hnot
  have hle : c * (E.flow.metric (1 / 2)).inner x v v ≤ 0 := by
    apply ge_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with t ht kF
    exact jG t ⟨kF.le, ht⟩ v
  exact (not_lt_of_ge hle) (mul_pos hc ((E.flow.metric (1 / 2)).pos x v hv))
end PoincareMT.agj
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "Half" => Icc (-(1 / 2 : ℝ)) (1 / 2)
def e3T (H : Rim ≃ₜ Rim) : bzo ≃ₜ bzo :=
  (Homeomorph.Set.prod Rim Half).trans
    ((H.prodCongr (Homeomorph.refl Half)).trans (Homeomorph.Set.prod Rim Half).symm)
@[simp] theorem abv2 (H : Rim ≃ₜ Rim) (x : bzo) :
    (e3T H x : V2 × ℝ) =
      ((H ⟨(x : V2 × ℝ).1, x.property.1⟩ : V2), (x : V2 × ℝ).2) := rfl
@[simp] theorem afzX (H : Rim ≃ₜ Rim) (x : bzo) :
    ((e3T H).symm x : V2 × ℝ) =
      ((H.symm ⟨(x : V2 × ℝ).1, x.property.1⟩ : V2), (x : V2 × ℝ).2) := rfl
theorem rer {H : Rim ≃ₜ Rim} (hH : H.f8) :
    (e3T H).f8 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show -(1 / 2 : ℝ) < 1 / 2 by norm_num)
  have hid : (Homeomorph.refl Half).f8 :=
    ⟨id, ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩, fun _ => rfl⟩
  exact hH.prod hid
theorem abvY
    (H : Rim ≃ₜ Rim) (hH : H.f8)
    (G : bzo ≃ₜ bzo) (hG : G.f8)
    (nT : ∀ x : bzo, (x : V2 × ℝ).2 = 0 ∨
      (x : V2 × ℝ).2 = -(1 / 2 : ℝ) ∨ (x : V2 × ℝ).2 = 1 / 2 → G x = x) :
    ∃ G' : bzo ≃ₜ bzo, G'.f8 ∧
      (∀ x : bzo, (x : V2 × ℝ).2 = 0 ∨
        (x : V2 × ℝ).2 = -(1 / 2 : ℝ) ∨ (x : V2 × ℝ).2 = 1 / 2 → G' x = x) ∧
      ∀ x : bzo, G' (e3T H x) = e3T H (G x) := by
  let C := e3T H
  let G' := C.symm.trans (G.trans C)
  have hC : C.f8 := rer hH
  refine ⟨G', hC.symm.trans (hG.trans hC), ?_, ?_⟩
  · intro x hx
    have ju : (C.symm x : V2 × ℝ).2 = (x : V2 × ℝ).2 := by
      have h := congrArg (fun y : bzo => (y : V2 × ℝ).2) (C.apply_symm_apply x)
      exact h
    have hfix := nT (C.symm x) (ju.symm ▸ hx)
    change C (G (C.symm x)) = x
    rw [hfix, C.apply_symm_apply]
  · intro x
    change C (G (C.symm (C x))) = C (G x)
    rw [C.symm_apply_apply]
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem abwl
    (a b w : Bool → ℝ) (ha : ∀ i, -(1 / 2 : ℝ) < a i)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i < 3 / 2)
    (hw : ∀ i, 0 < w i) (biW : ∀ i, w i ≤ 1 / 2)
    (g : Bool → P2 → P2)
    (hg : ∀ i, fF (g i) (Icc (-w i) (w i) ×ˢ Icc (a i) (b i)))
    (hi : ∀ i, InjOn (g i) (Icc (-w i) (w i) ×ˢ Icc (a i) (b i)))
    (hmap : ∀ i, MapsTo (g i) (Icc (-w i) (w i) ×ˢ Icc (a i) (b i))
      (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))
    (hcenter : ∀ i t, t ∈ Icc (a i) (b i) → g i (0, t) = (t, 0))
    (hzero : ∀ i p, p ∈ Icc (-w i) (w i) ×ˢ Icc (a i) (b i) →
      ((g i p).2 = 0 ↔ p.1 = 0)) :
    ∃ (o : Bool → Bool) (G : bzo ≃ₜ bzo), G.f8 ∧
      (∀ x : bzo, (x : V2 × ℝ).2 = 0 ∨ (x : V2 × ℝ).2 = -(1 / 2 : ℝ) ∨
        (x : V2 × ℝ).2 = 1 / 2 → G x = x) ∧
      ∀ i side p (hp : p ∈ Icc (a i) (b i) ×ˢ Icc 0 (w i / 2)),
        (G ⟨bNF (i, side) p, e3V ▸ mem_iUnion.mpr
          ⟨(i, side), p, ⟨⟨(ha i).le.trans hp.1.1, hp.1.2.trans (hb i).le⟩,
            hp.2.1, by linarith [hp.2.2, biW i]⟩, rfl⟩⟩ : V2 × ℝ) =
          (aEg i (g i (sign (o i) * (sign side * p.2), p.1)).1,
            (g i (sign (o i) * (sign side * p.2), p.1)).2) := by
  classical
  choose o H hH nT hvalue using fun i => abwj
    (ha i) (hab i) (hb i) (hw i) (biW i) (hg i) (hi i) (hmap i) (hcenter i) (hzero i)
  obtain ⟨G, hG, lC, aas⟩ := rex
    (fun i => H i.1 i.2) (fun i => hH i.1 i.2) (fun i => nT i.1 i.2)
  refine ⟨o, G, hG, aas, ?_⟩
  intro i side p hp
  have hpR : p ∈ aPo :=
    ⟨⟨(ha i).le.trans hp.1.1, hp.1.2.trans (hb i).le⟩,
      hp.2.1, by linarith [hp.2.2, biW i]⟩
  have h := lC (i, side) ⟨p, hpR⟩
  change (G _ : V2 × ℝ) = bNF (i, side) (H i side ⟨p, hpR⟩) at h
  rw [show bNF (i, side) (H i side ⟨p, hpR⟩) =
      (aEg i (g i (sign (o i) * (sign side * p.2), p.1)).1,
        (g i (sign (o i) * (sign side * p.2), p.1)).2) from ?_] at h
  · exact h
  · rw [hvalue i side p hp]
    cases side <;> simp [bNF, sign]
theorem abvX
    (a b w : Bool → ℝ) (ha : ∀ i, -(1 / 2 : ℝ) < a i)
    (hab : ∀ i, a i < b i) (hb : ∀ i, b i < 3 / 2)
    (hw : ∀ i, 0 < w i) (biW : ∀ i, w i ≤ 1 / 2)
    (g : Bool → P2 → P2)
    (hg : ∀ i, fF (g i) (Icc (-w i) (w i) ×ˢ Icc (a i) (b i)))
    (hi : ∀ i, InjOn (g i) (Icc (-w i) (w i) ×ˢ Icc (a i) (b i)))
    (hmap : ∀ i, MapsTo (g i) (Icc (-w i) (w i) ×ˢ Icc (a i) (b i))
      (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))
    (hcenter : ∀ i t, t ∈ Icc (a i) (b i) → g i (0, t) = (t, 0))
    (hzero : ∀ i p, p ∈ Icc (-w i) (w i) ×ˢ Icc (a i) (b i) →
      ((g i p).2 = 0 ↔ p.1 = 0)) :
    ∃ (o : Bool → Bool) (G : bzo ≃ₜ bzo), G.f8 ∧
      (∀ x : bzo, (x : V2 × ℝ).2 = 0 ∨ (x : V2 × ℝ).2 = -(1 / 2 : ℝ) ∨
        (x : V2 × ℝ).2 = 1 / 2 → G x = x) ∧
      ∀ i s t (x : bzo), s ∈ Icc (a i) (b i) → |t| ≤ w i / 2 →
        (x : V2 × ℝ) = (aEg i s, t) →
        (G x : V2 × ℝ) = (aEg i (g i (sign (o i) * t, s)).1,
          (g i (sign (o i) * t, s)).2) := by
  obtain ⟨o, G, hG, nT, oA⟩ :=
    abwl a b w ha hab hb hw biW
      g hg hi hmap hcenter hzero
  refine ⟨o, G, hG, nT, ?_⟩
  intro i s t x hs ht hx
  obtain ⟨side, u, hu, htu⟩ : ∃ (side : Bool) (u : ℝ), 0 ≤ u ∧ u ≤ w i / 2 ∧
      sign side * u = t := by
    by_cases ht0 : 0 ≤ t
    · exact ⟨false, t, ht0, by simpa [abs_of_nonneg ht0] using ht, by simp [sign]⟩
    · refine ⟨true, -t, by linarith, ?_, ?_⟩
      · simpa [abs_of_neg (lt_of_not_ge ht0)] using ht
      · simp [sign]
  have hvalue := oA i side (s, u) ⟨hs, hu, htu.1⟩
  have heq : bNF (i, side) (s, u) = (x : V2 × ℝ) := by
    rw [hx]
    exact Prod.ext rfl htu.2
  have hsource (hmem : bNF (i, side) (s, u) ∈ bzo) :
      (⟨bNF (i, side) (s, u), hmem⟩ : bzo) = x := Subtype.ext heq
  rw [hsource] at hvalue
  simpa only [htu.2] using hvalue
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set CategoryTheory Limits
namespace PoincareMT.aY
universe u v
theorem aaz6
    {E X : Type u} [Qa E] [Qa X]
    {κ : Type v} [Finite κ] {A : κ → Type*} [∀ i, Qa (A i)]
    {K : Set E} {R Q : Set X} (g : E → X) (hg : ContinuousOn g K)
    (hgR : MapsTo g K R) (F : X → E) (hFK : MapsTo F R K)
    (hgF : ∀ y ∈ R, g (F y) = y)
    (O S : κ → Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ closure (O i))
    (hQ : Q = R \ ⋃ i,O i) (hcQ : IsClosed Q)
    (hCR : ∀ i,closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hO : ∀ i z,(W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS : ∀ i z,(W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (hSO : ∀ i,S i ⊆ O i)
    (bad : Set (_root_.ConnectedComponents (K \ g ⁻¹' ⋃ i,S i : Set E))) (hbad : bad.Finite)
    (M : ModuleCat.{u} (ZMod 2))
    (adX : ∀ (x : Q) (hxF : F x ∈ K \ g ⁻¹' ⋃ i,S i),
      _root_.ConnectedComponents.mk (⟨F x,hxF⟩ : (K \ g ⁻¹' ⋃ i,S i : Set E)) ∉ bad →
      ¬ IsZero ((TopCat.toSSet.obj (TopCat.of (connectedComponentIn Q (x : X)))).homology M 1))
    (D : _root_.ConnectedComponents Q → Set X)
    (hD : ∀ x : Q, D (_root_.ConnectedComponents.mk x) = connectedComponentIn Q (x : X)) :
    {c | IsZero ((TopCat.toSSet.obj (TopCat.of (D c))).homology M 1)}.ncard ≤ bad.ncard := by
  classical
  obtain ⟨_,_,_,_,_,hcomp,_⟩ := f5B R Q O S W hQ hcQ
    hCR hdis hO hS (fun i => (hSO i).trans subset_closure)
  have hQR : Q ⊆ R := hQ ▸ sdiff_subset
  have lvV : Q ⊆ R \ ⋃ i,S i := by
    intro x hx
    exact ⟨hQR hx,fun hs => (hQ.subset hx).2 (iUnion_mono hSO hs)⟩
  have eKm (x : Q) : F x ∈ K \ g ⁻¹' ⋃ i,S i := by
    refine ⟨hFK (hQR x.property),?_⟩
    simpa only [mem_preimage,hgF x (hQR x.property)] using (lvV x.property).2
  let point (c : _root_.ConnectedComponents Q) : Q := (ConnectedComponents.surjective_coe c).choose
  have hpoint (c) : _root_.ConnectedComponents.mk (point c) = c :=
    (ConnectedComponents.surjective_coe c).choose_spec
  let label (c : _root_.ConnectedComponents Q) :=
    _root_.ConnectedComponents.mk (⟨F (point c),eKm (point c)⟩ : (K \ g ⁻¹' ⋃ i,S i : Set E))
  have hinj : Function.Injective label := by
    intro c d hcd
    have z8 : F (point d) ∈ connectedComponentIn (K \ g ⁻¹' ⋃ i,S i) (F (point c)) :=
      (Topology.cU7 (eKm (point c)) (eKm (point d))).mpr hcd.symm
    have hmaps : MapsTo g (K \ g ⁻¹' ⋃ i,S i) (R \ ⋃ i,S i) := fun y hy => ⟨hgR hy.1,hy.2⟩
    have aar := connectedComponentIn_mono _ (mapsTo_iff_image_subset.mp hmaps)
      ((hg.mono sdiff_subset).mapsTo_connectedComponentIn (eKm (point c)) z8)
    have dHY : (point d : X) ∈ connectedComponentIn (R \ ⋃ i,S i) (point c : X) := by
      simpa only [hgF _ (hQR (point c).property),hgF _ (hQR (point d).property)] using aar
    have j8 : (point d : X) ∈ connectedComponentIn Q (point c : X) :=
      (hcomp _ (point c).property).symm.subset ⟨dHY,(point d).property⟩
    have he := (Topology.cU7 (point c).property (point d).property).mp j8
    simpa only [hpoint] using he.symm
  apply ncard_le_ncard_of_injOn label _ hinj.injOn hbad
  intro c hc
  by_contra aaAh
  apply adX (point c) (eKm (point c)) aaAh
  have he := hD (point c)
  rw [hpoint] at he
  exact he ▸ hc
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set CategoryTheory Limits
namespace PoincareMT.aY.aeQ
universe u
local notation "I" => Icc (0 : ℝ) 1
theorem aaAY
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hC : ∀ y, (C y : E) = H (a56 A y))
    (r : E → E) (hr : ∀ y, r (C y) = H y) (x : akL H) :
    r (aU0 C x bYN) =
      (aU0 C x bYN : E) := by
  rw [qQ5]
  let y : (A ×ˢ I : Set (E × ℝ)) :=
    ⟨((C.symm x : E × ℝ).1,(1/2 : ℝ)),(C.symm x).property.1,by norm_num⟩
  change r (C y) = (C y : E)
  rw [hr,hC]
  congr 2
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · norm_num [a56,bKb,y]
theorem aaAZ
    {E ι : Type u} [Qa E] {A B : ι → Set E} {V R : Set E}
    (H : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ B j)
    (C : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hC : ∀ j y, (C j y : E) = H j (a56 (A j) y))
    (L : C((⋃ j,akL (H j)) × I,(⋃ j,akL (H j))))
    (hL : ∀ j (y : akL (H j)) t,
      (L (⟨y,mem_iUnion.mpr ⟨j,y.property⟩⟩,t) : E) = aU0 (C j) y t)
    (r : E → E) (hr : ∀ j y, r (C j y) = H j y)
    (W : ((⋃ j,akL (H j)) \ ⋃ j,as0 (C j) : Set E) ≃ₜ V)
    (hW : ∀ x, (W x : E) = r x)
    (aIF : (⋃ j,akL (H j)) ⊆ R) (hV : V ⊆ R)
    (p : (⋃ j,as0 (C j) : Set E))
    (hcover : connectedComponentIn R (p : E) ⊆ V)
    (M : ModuleCat.{u} (ZMod 2))
    (i₀ : M ⟶ (TopCat.toSSet.obj (TopCat.of
      (connectedComponentIn (⋃ j,akL (H j)) (p : E)))).homology M 1)
    (r₀ : (TopCat.toSSet.obj (TopCat.of
      (connectedComponentIn (⋃ j,akL (H j)) (p : E)))).homology M 1 ⟶ M)
    (hi₀ : i₀ ≫ r₀ = 𝟙 M) :
    ∃ (i : M ⟶ (TopCat.toSSet.obj (TopCat.of (connectedComponentIn R (p : E)))).homology M 1)
      (s : (TopCat.toSSet.obj (TopCat.of (connectedComponentIn R (p : E)))).homology M 1 ⟶ M),
      i ≫ s = 𝟙 M := by
  obtain ⟨J,_,hJ,hfree⟩ := aaA0 C L hL
  let ep := ciS C p
  obtain ⟨s,inc,hs,_,hh⟩ := aaAy C L hL J hJ hfree ep
  obtain ⟨i₁,r₁,hi₁⟩ := a2b.qQW M s inc hh 1 i₀ r₀ hi₀
  have hmid : (L (ep,bYN) : E) ∈
      (⋃ j,akL (H j)) \ ⋃ j,as0 (C j) :=
    connectedComponentIn_nonempty_iff.mp ⟨s ⟨p,mem_connectedComponentIn ep.property⟩,
      (s ⟨p,mem_connectedComponentIn ep.property⟩).property⟩
  let m : ((⋃ j,akL (H j)) \ ⋃ j,as0 (C j) : Set E) := ⟨_,hmid⟩
  obtain ⟨i₂,r₂,hi₂⟩ := qQU W m i₁ r₁ hi₁
  have nT : r (L (ep,bYN)) = (L (ep,bYN) : E) := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp ep.property
    rw [hL j ⟨ep,hj⟩ bYN]
    exact aaAY (H j) (C j) (hC j) r (hr j) ⟨ep,hj⟩
  have agN : (W m : E) ∈ connectedComponentIn R (p : E) := by
    rw [hW,show (m : E) = (L (ep,bYN) : E) from rfl,nT]
    let γ : I → E := fun t => L (ep,t)
    have hγ : Continuous γ := by unfold γ; fun_prop
    have hzero : γ 0 = p := by
      obtain ⟨j,hj⟩ := mem_iUnion.mp ep.property
      exact (hL j ⟨ep,hj⟩ 0).trans (congrArg Subtype.val (mIf _ _))
    exact (isPreconnected_range hγ).subset_connectedComponentIn ⟨0,hzero⟩
      (by rintro z ⟨t,rfl⟩; exact aIF (L (ep,t)).property) ⟨bYN,rfl⟩
  have heq : connectedComponentIn V (W m : E) = connectedComponentIn R (p : E) := by
    apply subset_antisymm
    · exact (connectedComponentIn_mono _ hV).trans (connectedComponentIn_eq agN).symm.subset
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn agN hcover
  rw [← heq]
  exact ⟨i₂,r₂,hi₂⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY.aeQ
theorem aaWe
    {E X : Type*} [Qa E] [Qa X]
    {K N : Set E} {R Q S : Set X}
    (g : E → X) (F : X → E) (hF : Qi F)
    (hFK : MapsTo F R K) (hgF : ∀ x ∈ R, g (F x) = x)
    (hQR : Q ⊆ R) (hQS : Disjoint Q S)
    (p : E) (aIF : connectedComponentIn (K \ g ⁻¹' S) p ∩ F '' Q ⊆ N)
    (x : X) (hx : x ∈ Q) (hxp : F x ∈ connectedComponentIn (K \ g ⁻¹' S) p) :
    connectedComponentIn Q x ⊆ g '' N := by
  have hmap : MapsTo F Q (K \ g ⁻¹' S) := by
    intro y hy
    refine ⟨hFK (hQR hy),?_⟩
    change g (F y) ∉ S
    rw [hgF y (hQR hy)]
    exact fun hs => disjoint_left.mp hQS hy hs
  have xO : MapsTo F (connectedComponentIn Q x)
      (connectedComponentIn (K \ g ⁻¹' S) p) := by
    intro y hy
    have hmem := connectedComponentIn_mono (F x) (image_subset_iff.mpr hmap)
      (hF.continuousOn.mapsTo_connectedComponentIn hx hy)
    exact (connectedComponentIn_eq hxp).symm.subset hmem
  intro y hy
  have hyQ := connectedComponentIn_subset Q x hy
  exact ⟨F y,aIF ⟨xO hy,mem_image_of_mem F hyQ⟩,hgF y (hQR hyQ)⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 4000000 in
theorem aaUN
    {E X A ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qa X] [T2Space X]
    [Qa A] [LocallyPathConnectedSpace A] [Finite κ]
    {e : ι → Qb X V3} {R : Set X}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (g : E → X) (hg : ContinuousOn g K.space) (hgR : MapsTo g K.space R)
    (F : X → E) (hFc : Qi F) (hFK : MapsTo F R K.space)
    (hFg : ∀ x ∈ K.space, F (g x) = x) (hgF : ∀ x ∈ R, g (F x) = x)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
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
    (bad : Set (ConnectedComponents (K.space \ g ⁻¹' ⋃ i,S i : Set E)))
    (hbad : ∀ (s : K.acf 3)
      (y : (convexHull ℝ (s.1 : Set E) \ ⋃ i,(D s).arc i : Set E)),
      ConnectedComponents.mk y ∈ (D s).exceptional →
      ∀ hy : (y : E) ∈ K.space \ g ⁻¹' ⋃ i,S i,
        ConnectedComponents.mk (⟨y,hy⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∈ bad)
    (p : (⋃ j,as0 (C j) : Set E))
    (iQb : ∀ hp : (p : E) ∈ K.space \ g ⁻¹' ⋃ i,S i,
      ConnectedComponents.mk (⟨p,hp⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉ bad) :
    ∃ (r : E → E), fF r (⋃ j,akL (H j)) ∧
      (∀ j x, r (C j x) = H j x) ∧
      ∃ i, ∃ Q : sphere (0 : V3) 1 ≃ₜ connectedComponentIn (⋃ j,as0 (C j)) (p : E),
        Q.f8 ∧ Q.symm.f8 ∧ ∀ z, r (Q z) = F ((sS i).parametrization z) := by
  classical
  let : Finite (K.acf 4) := K.bwK hK 4
  let (t : K.acf 4) : Finite (B.asI t) := B.dIw t
  let : Finite (auL K g (⋃ i,S i) D B.asI B.ball) := by
    unfold auL
    infer_instance
  have hgi : InjOn g K.space := by
    intro x hx y hy hxy
    exact (hFg x hx).symm.trans ((congrArg F hxy).trans (hFg y hy))
  have adJ j y : g (H j y) ∈ ⋃ i,S i ↔
      (y : E × ℝ).2 = 0 ∨ (y : E × ℝ).2 = 1 := by
    have kS := B.mM2 hK hgi D j (i₀ j) (i₁ j)
      (hne j) (hcap j).1 (hcap j).2
    have hm : (H j y : E) ∈ B.ball j.1.1 j.1.2 ∩ g ⁻¹' (⋃ i,S i) ↔
        (H j y : E) ∈ B.cut j.1.1 (i₀ j) ∪ B.cut j.1.1 (i₁ j) := by rw [kS]
    simpa only [mem_inter_iff,(H j y).property,true_and,mem_union,mem_preimage,hzero,hone] using hm
  have kO : Disjoint (⋃ j,akL (H j)) (g ⁻¹' ⋃ i,S i) := by
    apply disjoint_left.mpr
    rintro x hx hs
    obtain ⟨j,y,rfl⟩ := mem_iUnion.mp hx
    have ht := (adJ j (a56 _ y)).mp hs
    have hb := iQc ⟨(y : E × ℝ).2,y.property.2⟩
    change (bKb _ : ℝ) = 0 ∨ (bKb _ : ℝ) = 1 at ht
    rcases ht with ht | ht
    · linarith [hb.1]
    · linarith [hb.2]
  obtain ⟨r,hr,_,hrv,_,_,_,_⟩ := aaUO K hK g hgi D G
    hW hZ hL axC B i₀ i₁ H hH hzero hone flip oA C hC hCv kO
  obtain ⟨gTb,fut,_,_,_,_,_,_,_,_,acg⟩ := qYi.{0}
    K hK g hgi D G hW hZ hL axC B i₀ i₁ hne hcap H hzero hone flip oA C hCv
    r hr.continuousOn hrv
  obtain ⟨Γ,bsF,iQd⟩ := acg p
  have hBK : (⋃ j : auL K g (⋃ i,S i) D B.asI B.ball,
      B.ball j.1.1 j.1.2) ⊆ K.space := by
    rintro x ⟨_,⟨j,rfl⟩,hx⟩
    exact K.convexHull_subset_space j.1.1.2.1 (B.b3h j.1.1 j.1.2 hx)
  have hpK : (p : E) ∈ K.space := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp p.property
    exact hBK (mem_iUnion.mpr ⟨j,bul (H j) (eCw (C j) hj)⟩)
  have e1X : (p : E) ∈ K.space \ g ⁻¹' ⋃ i,S i :=
    ⟨hpK,fun hs => disjoint_left.mp kO
      (iUnion_mono (fun j => eCw (C j)) p.property) hs⟩
  have hcover : connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E) ⊆
      (⋃ j : auL K g (⋃ i,S i) D B.asI B.ball,
        B.ball j.1.1 j.1.2) \ g ⁻¹' ⋃ i,S i := by
    intro x hx
    have kgo := connectedComponentIn_subset _ _ hx
    have alR := (Topology.cU7 e1X kgo).mp hx
    have aaUP : ConnectedComponents.mk (⟨x,kgo⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉ bad := by
      simpa only [alR] using iQb e1X
    obtain ⟨j,hj⟩ := kdX K g hgi hpure D B bad
      (fun s y hy => hbad s y hy _) ⟨x,kgo⟩ aaUP
    exact ⟨mem_iUnion.mpr ⟨j,hj⟩,kgo.2⟩
  refine ⟨r,hr,hrv,?_⟩
  exact aaUQ g hg hgR F hFc hFK hFg hgF hF
    S sS hdis H C hC hBK r hr hrv adJ gTb fut O N W hO hON hOR hSO hcenter p
    hcover Γ bsF iQd
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
theorem ab3l
    {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (H : X ≃ₜ E × unitInterval) (k : C(unitInterval, X)) (d : unitInterval)
    (hzero : (H (k 0)).2 = d) (hone : (H (k 1)).2 = d) :
    let b : C(unitInterval, X) :=
      ⟨fun t => H.symm ((H (k t)).1, d), by fun_prop⟩
    Nonempty (b.HomotopyRel k ({0, 1} : Set unitInterval)) := by
  intro b
  let height : unitInterval × unitInterval → unitInterval := fun z =>
    ⟨(1 - (z.1 : ℝ)) * d + (z.1 : ℝ) * (H (k z.2)).2,
      by simpa only [smul_eq_mul] using
        (convex_Icc (0 : ℝ) 1) d.property (H (k z.2)).2.property
          (sub_nonneg.mpr z.1.property.2) z.1.property.1
          (show 1 - (z.1 : ℝ) + (z.1 : ℝ) = 1 by ring)⟩
  have ju : Continuous height := by
    apply Continuous.subtype_mk
    fun_prop
  refine ⟨{
    toFun := fun z => H.symm ((H (k z.2)).1, height z)
    continuous_toFun := H.symm.continuous.comp
      ((H.continuous.comp (k.continuous.comp continuous_snd)).fst.prodMk ju)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    change H.symm ((H (k t)).1, height (0, t)) = H.symm ((H (k t)).1, d)
    congr 1
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [height]
  · intro t
    have ht : height (1, t) = (H (k t)).2 := by
      apply Subtype.ext
      simp [height]
    change H.symm ((H (k t)).1, height (1, t)) = k t
    rw [ht, Prod.mk.eta, H.symm_apply_apply]
  · intro s t ht
    have htd : (H (k t)).2 = d := by
      rcases ht with rfl | rfl
      · exact hzero
      · exact hone
    have hs : height (s, t) = d := by
      apply Subtype.ext
      change (1 - (s : ℝ)) * d + (s : ℝ) * (H (k t)).2 = (d : ℝ)
      rw [htd]
      ring
    change H.symm ((H (k t)).1, height (s, t)) = H.symm ((H (k t)).1, d)
    rw [hs]
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
theorem ab0N
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    (phi : C(H0, H0))
    (g : C(frontier R, C0 × C0)) (hg : IsCoveringMap g)
    (ag6 : ∀ z : frontier R, g z = (Q0 (q5 phi z)).1)
    (a b : C0) (hab : a ≠ b)
    (products : ∀ x ∈ R, ∃ B : Set X0,
      ∃ H : connectedComponentIn R x ≃ₜ B × unitInterval,
        (∀ z : connectedComponentIn R x, (z : X0) ∈ frontier R ↔
          (H z).2 = 0 ∨ (H z).2 = 1) ∧
        (∀ z : connectedComponentIn R x, (H z).2 = 0 →
          rG phi z = a) ∧
        (∀ z : connectedComponentIn R x, (H z).2 = 1 →
          rG phi z = b)) :
    ¬ c5Z e R phi := by
  rintro ⟨param, k, _, _, hk, hkR, bbt, _, ⟨F⟩⟩
  let P := connectedComponentIn R (k 0)
  have hkP : range k ⊆ P :=
    (isPreconnected_range k.continuous).subset_connectedComponentIn (mem_range_self 0) hkR
  obtain ⟨B, H, hmark, clw, cP1⟩ := products (k 0) (hkR (mem_range_self 0))
  let kP : C(unitInterval, P) :=
    ⟨fun t => ⟨k t, hkP ⟨t, rfl⟩⟩, k.continuous.subtype_mk _⟩
  have h0 : (H (kP 0)).2 = 0 ∨ (H (kP 0)).2 = 1 :=
    (hmark _).mp ((bbt 0).mpr (Or.inl rfl))
  have h1 : (H (kP 1)).2 = 0 ∨ (H (kP 1)).2 = 1 :=
    (hmark _).mp ((bbt 1).mpr (Or.inr rfl))
  have rP : rG phi (kP 1) = rG phi (kP 0) :=
    congrArg (fun y => (Q0 y).2)
      (F.fst_eq_snd (show (1 : unitInterval) ∈ ({0, 1} : Set unitInterval) from Or.inr rfl))
  have aap : (H (kP 0)).2 = (H (kP 1)).2 := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact h0.trans h1.symm
    · exact False.elim (hab (((clw _ h0).symm.trans rP.symm).trans (cP1 _ h1)))
    · exact False.elim (hab (((clw _ h1).symm.trans rP).trans (cP1 _ h0)))
    · exact h0.trans h1.symm
  let d := (H (kP 0)).2
  let bP : C(unitInterval, P) := ⟨fun t => H.symm ((H (kP t)).1, d), by fun_prop⟩
  obtain ⟨G⟩ := ab3l H kP d rfl aap.symm
  have hbP (t : unitInterval) : (bP t : X0) ∈ frontier R := by
    apply (hmark _).mpr
    change (H (H.symm ((H (kP t)).1, d))).2 = 0 ∨
      (H (H.symm ((H (kP t)).1, d))).2 = 1
    rw [H.apply_symm_apply]
    exact h0
  let bF : C(unitInterval, frontier R) :=
    ⟨fun t => ⟨bP t, hbP t⟩, (continuous_subtype_val.comp bP.continuous).subtype_mk _⟩
  have hne : k 0 ≠ k 1 := fun h => zero_ne_one (hk.injective h)
  apply ab3n phi g hg ag6 k hne
    (q5 phi (k 0)) F
  exact ⟨bF, ⟨G.compContinuousMap (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X0))⟩⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab2o
    {E ι κ : Type*} [TopologicalSpace E] [Zero E]
    (e : ι → OpenPartialHomeomorph X0 V3) (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {alpha beta : ℝ} (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < p)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p alpha beta))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p alpha beta) =
      rG phi ⁻¹' {(alpha : C0), (beta : C0)})
    (hI : ∀ side : Bool, alo e (rG phi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)))
    (hinj : ∀ side : Bool, ∀ x : (rG phi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X0)) x))
    (K : Bool → Set E) (hK : ∀ s, IsCompact (K s))
    {rho : ℝ} (jD : 0 < rho) (c : Bool → E × ℝ → X0)
    (hi : ∀ s, IsEmbedding (fun z : (K s ×ˢ Icc (-rho) rho : Set (E × ℝ)) => c s z))
    (hopen : ∀ s eps, 0 < eps → eps ≤ rho → IsOpen (c s '' (K s ×ˢ Ioo (-eps) eps)))
    (H : ∀ s, K s ≃ₜ
      (rG phi ⁻¹' {if s then (beta : C0) else (alpha : C0)} : Set X0))
    (hzero : ∀ s (x : K s), c s (x, 0) = H s x)
    (g : ∀ s, C(K s, C0 × C0)) (hg : ∀ s, IsCoveringMap (g s))
    (ad7 : ∀ s (x : K s) t, t ∈ Icc (-rho) rho →
      Q0 (q5 phi (c s (x, t))) =
        (g s x, (if s then (beta : C0) else (alpha : C0)) +
          (((if s then -1 else 1) * t : ℝ) : C0))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rho ∧ ∀ side : Bool,
      let R := rG phi ⁻¹' AddCircle.nV p
        (if side then beta else alpha) (if side then alpha + p else beta)
      let B := Sum.inl '' K false ∪ Sum.inr '' K true
      ∃ (collar : (E ⊕ E) × ℝ → X0) (cover : C(B, C0 × C0)),
        IsCompact B ∧ B.Nonempty ∧ ContinuousOn collar (B ×ˢ Icc (-r) r) ∧
        IsEmbedding (fun z : (B ×ˢ Icc (-r) r : Set ((E ⊕ E) × ℝ)) => collar z) ∧
        IsOpen (collar '' (B ×ˢ Ioo (-r) r)) ∧
        collar '' (B ×ˢ ({0} : Set ℝ)) = frontier R ∧
        (∀ z ∈ B ×ˢ Icc (-r) r, collar z ∈ R ↔ 0 ≤ z.2) ∧
        IsCoveringMap cover ∧
        (∀ x : B, ∀ t ∈ Icc (-r) r,
          (Q0 (q5 phi (collar (x, t)))).1 = cover x) ∧
        (d0p e d phi R
          (if side then beta else alpha) (if side then alpha + p else beta) ∨
          c5Z e R phi) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : Zero (E ⊕ E) := ⟨Sum.inl 0⟩
  have hcomp := ejM p (rG phi) ha hab hb cW
  have kpM (side : Bool) : frontier (rG phi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)) =
        rG phi ⁻¹' {(alpha : C0), (beta : C0)} := by
    cases side
    · exact cW
    · change frontier (rG phi ⁻¹'
        AddCircle.nV p beta (alpha + p)) = _
      rw [← hcomp, he.cLC]
      exact cW
  obtain ⟨r, hr, a2A, ccP⟩ := rqE
    phi F ha hab hb K hK jD c hi hopen H hzero g hg ad7 kpM
  refine ⟨r, hr, a2A, ?_⟩
  intro side R B
  obtain ⟨collar, cover, hB, bu2, hc, hci, hco, cSI, dTn, hcover, kpN⟩ := ccP side
  refine ⟨collar, cover, hB, bu2, hc, hci, hco, cSI, dTn, hcover, kpN, ?_⟩
  have hmark : frontier R ⊆ rG phi ⁻¹'
      {((if side then beta else alpha : ℝ) : C0), ((if side then alpha + p else beta : ℝ) : C0)} := by
    rw [kpM side]
    cases side
    · exact Subset.rfl
    · simp only [if_true, AddCircle.coe_add_period, pair_comm]
      exact Subset.rfl
  have j8 : ∃ cut : ℝ, cut < (if side then beta else alpha) ∧
      (if side then beta else alpha) < (if side then alpha + p else beta) ∧
      (if side then alpha + p else beta) < cut + p := by
    cases side
    · exact ⟨0, ha, hab, by simpa using hb⟩
    · refine ⟨(alpha + beta) / 2, ?_, ?_, ?_⟩ <;> dsimp <;> linarith
  obtain ⟨cut, j8, horder, oT⟩ := j8
  exact ab2p e d hd phi jw F (hI side)
    j8 horder oT Subset.rfl hmark (hinj side) hB bu2 hr collar hc hci hco cSI
    dTn cover hcover kpN
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
private theorem nbf
    {X Y : Type*} [Qa X] {A : Set X} (hA : IsClosed A)
    {f : X → Y} (hf : IsLocallyInjective (fun x : A => f x)) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f (U ∩ A) := by
  exact _root_.dO.iU1 hA hf x
theorem rsI
    {X Y : Type*} [Qa X] {S B C : Set X}
    (hB : IsClosed B) (hC : IsClosed C) (hcover : S ⊆ B ∪ C)
    {f : X → Y}
    (hfB : IsLocallyInjective (fun x : B => f x))
    (hfC : IsLocallyInjective (fun x : C => f x))
    (hsat : ∀ x ∈ S, ∀ y ∈ S, x ∈ C → f x = f y → y ∈ C) :
    IsLocallyInjective (fun x : S => f x) := by
  intro x
  obtain ⟨U, hU, hxU, hiU⟩ := nbf hB hfB (x : X)
  obtain ⟨V, hV, hxV, hiV⟩ := nbf hC hfC (x : X)
  refine ⟨Subtype.val ⁻¹' (U ∩ V),
    (hU.inter hV).preimage continuous_subtype_val, ⟨hxU, hxV⟩, ?_⟩
  intro y hy z hz heq
  apply Subtype.ext
  by_cases hyC : (y : X) ∈ C
  · exact hiV ⟨hy.2, hyC⟩ ⟨hz.2, hsat y y.property z z.property hyC heq⟩ heq
  by_cases hzC : (z : X) ∈ C
  · exact False.elim (hyC (hsat z z.property y y.property hzC heq.symm))
  exact hiU ⟨hy.1, (hcover y.property).resolve_right hyC⟩
    ⟨hz.1, (hcover z.property).resolve_right hzC⟩ heq
theorem ab6D
    {X Y η : Type*} [Qa X] [Finite η]
    (M : η → Set X) (hM : ∀ i, IsClosed (M i))
    (hdis : Pairwise (fun i k => Disjoint (M i) (M k)))
    {f : X → Y} (hf : ∀ i, IsLocallyInjective (fun x : M i => f x)) :
    IsLocallyInjective (fun x : (⋃ i, M i) => f x) := by
  classical
  intro x
  obtain ⟨i, hxi⟩ := mem_iUnion.mp x.property
  obtain ⟨U, hU, hxU, hiU⟩ := nbf (hM i) (hf i) (x : X)
  let bad : Set X := ⋃ k : {k : η // k ≠ i}, M k
  have hbad : IsClosed bad := isClosed_iUnion_of_finite (fun k => hM k)
  have hxnot : (x : X) ∉ bad := by
    intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hdis k.property) hk hxi
  have hsub (y : (⋃ i, M i)) (hy : (y : X) ∉ bad) : (y : X) ∈ M i := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp y.property
    by_cases hki : k = i
    · exact hki ▸ hk
    · exact False.elim (hy (mem_iUnion.mpr ⟨⟨k, hki⟩, hk⟩))
  refine ⟨Subtype.val ⁻¹' (U ∩ badᶜ),
    (hU.inter hbad.isOpen_compl).preimage continuous_subtype_val, ⟨hxU, hxnot⟩, ?_⟩
  intro y hy z hz heq
  exact Subtype.ext (hiU ⟨hy.1, hsub y hy.2⟩ ⟨hz.1, hsub z hz.2⟩ heq)
theorem rsK
    {X Y η : Type*} [Qa X] [Finite η]
    {S B : Set X} (hB : IsClosed B) (M : η → Set X)
    (hM : ∀ i, IsClosed (M i))
    (hdis : Pairwise (fun i k => Disjoint (M i) (M k)))
    (hcover : S ⊆ B ∪ ⋃ i, M i) {f : X → Y}
    (hfB : IsLocallyInjective (fun x : B => f x))
    (hf : ∀ i, IsLocallyInjective (fun x : M i => f x))
    (hsat : ∀ x ∈ S, ∀ y ∈ S, x ∈ ⋃ i, M i → f x = f y → y ∈ ⋃ i, M i) :
    IsLocallyInjective (fun x : S => f x) :=
  rsI hB
    (isClosed_iUnion_of_finite hM) hcover hfB
    (ab6D M hM hdis hf) hsat
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Disk" => Metric.closedBall (0 : V2) 1
local notation "Ann" => wZ.m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab6E
    {E : Type*} [Qa E] {K : Set E} (hK : Qf K)
    {R : Set X0} {r : ℝ} (hr : 0 ≤ r) (c : E × ℝ → X0)
    (hc : ContinuousOn c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (phi psi : C(H0, H0))
    (F : (q5 phi).HomotopyRel
      (q5 psi) (interior R)ᶜ)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, (Q0 (q5 phi (c (x, 0)))).1 = g x) :
    IsLocallyInjective (fun x : frontier R => q5 psi x) := by
  obtain ⟨G, hG, axV⟩ := ab5Y
    hK hr c hc hi hzero phi psi F g hg ad7
  intro x
  obtain ⟨U, hU, hx, hinj⟩ := hG.isLocalHomeomorph.isLocallyInjective x
  refine ⟨U, hU, hx, fun y hy z hz heq => hinj hy hz ?_⟩
  rw [axV, axV]
  exact congrArg (fun z : X0 => (Q0 z).1) heq
private theorem ab6F
    {N S : Set X0} {phi psi : C(H0, H0)} {u v : ℝ}
    (apq : aau psi = aau phi)
    {n : Bool → ℕ} (j q : (Σ s : Bool, Fin (n s)) → V2 → X0)
    (acg : ∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Disk) =
      N ∩ aau phi ⁻¹' {((if s then v else u : ℝ) : C0)})
    (hclosed : ∀ i, IsClosed (j i '' Disk))
    (hdis : Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)))
    (hq : ∀ i, InjOn (q i) Disk)
    (hvalue : ∀ i (z : Disk), q5 psi (j i z) = q i z)
    (hold : IsLocallyInjective (fun x : frontier N => q5 psi x))
    (hSN : S ⊆ N) (hcover : S ⊆ frontier N ∪ ⋃ i, j i '' Disk) :
    IsLocallyInjective (fun x : S => q5 psi x) := by
  have oL : (⋃ i : Σ s : Bool, Fin (n s), j i '' Disk) =
      (N ∩ aau phi ⁻¹' {(u : C0)}) ∪
        (N ∩ aau phi ⁻¹' {(v : C0)}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨s, i⟩, hi⟩ := mem_iUnion.mp hx
      have hs := (acg s).subset (mem_iUnion.mpr ⟨i, hi⟩)
      cases s
      · exact Or.inl hs
      · exact Or.inr hs
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ((acg false).symm.subset hx)
        exact mem_iUnion.mpr ⟨⟨false, i⟩, hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ((acg true).symm.subset hx)
        exact mem_iUnion.mpr ⟨⟨true, i⟩, hi⟩
  apply rsK isClosed_frontier
    (fun i => j i '' Disk) hclosed hdis hcover hold
  · intro i
    apply Function.Injective.IsLocallyInjective
    rintro ⟨x, z, hz, rfl⟩ ⟨y, w, hw, rfl⟩ heq
    exact Subtype.ext (congrArg (j i) (hq i hz hw
      ((hvalue i ⟨z, hz⟩).symm.trans (heq.trans (hvalue i ⟨w, hw⟩)))))
  · intro x hx y hy bzu heq
    have hqeq : aau phi x = aau phi y := by
      rw [← apq, bBy,
        bBy, heq]
    rw [oL] at bzu ⊢
    rcases bzu with bzu | bzu
    · exact Or.inl ⟨hSN hy, hqeq.symm.trans bzu.2⟩
    · exact Or.inr ⟨hSN hy, hqeq.symm.trans bzu.2⟩
theorem rsL
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {N : Set X0} {phi psi : C(H0, H0)} {u v : ℝ}
    (terminal : cFd e N phi u v)
    (apq : aau psi = aau phi)
    {n : Bool → ℕ} (j q : (Σ s : Bool, Fin (n s)) → V2 → X0)
    (acg : ∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Disk) =
      N ∩ aau phi ⁻¹' {((if s then v else u : ℝ) : C0)})
    (hclosed : ∀ i, IsClosed (j i '' Disk))
    (hdis : Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)))
    (hq : ∀ i, InjOn (q i) Disk)
    (hvalue : ∀ i (z : Disk), q5 psi (j i z) = q i z)
    (hold : IsLocallyInjective (fun x : frontier N => q5 psi x)) :
    let T := fun side : Bool => N ∩ aau psi ⁻¹'
      AddCircle.nV p (if side then v else u) (if side then u + p else v)
    IsLocallyInjective (fun x : (⋃ side, frontier (T side)) => q5 psi x) := by
  intro T
  apply ab6F apq j q acg hclosed hdis hq hvalue hold
  · apply iUnion_subset
    intro side x hx
    have nbg : IsClosed (T side) := by
      dsimp [T]
      rw [apq]
      exact (terminal.geometry.aHW side).1.closed
    exact (nbg.frontier_subset hx).1
  · apply iUnion_subset
    intro side x hx
    change x ∈ frontier (N ∩ aau psi ⁻¹' _) at hx
    rw [apq, (terminal.geometry.aHW side).2.1] at hx
    rcases hx with hx | hx | hx
    · exact Or.inl hx.2
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ((acg false).symm.subset hx)
      exact Or.inr (mem_iUnion.mpr ⟨⟨false, i⟩, hi⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ((acg true).symm.subset hx)
      exact Or.inr (mem_iUnion.mpr ⟨⟨true, i⟩, hi⟩)
theorem ab6G
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {N : Set X0} {phi psi : C(H0, H0)} {u v : ℝ}
    (terminal : cFd e N phi u v)
    (apq : aau psi = aau phi)
    {n : Bool → ℕ} (j q : (Σ s : Bool, Fin (n s)) → V2 → X0)
    (acg : ∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Disk) =
      N ∩ aau phi ⁻¹' {((if s then v else u : ℝ) : C0)})
    (hclosed : ∀ i, IsClosed (j i '' Disk))
    (hdis : Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)))
    (hq : ∀ i, InjOn (q i) Disk)
    (hvalue : ∀ i (z : Disk), q5 psi (j i z) = q i z)
    (hold : IsLocallyInjective (fun x : frontier N => q5 psi x))
    (side : Bool) :
    let T := N ∩ aau psi ⁻¹'
      AddCircle.nV p (if side then v else u) (if side then u + p else v)
    IsLocallyInjective (fun x : frontier T => q5 psi x) := by
  have h := rsL terminal apq j q
    acg hclosed hdis hq hvalue hold
  exact h.comp_right (continuous_inclusion (subset_iUnion _ side)) (Set.inclusion_injective _)
private theorem ab6H
    {X Y Z : Type*} [Qa X] [Qa Y]
    {A : Set X} (j : X → Y) (hj : Topology.IsEmbedding (fun x : A => j x))
    (f : Y → Z) (hf : IsLocallyInjective (fun x : A => f (j x))) :
    IsLocallyInjective (fun x : j '' A => f x) := by
  rintro ⟨_, x, hx, rfl⟩
  obtain ⟨U, hU, hxU, hiU⟩ := hf ⟨x, hx⟩
  obtain ⟨V, hV, hVU⟩ := hj.isInducing.isOpen_iff.mp hU
  refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, ?_, ?_⟩
  · exact show (⟨x, hx⟩ : A) ∈ (fun x : A => j x) ⁻¹' V from hVU.symm ▸ hxU
  · rintro ⟨_, y, hy, rfl⟩ hyV ⟨_, z, hz, rfl⟩ hzV heq
    apply Subtype.ext
    exact congrArg (fun x : A => j x) (hiU
      (hVU ▸ (show (⟨y, hy⟩ : A) ∈ (fun x : A => j x) ⁻¹' V from hyV))
      (hVU ▸ (show (⟨z, hz⟩ : A) ∈ (fun x : A => j x) ⁻¹' V from hzV)) heq)
private theorem ab6I
    {alpha beta aeY awi : ℝ} (oT : beta < alpha + p)
    (h0 : aeY ∈ Icc alpha beta) (h1 : awi ∈ Icc alpha beta)
    (hne : aeY ≠ awi) (theta : C0) :
    Function.Injective (bw4 aeY awi theta) := by
  exact ab6t oT h0 h1 hne theta
theorem ab6J
    (phi : C(H0, H0)) (j : ℝ × ℝ → X0)
    (hj : Topology.IsEmbedding (fun z : Ann => j z))
    {alpha beta aeY awi : ℝ} (oT : beta < alpha + p)
    (h0 : aeY ∈ Icc alpha beta) (h1 : awi ∈ Icc alpha beta)
    (hne : aeY ≠ awi) (theta : C0)
    (c : C(Ann, unitInterval × C0)) (hc : IsCoveringMap c)
    (oA : ∀ z : Ann, q5 phi (j z) =
      bw4 aeY awi theta (c z)) :
    IsLocallyInjective (fun x : j '' Ann => q5 phi x) := by
  apply ab6H j hj
  have h := hc.isLocalHomeomorph.isLocallyInjective.comp_left
    (ab6I oT h0 h1 hne theta)
  convert h using 1
  exact funext oA
theorem ab6K
    {ι η : Type*} [Finite η] {e : ι → OpenPartialHomeomorph X0 V3}
    {R : Set X0} {phi : C(H0, H0)} {a b : ℝ}
    (geometry : b3M e R phi a b)
    (j : η → ℝ × ℝ → X0)
    (hclosed : ∀ i, IsClosed (j i '' Ann))
    (hdis : Pairwise (fun i k => Disjoint (j i '' Ann) (j k '' Ann)))
    (oL : (⋃ i, j i '' Ann) =
      (R ∩ wM phi ⁻¹' {(a : C0)}) ∪
        (R ∩ wM phi ⁻¹' {(b : C0)}))
    (hold : IsLocallyInjective (fun x : frontier R => q5 phi x))
    (n8 : ∀ i, IsLocallyInjective (fun x : j i '' Ann => q5 phi x))
    (side : Bool) :
    let N := R ∩ wM phi ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)
    IsLocallyInjective (fun x : frontier N => q5 phi x) := by
  intro N
  have cW : frontier N = (N ∩ frontier R) ∪ ⋃ i, j i '' Ann := by
    rw [oL]
    exact (geometry.aHW side).2.1
  apply rsK isClosed_frontier
    (fun i => j i '' Ann) hclosed hdis
    (by rw [cW]; exact union_subset_union inter_subset_right subset_rfl) hold n8
  intro x hx y hy bzu heq
  have hyR : y ∈ R := ((geometry.aHW side).1.closed.frontier_subset hy).1
  have hqeq : wM phi x = wM phi y := by
    rw [bnI, bnI, heq]
  rw [oL] at bzu ⊢
  rcases bzu with bzu | bzu
  · exact Or.inl ⟨hyR, hqeq.symm.trans bzu.2⟩
  · exact Or.inr ⟨hyR, hqeq.symm.trans bzu.2⟩
theorem i0L.na6
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    {N : Set X0} {phi : C(H0, H0)} {u v alpha beta a b : ℝ}
    (good : i0L e d N phi u v alpha beta a b)
    (terminal : cFd e N phi u v)
    (hold : IsLocallyInjective (fun x : frontier N => q5 phi x)) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      aau psi = aau phi ∧
      N ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta ∧
      N ⊆ wM psi ⁻¹' AddCircle.nV p a b ∧
      Nonempty ((q5 phi).HomotopyRel
        (q5 psi) (interior N)ᶜ) ∧
      IsLocallyInjective (fun x : (⋃ side : Bool, frontier
        (N ∩ aau psi ⁻¹'
          AddCircle.nV p (if side then v else u) (if side then u + p else v))) =>
        q5 psi x) ∧
      ∀ side : Bool,
        let T := N ∩ aau psi ⁻¹'
          AddCircle.nV p (if side then v else u) (if side then u + p else v)
        IsLocallyInjective (fun x : frontier T => q5 psi x) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨n, j, acg, hdis, aDX, installed⟩ := good
  obtain ⟨_, _, q, _, psi, _, _, _, _, _, _, _, hq, _, aad, aXE, auY,
    apq, hvalue, fO, kJ, G, _, _⟩ := installed
  have rsN : IsLocallyInjective (fun x : frontier N => q5 psi x) := by
    have heq : (fun x : frontier N => q5 psi x) =
        (fun x : frontier N => q5 phi x) :=
      funext (fun x => (G.fst_eq_snd x.property.2).symm)
    rw [heq]
    exact hold
  refine ⟨psi, aad, aXE, auY, apq, fO, kJ, ⟨G⟩, ?_, ?_⟩
  · exact rsL terminal apq j q acg
      (fun i => (aDX i).2.2.2.2.1.isClosed) hdis hq hvalue rsN
  · exact ab6G terminal apq j q acg
      (fun i => (aDX i).2.2.2.2.1.isClosed) hdis hq hvalue rsN
theorem d0p.ab6m
    {ι κ E : Type*} [TopologicalSpace E]
    {e : ι → OpenPartialHomeomorph X0 V3} {d : κ → OpenPartialHomeomorph X0 V3}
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
            (∀ i0M : Bool,
              let T := N ∩ aau eta ⁻¹'
                AddCircle.nV p (if i0M then v else u)
                  (if i0M then u + p else v)
              ∀ x : T, Subsingleton (FundamentalGroup T x)) ∧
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
                IsLocallyInjective (fun x : frontier T => q5 psi x) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace Ann := dO.axd.compactSpace
  obtain ⟨a, ha, b, hb, _, oF, eta, _, n, j, aeY, awi, c, alb, _, _, ⟨e44⟩,
    jh, _, ⟨buz⟩, _, ⟨d0q⟩, _, _, _, daj, _, c7p, bex, geometry, _, _, _, acg, hdis,
    aDX, duO, terminal⟩ := data
  have oL : (⋃ i : Σ s : Bool, Fin (n s), j i '' Ann) =
      (R ∩ wM oF ⁻¹' {(a : C0)}) ∪
        (R ∩ wM oF ⁻¹' {(b : C0)}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨s, i⟩, hi⟩ := mem_iUnion.mp hx
      have hs := (acg s).subset (mem_iUnion.mpr ⟨i, hi⟩)
      cases s
      · exact Or.inl hs
      · exact Or.inr hs
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ((acg false).symm.subset hx)
        exact mem_iUnion.mpr ⟨⟨false, i⟩, hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ((acg true).symm.subset hx)
        exact mem_iUnion.mpr ⟨⟨true, i⟩, hi⟩
  have clw (i) : aeY i ∈ Icc alpha beta := by
    rcases (aDX i).2.2.2.1 with h | h
    · rw [h]; exact ⟨le_rfl, hab.le⟩
    · rw [show aeY i = beta from h]; exact ⟨hab.le, le_rfl⟩
  have cP1 (i) : awi i ∈ Icc alpha beta := by
    rcases (aDX i).2.2.2.2.1 with h | h
    · rw [h]; exact ⟨le_rfl, hab.le⟩
    · rw [show awi i = beta from h]; exact ⟨hab.le, le_rfl⟩
  have hclosed (i) : IsClosed (j i '' Ann) := by
    have h := (isCompact_range (aDX i).2.1.continuous).isClosed
    have hrange : range (fun z : Ann => j i z) = j i '' Ann := by
      ext x
      simp
    rwa [hrange] at h
  have hold := ab6E hK hr c0 hc0 hi0
    hzero phi oF e44 g hg ad7
  have n8 (i) : IsLocallyInjective (fun x : j i '' Ann => q5 oF x) :=
    ab6J oF (j i) (aDX i).2.1 oT
      (clw i) (cP1 i) (aDX i).2.2.2.2.2.1
      ((if i.1 then b else a : ℝ) : C0) (c i) (aDX i).2.2.2.2.2.2.1
      (aDX i).2.2.2.2.2.2.2.1
  refine ⟨a, ha, b, hb, oF, eta, alb, jh, ⟨buz⟩, ⟨e44.trans d0q⟩,
    daj.symm ▸ c7p, c7p, bex, geometry, ?_⟩
  intro s
  have hlocal := ab6K geometry j
    hclosed hdis oL hold n8 s
  have ab6L : IsLocallyInjective (fun x : frontier
      (R ∩ wM oF ⁻¹'
        AddCircle.nV p (if s then b else a) (if s then a + p else b)) =>
      q5 eta x) := by
    convert hlocal using 1
    exact funext (fun x => duO s x.property)
  obtain ⟨u, hu, v, hv, _, yP, _, bUb, good⟩ := terminal s
  obtain ⟨psi, aad, ⟨aXE⟩, auY, apq, fO, kJ, ⟨eEz⟩, hunion, kL⟩ :=
    good.na6 yP ab6L
  refine ⟨u, hu, v, hv, yP, bUb, psi, aad, ⟨buz.trans aXE⟩, auY,
    apq, fO, kJ, ⟨eEz⟩, ?_, hunion, kL⟩
  exact fun _ hx => (eEz.fst_eq_snd hx.2).symm.trans (duO s hx)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Src" => aef.source
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem acn7
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X} (F : Bool → Set X)
    (hR : Qf R) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F true))
    (bt9 : Disjoint (F false) (F true)) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann) (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F false ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1)
    (bRR : MapsTo f (Ann ∩ Last) (F true)) (cFj : MapsTo g (Ann ∩ Last) (F true))
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {p})
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false))
    (hW : IsOpen W) (hCW : f '' Ann ∩ g '' Ann ⊆ W) :
    ∃ k : P2 → X, e5 e k Ann ∧ IsEmbedding (fun x : Ann => k x) ∧
      MapsTo k Ann R ∧ (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      ∃ V : af0 e R W Ann Ann
          (Ann ∩ g ⁻¹' (k '' Ann)) (Ann ∩ k ⁻¹' (g '' Ann)) g k,
        V.map ((0, 0), 0) = p ∧ V.map ((0, 0), 1) ∈ F true ∧
        (∀ q ∈ Src, depth 8 (V.first q) = -1 ↔ q.1 = 0) ∧
        (∀ q ∈ Src, depth 8 (V.first q) = 1 ↔ q.1 = 1) ∧
        (∀ q ∈ Src, depth 8 (V.second q) = -1 ↔ q.1 = 0) ∧
        (∀ q ∈ Src, depth 8 (V.second q) = 1 ↔ q.1 = 1) := by
  classical
  obtain ⟨N, hN, hRN, hm, d, hd, hdc, hds, hdt, hdv, hdi, cW, hint, hRc⟩ :=
    he.acvg hR
  let : TopologicalSpace.MetrizableSpace N := hm
  let : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  let v : N → X := Subtype.val
  let R' := v ⁻¹' R
  let F' (b : Bool) := v ⁻¹' F b
  obtain ⟨K, hK, hKs⟩ := duB
  have hpR : p ∈ R := he.closed.frontier_subset
    (hF false (hpoint.symm.subset (mem_singleton p)).2)
  let p' : N := ⟨p, hRN hpR⟩
  obtain ⟨x, hx, _⟩ := (hpoint.symm.subset (mem_singleton p)).1.1
  let x₀ : K.space := ⟨x, hKs.symm.subset hx⟩
  obtain ⟨f', hf', hfi', ftF, hfv, hfim, eAD⟩ :=
    rAR hRN d hdc hdv cW K hK x₀ f
      (hKs.symm ▸ hf) (hKs.symm ▸ hfi) (hKs.symm ▸ hfR)
  obtain ⟨g', hg', d3S, rAS, hgv, hgim, rAT⟩ :=
    rAR hRN d hdc hdv cW K hK x₀ g
      (hKs.symm ▸ hg) (hKs.symm ▸ hgi) (hKs.symm ▸ hgR)
  rw [hKs] at hf' hfi' ftF hfv hfim eAD hg' d3S rAS hgv hgim rAT
  have hfv' (z) (hz : z ∈ Ann) : (f' z : X) = f z := hfv hz
  have cFh (z) (hz : z ∈ Ann) : (g' z : X) = g z := hgv hz
  have hF' (b) : F' b ⊆ frontier R' := by
    intro z hz
    exact cW.symm.subset (hF b hz)
  have acvh : IsOpen ((Subtype.val : frontier R' → N) ⁻¹' F' true) := by
    let q : frontier R' → frontier R := fun z => ⟨z.val.val, cW.subset z.property⟩
    have hq : Qi q :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact aRc.preimage hq
  have aKY : Disjoint (F' false) (F' true) := bt9.preimage v
  have hp' : ((f' '' Ann) ∩ (g' '' Ann)) ∩ F' false = {p'} := by
    rw [hfim, hgim]
    change (v ⁻¹' (f '' Ann) ∩ v ⁻¹' (g '' Ann)) ∩ v ⁻¹' F false = {p'}
    rw [← preimage_inter, ← preimage_inter, hpoint]
    ext z
    change (z : X) = (p' : X) ↔ z = p'
    exact Subtype.val_injective.eq_iff
  have bFu : ∀ z ∈ Ann ∩ frontier Ann, f' z ∈ g' '' Ann →
      ∃ B : aes d (g' '' Ann) (f' '' Ann) (f' z) true,
        (∀ w ∈ B.coordinates.source, B.chart.symm w ∈ R' ↔ 0 ≤ (B.coordinates w).1.2) ∧
        ∀ w ∈ B.coordinates.source, B.chart.symm w ∈ frontier R' ↔ (B.coordinates w).1.2 = 0 := by
    intro z hz hzg
    have nfD : f z ∈ g '' Ann := by
      rw [hgim] at hzg
      exact (hfv' z hz.1) ▸ hzg
    obtain ⟨C, hCR, hCF⟩ :
        ∃ C : aes e (g '' Ann) (f '' Ann) (f' z : X) true,
          (∀ w ∈ C.coordinates.source, C.chart.symm w ∈ R ↔ 0 ≤ (C.coordinates w).1.2) ∧
          ∀ w ∈ C.coordinates.source, C.chart.symm w ∈ frontier R ↔ (C.coordinates w).1.2 = 0 := by
      rw [hfv' z hz.1]
      exact fq z hz nfD
    obtain ⟨B, hsub, jU, hinv⟩ := C.rAU hN d hdt hdi (f' z)
    rw [hgim, hfim]
    refine ⟨B, ?_, ?_⟩
    · intro w hw
      change (B.chart.symm w : X) ∈ R ↔ _
      rw [hinv w hw, jU]
      exact hCR w (hsub hw)
    · intro w hw
      rw [cW]
      change (B.chart.symm w : X) ∈ frontier R ↔ _
      rw [hinv w hw, jU]
      exact hCF w (hsub hw)
  have iM7 : ∀ z ∈ Ann \ frontier Ann, f' z ∈ g' '' Ann →
      Nonempty (aes d (g' '' Ann) (f' '' Ann) (f' z) false) := by
    intro z hz hzg
    have nfD : f z ∈ g '' Ann := by
      rw [hgim] at hzg
      exact (hfv' z hz.1) ▸ hzg
    obtain ⟨C⟩ := hinterior z hz nfD
    have C' : aes e (g '' Ann) (f '' Ann) (f' z : X) false :=
      (hfv' z hz.1).symm ▸ C
    obtain ⟨B, _⟩ := C'.rAU hN d hdt hdi (f' z)
    rw [← hgim, ← hfim] at B
    exact ⟨B⟩
  have aBq : ∀ z ∈ Ann, f' z ∈ frontier R' ↔ z ∈ frontier Ann :=
    fun z hz => (eAD z hz).trans (hfp z hz)
  have aQQ : ∀ z ∈ Ann, g' z ∈ frontier R' ↔ z ∈ frontier Ann :=
    fun z hz => (rAT z hz).trans (hgp z hz)
  have acvi : ∀ z ∈ Ann, f' z ∈ F' false ↔ depth 8 z = -1 := by
    intro z hz
    change (f' z : X) ∈ F false ↔ _
    rw [hfv' z hz]
    exact aZ8 z hz
  have acvj : ∀ z ∈ Ann, g' z ∈ F' false ↔ depth 8 z = -1 := by
    intro z hz
    change (g' z : X) ∈ F false ↔ _
    rw [cFh z hz]
    exact a5U z hz
  have acvk : MapsTo f' (Ann ∩ Last) (F' true) := by
    intro z hz
    change (f' z : X) ∈ F true
    rw [hfv' z hz.1]
    exact bRR hz
  have acvl : MapsTo g' (Ann ∩ Last) (F' true) := by
    intro z hz
    change (g' z : X) ∈ F true
    rw [cFh z hz.1]
    exact cFj hz
  have hCW' : f' '' Ann ∩ g' '' Ann ⊆ v ⁻¹' W := by
    rw [hfim, hgim]
    exact fun _ hz => hCW hz
  obtain ⟨k', hk', hki', fyI, _, _, i2J, _, _, _, _, _, _, _, U,
      hu0, hu1, _, _, eqV, dh2, i2u, eqW, _⟩ :=
    acvb F' hRc hd hF' acvh
      aKY hf' hg' hfi' d3S ftF rAS aBq aQQ acvi acvj
      acvk acvl p' hp' bFu iM7 (hW.preimage continuous_subtype_val) hCW'
  let k : P2 → X := v ∘ k'
  have hmem (z : N) : (z : X) ∈ k '' Ann ↔ z ∈ k' '' Ann := by
    constructor
    · rintro ⟨w, hw, hval⟩
      exact ⟨w, hw, Subtype.ext hval⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
  have hC : Ann ∩ g' ⁻¹' (k' '' Ann) = Ann ∩ g ⁻¹' (k '' Ann) := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨hz, ?_⟩
      change g z ∈ k '' Ann
      rw [← cFh z hz]
      exact (hmem (g' z)).mpr hh
    · rintro ⟨hz, hh⟩
      exact ⟨hz, (hmem (g' z)).mp ((cFh z hz).symm ▸ hh)⟩
  have hD : Ann ∩ k' ⁻¹' (g' '' Ann) = Ann ∩ k ⁻¹' (g '' Ann) := by
    rw [hgim]
    rfl
  let U' := U.acvn hds hdv cW hgv (fun _ _ => rfl : EqOn (v ∘ k') k Ann)
  let V : af0 e R W Ann Ann
      (Ann ∩ g ⁻¹' (k '' Ann)) (Ann ∩ k ⁻¹' (g '' Ann)) g k :=
    { first := U'.first
      second := U'.second
      map := U'.map
      cVp := U'.cVp
      cVq := U'.cVq
      dgz := U'.dgz
      dgA := U'.dgA
      ciU := U'.ciU
      cEi := U'.cEi
      pl := U'.pl
      embedding := U'.embedding
      cwC := U'.cwC
      dX4 := U'.dX4
      cwD := U'.cwD
      cEj := U'.cEj
      d0w := U'.d0w
      d0x := U'.d0x
      b3j := U'.b3j.trans hC
      ciV := U'.ciV.trans hD
      cVr := U'.cVr
      cVs := U'.cVs
      brS := U'.brS }
  refine ⟨k, rAV hds hdv hk',
    IsEmbedding.subtypeVal.comp hki', fyI, ?_, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hh := i2J z hz
    rw [cW] at hh
    exact hh
  · exact congrArg Subtype.val hu0
  · exact hu1
  · exact eqV
  · exact dh2
  · exact i2u
  · exact eqW
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem acjX
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {Q : Set X} {j : V2 → X}
    (P : uY e Q j)
    (hopen : IsOpen ((Subtype.val : frontier Q → X) ⁻¹'
      (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)))))
    (arms : Bool → P2 → X) (L : ∀ b, fyA P (arms b) (a2l b)) :
    ∃ (orientation : Bool → Bool) (v : Bool → ℝ) (F : E → X),
      (∀ b, 0 < v b ∧ v b < 1/2 ∧ v b ≤ (L b).width) ∧
      e5 e F (Rim ×ˢ I) ∧ InjOn F (Rim ×ˢ I) ∧
      MapsTo F (Rim ×ˢ I) (frontier Q) ∧ (∀ z ∈ Rim, F (z,0)=j z) ∧
      IsOpen ((Subtype.val : frontier Q → X) ⁻¹' (F '' (Rim ×ˢ Ioo (-1 : ℝ) 1))) ∧
      (∀ b a t, t ∈ J → ∀ u ∈ Icc (0 : ℝ) (v b),
        F (a2l b t,2 * (sign a*u)) = arms b (sign (orientation b)*(sign a*u),t)) := by
  classical
  choose o v hv hvs hvL H hH hfix aar using fun b => (L b).acjK
  obtain ⟨G,hG,lC,nT⟩ := rex
    (fun i => H i.1 i.2) (fun i => hH i.1 i.2) (fun i => hfix i.1 i.2)
  obtain ⟨F,hF,hFi,hFQ,hFc,hFo,oA⟩ :=
    reb P hopen G hG
      (fun z hz => nT ⟨(z,0),hz,by norm_num⟩ (Or.inl rfl))
      (fun p hp => nT p (Or.inr hp))
  refine ⟨o,v,F,fun b => ⟨hv b,hvs b,hvL b⟩,hF,hFi,hFQ,hFc,hFo,?_⟩
  intro b a t ht u hu
  have hp : (t,u) ∈ aPo :=
    ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hu.1,hu.2.trans (hvs b).le⟩
  have hB : (a2l b t,2*(sign a*u)) ∈ Rim ×ˢ I := by
    refine ⟨i1Y ht,?_⟩
    cases a <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,mem_Icc]
    all_goals constructor <;> linarith [hu.1,hu.2,hvs b]
  have hsource : cE0 (a2l b t,2*(sign a*u)) = bNF (b,a) (t,u) := by
    simp only [i14,bNF,iWp b ht]
    congr 1
    ring
  rw [oA _ hB]
  change P.map (G (⟨cE0 (a2l b t,2*(sign a*u)),
    eiP.mpr hB⟩ : bzo)) = _
  have abK :
      (⟨cE0 (a2l b t,2*(sign a*u)),eiP.mpr hB⟩ : bzo) =
      ⟨bNF (b,a) (t,u),e3V ▸
        mem_iUnion.mpr ⟨(b,a),mem_image_of_mem (bNF (b,a)) hp⟩⟩ :=
    Subtype.ext hsource
  rw [abK]
  exact (congrArg P.map (lC (b,a) ⟨(t,u),hp⟩)).trans
    (aar b a ⟨(t,u),hp⟩ ⟨ht,hu⟩)
theorem acjY
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qf R) (he : j3 e R) {r δ t₀ t₁ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hr1 : r < 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (j : Bool) {k : P2 → X}
    (hk : e5 e k (J ×ˢ J))
    (hki : IsEmbedding (fun p : J ×ˢ J => k p))
    (hkQ : MapsTo k (J ×ˢ J) (R \ U.map '' aht.akT r))
    (aRx : ∀ p ∈ J ×ˢ J,
      k p ∈ frontier (R \ U.map '' aht.akT r) ↔ p ∈ frontier (J ×ˢ J))
    (himage : k '' (J ×ˢ J) =
      (if j then f₁ '' T else f₀ '' S) ∩ (R \ U.map '' aht.akT r))
    (hleft : ∀ t ∈ J, k (0,t) = a2n U r (true,if j then false else true)
      (0,(1-t)*t₀+t*t₁))
    (hright : ∀ t ∈ J, k (1,t) = a2n U r (false,if j then true else false)
      (0,(1-t)*t₀+t*t₁)) :
    ∃ (orientation : Bool → Bool) (v : Bool → ℝ) (F : E → X),
      (∀ b, 0 < v b ∧ v b < 1/2) ∧
      e5 e F (Rim ×ˢ I) ∧ InjOn F (Rim ×ˢ I) ∧
      MapsTo F (Rim ×ˢ I) (frontier (R \ U.map '' aht.akT r)) ∧
      (∀ z ∈ Rim, F (z,0)=(k ∘ aBM.toRectangle) z) ∧
      IsOpen ((Subtype.val : frontier (R \ U.map '' aht.akT r) → X) ⁻¹'
        (F '' (Rim ×ˢ Ioo (-1 : ℝ) 1))) ∧
      (∀ b a t, t ∈ J → ∀ u ∈ Icc (0 : ℝ) (v b),
        F (a2l b t,2 * (sign a*u)) =
          aIW U r δ t₀ t₁ j b (sign (orientation b)*(sign a*u),t)) := by
  classical
  obtain ⟨P,hopen,hL⟩ := acjZ
    U hR he hδ hδr hr1 horder j hk hki hkQ aRx himage hleft hright
  let L b := Classical.choice (hL b)
  obtain ⟨o,v,F,hv,hF,hFi,hFQ,hFc,hFo,hFa⟩ := acjX P
    (hopen (1/2) (by norm_num) (by norm_num)).2
    (aIW U r δ t₀ t₁ j) L
  exact ⟨o,v,F,fun b => ⟨(hv b).1,(hv b).2.1⟩,hF,hFi,hFQ,hFc,hFo,hFa⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open aht aht.aAr aqN aef
open bsa bgt b8i
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem ryS
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qf R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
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
    (hdis : Disjoint (P false).wR (P true).wR)
    (t : ℝ) (ht : t = 0 ∨ t = 1) :
    ∃ c : V2 → X,
      ∃ γ : C(Rim, connectedComponentIn (frontier R) (U.map ((0,0),t))),
      e5 e c Rim ∧ InjOn c Rim ∧ Function.Injective γ ∧
      (∀ z, (γ z : X) = c z) ∧
      c '' Rim = ⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {t}) := by
  obtain ⟨b,hb,hbi,_,_,nd9⟩ := ryv U hR he
    hw hr1 P F ρ hρ hρr hwρ hmark amI ahi hdis
  have htI : t ∈ I := by rcases ht with rfl | rfl <;> norm_num
  let a : V2 →ᴬ[ℝ] V2 × ℝ :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 t)
  let c : V2 → X := b ∘ a
  have aM5 : a '' Rim = Rim ×ˢ {t} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,rfl⟩
    · rintro ⟨hz,htz⟩
      refine ⟨z.1,hz,?_⟩
      exact Prod.ext rfl (show t = z.2 from htz.symm)
  have hc : e5 e c Rim := by
    obtain ⟨K,hK,hKs⟩ := a2d (ι := Fin 2)
    have ha : fF a K.space :=
      ⟨K,hK,rfl,K.wY a⟩
    exact hKs ▸ hb.afH K hK ha
      (fun x hx => ⟨hKs.subset hx,htI⟩)
  have hci : InjOn c Rim := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (hbi ⟨hx,htI⟩ ⟨hy,htI⟩ hxy)
  have cHM : c '' Rim =
      ⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {t}) := by
    change (b ∘ a) '' Rim = _
    rw [image_comp,aM5,nd9 t htI]
  have hwr : w/2 < r := by
    have h := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  have hmaps : MapsTo c Rim (connectedComponentIn (frontier R) (U.map ((0,0),t))) := by
    intro z hz
    exact ryL U hR he hw hr1 P F ρ hρ hρr hwρ
      hmark amI ahi hwr t ht (cHM.subset (mem_image_of_mem c hz))
  let γ : C(Rim, connectedComponentIn (frontier R) (U.map ((0,0),t))) :=
    ⟨fun z => ⟨c z,hmaps z.property⟩,hc.continuousOn.domRestrict.subtype_mk _⟩
  refine ⟨c,γ,hc,hci,?_,fun _ => rfl,cHM⟩
  intro z y hzy
  exact Subtype.ext (hci z.property y.property (congrArg Subtype.val hzy))
end PoincareMT.aY.dO.Annuli.bw8
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open bgt aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Half" => Icc (-(1 / 2 : ℝ)) (1 / 2)
private theorem acna {r : ℝ} (hr : 0 < r) (i : Option Bool) :
    ∃ q, c8 P2 (bRp r i) q := by
  cases i with
  | none => exact ⟨_, (aa2 (show -r < r by linarith)).prod
      (aa2 (show -r < r by linarith))⟩
  | some b => exact ⟨_, (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show -(1 / 2 : ℝ) < 1 / 2 by norm_num))⟩
private def krP (b : Bool) : Set P2 := {if b then 0 else 1} ×ˢ Half
private theorem krQ (b : Bool) : krP b ⊆ bRo := by
  rintro x ⟨hx,hs⟩
  have hx' : x.1 = if b then 0 else 1 := hx
  exact ⟨by rw [hx']; cases b <;> norm_num,hs⟩
private theorem acnb (b : Bool) :
    ∃ q, c8 ℝ (krP b) q := by
  let f : ℝ →ᴬ[ℝ] P2 := (ContinuousAffineMap.const ℝ ℝ (if b then 0 else 1)).prod
    (ContinuousAffineMap.id ℝ ℝ)
  have hf : InjOn f Half := fun x _ y _ heq => congrArg Prod.snd heq
  have him : f '' Half = krP b := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨rfl,hs⟩
    · rintro ⟨hx,hs⟩
      exact ⟨x.2,hs,Prod.ext hx.symm rfl⟩
  exact ⟨_,him ▸ (aa2 (show -(1 / 2 : ℝ) < 1 / 2 by norm_num)).affine_image f hf⟩
theorem acnc
    {E X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qf R) (he : j3 e R)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w / ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w / ρ b) * s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint (P false).wR (P true).wR)
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (H : K.space ≃ₜ connectedComponentIn (frontier R) (U.map ((0,0),t)))
    (a : E → X) (ha : e5 e a K.space)
    (axv : ∀ x : K.space, a x = (H x : X)) :
    ∃ L N : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧ N ≤ L ∧
      N.space = K.space ∩ a ⁻¹' (⋃ i, range (fun z => a0g U P r i (z,t))) ∧
      (∀ s ∈ N.faces, s.card ≤ 3) ∧ N.aiu = -1 := by
  classical
  have hr : 0 < r := (hρ false).trans (hρr false)
  let A : Set X := ⋃ i, range (fun z => a0g U P r i (z,t))
  have hAS := gd4 U hR he hw hr1 P F ρ hρ hρr hwρ
    hmark amI ahi t ht
  choose rim lW using fun i => acna hr i
  choose B q hB hBs hq hqs using fun i => (lW i).aN8
  let f : Option Bool → P2 → X := fun i x => bgv U P i (x,t)
  have hpl (i : Option Bool) : e5 e (bgv U P i) (bRp r i ×ˢ I) := by
    cases i with
    | none => exact (i2o U hr hr1).1
    | some b => exact (cW2 (P b)).1
  have acnd (i : Option Bool) : InjOn (bgv U P i) (bRp r i ×ˢ I) := by
    cases i with
    | none => exact (aht.af0.ej0 U hr hr1).2.1
    | some b =>
      intro x hx y hy hxy
      exact congrArg Subtype.val ((cW2 (P b)).2.1.injective
        (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  have hf (i : Option Bool) : e5 e (f i) (B i).space := by
    let ins : P2 →ᴬ[ℝ] (P2 × ℝ) := (ContinuousAffineMap.id ℝ P2).prod
      (ContinuousAffineMap.const ℝ P2 (t : ℝ))
    exact (hpl i).afH (B i) (hB i)
      ((B i).wY ins |>.afb (hB i))
      (fun x hx => ⟨(hBs i).subset hx,t.property⟩)
  have hfi (i : Option Bool) : InjOn (f i) (B i).space := fun x hx y hy hxy =>
    congrArg Prod.fst (acnd i ⟨(hBs i).subset hx,t.property⟩
      ⟨(hBs i).subset hy,t.property⟩ hxy)
  have hfS (i : Option Bool) : MapsTo (f i) (B i).space
      (connectedComponentIn (frontier R) (U.map ((0,0),t))) := by
    intro x hx
    exact hAS (mem_iUnion.mpr ⟨i,⟨⟨x,(hBs i).subset hx⟩,rfl⟩⟩)
  choose g hg hgi hgK hgv using fun i => ryB
    lV K H a ha axv (B i) (hB i) (f i) (hf i) (hfi i) (hfS i)
  have hg' (i : Option Bool) : fF (g i) (bRp r i) := hBs i ▸ hg i
  have d3S (i : Option Bool) : InjOn (g i) (bRp r i) := hBs i ▸ hgi i
  have i2p (i : Option Bool) : MapsTo (g i) (bRp r i) K.space := hBs i ▸ hgK i
  have cFh (i : Option Bool) (x : P2) (hx : x ∈ bRp r i) :
      a (g i x) = bgv U P i (x,t) := hgv i x ((hBs i).symm.subset hx)
  have hai : InjOn a K.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((axv ⟨x,hx⟩).symm.trans (hxy.trans (axv ⟨y,hy⟩)))))
  let M (i : Option Bool) := g i '' bRp r i
  let m (i : Option Bool) := g i '' rim i
  have hM (i : Option Bool) : c8 P2 (M i) (m i) :=
    (lW i).image (hg' i) (d3S i)
  choose acne u6 using acnb
  let L (side b : Bool) := g (some side) '' krP b
  let l (side b : Bool) := g (some side) '' acne b
  have hL (side b : Bool) : c8 ℝ (L side b) (l side b) :=
    (u6 b).aqT (hg' (some side)) (krQ b) (d3S (some side))
  have kS (side : Bool) : M none ∩ M (some side) = L side false ∪ L side true := by
    apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,p,hp,hpz⟩
      have heq : U.map (z,t) = a40 (P side) (p,t) :=
        (cFh none z hz).symm.trans ((congrArg a hpz.symm).trans (cFh (some side) p hp))
      obtain ⟨b,hb⟩ := (krL U hR he hr hr1
        (div_pos hw (hρ side)) (hwρ side) (P side) (F side) (hmark side)
        (ahi side) hp t.property).mp ⟨(z,t),⟨hz,t.property⟩,heq⟩
      have hm : g none z ∈ L side b := ⟨p,⟨hb,hp.2⟩,hpz⟩
      cases b
      · exact Or.inl hm
      · exact Or.inr hm
    · intro x hx
      have hex : ∃ b, x ∈ L side b := by
        rcases hx with hx | hx
        · exact ⟨false,hx⟩
        · exact ⟨true,hx⟩
      obtain ⟨b,p,hp,rfl⟩ := hex
      have hpS := krQ b hp
      have hm := (krL U hR he hr hr1
        (div_pos hw (hρ side)) (hwρ side) (P side) (F side) (hmark side)
        (ahi side) hpS t.property).mpr ⟨b,hp.1⟩
      obtain ⟨⟨z,s⟩,⟨hz,hs⟩,heq⟩ := hm
      have hst := ((nea U hR he (hρ side) (hρr side) hr1 hw (hwρ side)
        (P side) (F side) side (hmark side) (amI side) (ahi side)
        hz hpS hs t.property).mp heq)
      obtain ⟨b',hb',hz',hst⟩ := hst
      change s = (t : ℝ) at hst
      subst s
      refine ⟨⟨z,hz,?_⟩,p,hpS,rfl⟩
      apply hai (i2p none hz) (i2p (some side) hpS)
      exact (cFh none z hz).trans (heq.trans (cFh (some side) p hpS).symm)
  have cpg (side : Bool) : Disjoint (L side false) (L side true) := by
    apply disjoint_left.mpr
    rintro x ⟨p,hp,rfl⟩ ⟨q,hq,heq⟩
    have hpq := d3S (some side) (krQ true hq) (krQ false hp) heq
    have hp1 : p.1 = 1 := hp.1
    have hq1 : q.1 = 0 := hq.1
    have h := congrArg Prod.fst hpq
    linarith
  have efd : Disjoint (M (some false)) (M (some true)) := by
    apply disjoint_left.mpr
    rintro x ⟨p,hp,rfl⟩ ⟨q,hq,heq⟩
    have a5u : a40 (P true) (q,t) = a40 (P false) (p,t) :=
      (cFh (some true) q hq).symm.trans ((congrArg a heq).trans (cFh (some false) p hp))
    have hmem (b : Bool) (z : P2) (hz : z ∈ bRo) : a40 (P b) (z,t) ∈ (P b).wR :=
      (cW2 (P b)).2.2.2.subset ⟨(z,t),⟨hz,t.property⟩,rfl⟩
    exact disjoint_left.mp hdis (hmem false p hp) (a5u ▸ hmem true q hq)
  obtain ⟨K',N,hK',hKK',hNK',hNs,hdim,hcount⟩ :=
    acmX K hK M m hM L l hL
      (fun i => image_subset_iff.mpr (i2p i)) kS cpg efd
  refine ⟨K',N,hK',hKK',hNK',hNs.trans ?_,hdim,hcount⟩
  ext x
  have him : x ∈ M none ∪ (M (some false) ∪ M (some true)) ↔ ∃ i, x ∈ M i := by
    simp only [Option.exists,Bool.exists_bool,mem_union]
  rw [him]
  constructor
  · rintro ⟨i,z,hz,rfl⟩
    exact ⟨i2p i hz,mem_iUnion.mpr ⟨i,⟨⟨z,hz⟩,(cFh i z hz).symm⟩⟩⟩
  · rintro ⟨hx,hxa⟩
    obtain ⟨i,z,hz⟩ := mem_iUnion.mp hxa
    refine ⟨i,z,z.property,?_⟩
    exact hai (i2p i z.property) hx ((cFh i z z.property).trans hz)
end PoincareMT.aY.dO.Annuli.bw8
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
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
  (U : af0 e R W S T C D f₀ f₁)
  (hR : Qf R) (he : j3 e R)
  {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
  {j : Bool → V2 → X}
  (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
  (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
  (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
  (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J, (P b).map (z,s) = F b (z,(w/ρ b)*s))
  (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
    F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
  (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
    F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
include hR he hw hr1 F ρ hρ hρr hwρ hmark amI ahi
theorem acnz
    (b : Bool) (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    (fun p : P2 => a40 (P b) (p,t)) '' (I ×ˢ J) ⊆
      connectedComponentIn (frontier R) (U.map ((0,0),t)) := by
  let q : P2 := (0,0)
  have hq : q ∈ I ×ˢ J := by norm_num [q]
  have gsW : q ∈ bRo := by norm_num [q, bRo]
  have hqC := gd4 U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi t ht
      (mem_iUnion.mpr ⟨some b, ⟨⟨q,gsW⟩,rfl⟩⟩)
  have hconn : IsPreconnected ((fun p : P2 => a40 (P b) (p,t)) '' (I ×ˢ J)) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected.image _
      (ryZ (P b) t.property)
  have hsub := hconn.subset_connectedComponentIn (mem_image_of_mem _ hq) (by
    rintro x ⟨p,hp,rfl⟩
    exact (acnA U hR he (hρ b) (hρr b) hr1
      hw (hwρ b) (P b) (F b) b (hmark b) (amI b) (ahi b) hp t.property).mpr ht)
  change a40 (P b) (q,t) ∈ connectedComponentIn (frontier R) (U.map ((0,0),t)) at hqC
  rwa [← connectedComponentIn_eq hqC] at hsub
omit amI in
theorem acnB
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (b : Bool) {p : P2} (hx : p.1 ∈ Ioo (0 : ℝ) 1) (hs : p.2 ∈ J)
    (hout : p.2 ∉ Icc (-(1/2 : ℝ)) (1/2)) {t : ℝ} (ht : t ∈ I) :
    a40 (P b) (p,t) ∉
      U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR) := by
  have hp : p ∈ I ×ˢ J := ⟨⟨hx.1.le,hx.2.le⟩,hs⟩
  have hz : aBM.bBz (p.1,t) ∈ Disk :=
    (aBM.toRectangle_mem_iff _).mp
      (by rw [aBM.toRectangle_fromRectangle]; exact ⟨hp.1,ht⟩)
  have kL : a40 (P b) (p,t) ∈ (P b).map '' (Disk ×ˢ J) :=
    ⟨(aBM.bBz (p.1,t),p.2),⟨hz,hs⟩,rfl⟩
  have bO9 : a40 (P b) (p,t) ∉ (P b).wR := by
    rintro ⟨⟨z,s⟩,⟨hz',hs'⟩,heq⟩
    have hsJ : s ∈ J := ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
    have hinj := (P b).injective ⟨hz',hsJ⟩ ⟨hz,hs⟩ heq
    have heqs : s = p.2 := congrArg Prod.snd hinj
    exact hout (heqs ▸ hs')
  have ry0 (c : Bool) : (P c).wR ⊆ (P c).map '' (Disk ×ˢ J) := by
    apply image_mono
    rintro ⟨z,s⟩ ⟨hz,hs⟩
    exact ⟨hz,by linarith [hs.1],by linarith [hs.2]⟩
  rintro (neh | h7z)
  · obtain ⟨c,hc⟩ := (ry1 U hR he
      ((hρ b).trans (hρr b)) hr1 (div_pos hw (hρ b)) (hwρ b) (P b) (F b)
      (hmark b) (ahi b) hp ht).mp neh
    cases c <;> simp only [Bool.false_eq_true,if_false,if_true] at hc <;>
      linarith [hx.1,hx.2]
  · cases b
    · rcases h7z with h | h
      · exact bO9 h
      · exact disjoint_left.mp hdis kL (ry0 true h)
    · rcases h7z with h | h
      · exact disjoint_left.mp hdis (ry0 false h) kL
      · exact bO9 h
theorem acnC
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (b : Bool) {x : ℝ} (hx : x ∈ I) {s : ℝ}
    (hs : s = -(1/2 : ℝ) ∨ s = 1/2)
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    a40 (P b) ((x,s),t) ∈ closure
      (connectedComponentIn (frontier R) (U.map ((0,0),t)) \
        (U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR))) := by
  have hcap (l u : ℝ) (hlu : l < u) (hJ : Ioo l u ⊆ J)
      (hout : Disjoint (Ioo l u) (Icc (-(1/2 : ℝ)) (1/2)))
      (hsJ : s ∈ J) (hslu : s ∈ Icc l u) :
      a40 (P b) ((x,s),t) ∈ closure
        (connectedComponentIn (frontier R) (U.map ((0,0),t)) \
          (U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR))) := by
    let A : Set P2 := Ioo (0 : ℝ) 1 ×ˢ Ioo l u
    have hA : A ⊆ I ×ˢ J := fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,hJ hp.2⟩
    have hcl : (x,s) ∈ closure A := by
      rw [closure_prod_eq,closure_Ioo zero_ne_one,closure_Ioo hlu.ne]
      exact ⟨hx,hslu⟩
    apply ((ryZ (P b) t.property (x,s)
      ⟨hx,hsJ⟩).mono hA).mem_closure hcl
    intro p hp
    refine ⟨acnz U hR he hw hr1 P F ρ hρ hρr hwρ
      hmark amI ahi b t ht (mem_image_of_mem _ (hA hp)),?_⟩
    exact acnB U hR he hw hr1 P F ρ hρ hρr hwρ
      hmark ahi hdis b hp.1 (hJ hp.2) (fun h => disjoint_left.mp hout hp.2 h)
      t.property
  rcases hs with rfl | rfl
  · apply hcap (-1) (-(1/2)) (by norm_num)
    · intro z hz; constructor <;> linarith [hz.1,hz.2]
    · apply disjoint_left.mpr
      intro z hz hz'; linarith [hz.2,hz'.1]
    · norm_num
    · norm_num
  · apply hcap (1/2) 1 (by norm_num)
    · intro z hz; constructor <;> linarith [hz.1,hz.2]
    · apply disjoint_left.mpr
      intro z hz hz'; linarith [hz.1,hz'.2]
    · norm_num
    · norm_num
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem ryU
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {Q : Set X} {j : V2 → X}
    (P : uY e Q j) :
    a40 P '' ((I ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) ×ˢ I) = P.acw := by
  change (P.map ∘ b8j) '' _ = P.map '' _
  rw [image_comp]
  congr 1
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(aBM.toRectangle_mem_iff _).mp ?_, ?_⟩
    · simpa only [b8j, aBM.toRectangle_fromRectangle] using
        (show (y.1.1, y.2) ∈ I ×ˢ I from ⟨hy.1.1, hy.2⟩)
    · simpa only [b8j, neg_div] using hy.1.2
  · intro hz
    have afm := aBM.toRectangle_bijOn.1 hz.1
    refine ⟨(((aBM.toRectangle z.1).1, z.2),
      (aBM.toRectangle z.1).2), ⟨⟨afm.1, ?_⟩, afm.2⟩, ?_⟩
    · simpa only [neg_div] using hz.2
    · change (aBM.bBz (aBM.toRectangle z.1), z.2) = z
      rw [aBM.krd]
private theorem ryV
    {X B : Type*} [Qa X] {R : Set X} (f : B × ℝ → X) (A : Set B)
    (cW : ∀ x ∈ A, ∀ t ∈ I, f (x, t) ∈ frontier R ↔ t = 0 ∨ t = 1) :
    (f '' (A ×ˢ I)) ∩ frontier R = (f '' (A ×ˢ {0})) ∪ (f '' (A ×ˢ {1})) := by
  ext z
  constructor
  · rintro ⟨⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, hf⟩
    rcases (cW x hx t ht).mp hf with h | h
    · exact Or.inl ⟨(x, t), ⟨hx, h⟩, rfl⟩
    · exact Or.inr ⟨(x, t), ⟨hx, h⟩, rfl⟩
  · rintro (⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩)
    · have h : t = 0 := ht
      subst t
      exact ⟨⟨(x, 0), ⟨hx, by norm_num⟩, rfl⟩,
        (cW x hx 0 (by norm_num)).mpr (Or.inl rfl)⟩
    · have h : t = 1 := ht
      subst t
      exact ⟨⟨(x, 1), ⟨hx, by norm_num⟩, rfl⟩,
        (cW x hx 1 (by norm_num)).mpr (Or.inr rfl)⟩
theorem acmZ
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qf R) (he : j3 e R)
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
      F side (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t) :
    (U.map '' akT r ∪ (P false).acw ∪ (P true).acw) ∩ frontier R =
      b3R U r P 0 ∪ b3R U r P 1 := by
  have hU := ryV U.map (Ioo (-r) r ×ˢ Ioo (-r) r)
    (fun x hx t ht => U.brS (x, t)
      (bHl hr1 ⟨⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩, ht⟩))
  have hP (b : Bool) := ryV (a40 (P b))
    (I ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) (fun x hx t ht =>
      ryW U hR he (hρ b) (hρr b) hr1 hw (hwρ b)
        (P b) (F b) b (hmark b) (amI b) (ahi b)
        ⟨hx.1, by linarith [hx.2.1], hx.2.2.le⟩ ht)
  rw [union_inter_distrib_right, union_inter_distrib_right, ← ryU (P false),
    ← ryU (P true)]
  change _ ∪ _ ∪ _ = _
  have hU' : (U.map '' akT r) ∩ frontier R =
      U.map '' ((Ioo (-r) r ×ˢ Ioo (-r) r) ×ˢ {0}) ∪
        U.map '' ((Ioo (-r) r ×ˢ Ioo (-r) r) ×ˢ {1}) := by
    simpa only [akT, bbB, interior_prod_eq, interior_Icc] using hU
  rw [hU', hP false, hP true]
  ext x
  simp only [b3R, mem_union, mem_iUnion, Bool.exists_bool]
  tauto
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bRq
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "RimP" => sphere (0 : P2) 1
local notation "RimV" => sphere (0 : V2) 1
theorem acnW
    {X : Type} [Qa X] [T2Space X]
    {B : Set X} (H : (Disk ×ˢ I : Set (P2 × ℝ)) ≃ₜ B)
    {k : P2 × ℝ → X} {a₀ : P2 × ℝ → X}
    (hkv : ∀ p : (Disk ×ˢ I : Set (P2 × ℝ)), k p = (H p : X))
    (aT9 : EqOn k a₀ (RimP ×ˢ I))
    {φ : V2 ≃ₜ P2}
    (hφ : ∀ z : V2, z ∈ RimV ↔ φ z ∈ RimP)
    (hφsurj : ∀ z : (RimP : Set P2), ∃ v : (RimV : Set V2), φ v = z) :
    ∃ HB : ((Disk : Set P2) × I) ≃ₜ B,
      ∃ a : (RimV : Set V2) × I → X,
        ∃ q : (RimV : Set V2) → (Disk : Set P2),
          Function.Injective a ∧
          (∀ z t, (HB (q z, t) : X) = a (z, t)) ∧
          (∀ y t, (HB (y, t) : X) ∈ range a ↔ ∃ z, q z = y) ∧
          (∀ z t, a (z, t) = a₀ (φ z.1, t.1)) ∧
          (∀ z t, (HB (z, t) : X) = k (z.1, t.1)) := by
  obtain ⟨HB,aP,qP,haP,acnX,mXK,ha0P,hHB⟩ :=
    acnU H hkv aT9
  let d0F (z : (RimV : Set V2)) : (RimP : Set P2) :=
    ⟨φ z.1,(hφ z.1).mp z.2⟩
  let a : (RimV : Set V2) × I → X := fun p => aP (d0F p.1,p.2)
  let q : (RimV : Set V2) → (Disk : Set P2) := fun z => qP (d0F z)
  have ha : Function.Injective a := by
    intro p p' hpp'
    change aP (d0F p.1,p.2) = aP (d0F p'.1,p'.2) at hpp'
    have hp : (d0F p.1,p.2) = (d0F p'.1,p'.2) :=
      haP hpp'
    have hp' := congrArg (fun z : (RimP : Set P2) × I =>
      ((z.1 : P2),(z.2 : ℝ))) hp
    have hz : φ p.1 = φ p'.1 := congrArg Prod.fst hp'
    have fO : p.1 = p'.1 := Subtype.ext (φ.injective hz)
    exact Prod.ext fO (Subtype.ext (congrArg Prod.snd hp'))
  have u7 : ∀ z t, (HB (q z,t) : X) = a (z,t) := by
    intro z t
    change (HB (qP (d0F z),t) : X) = aP (d0F z,t)
    exact acnX (d0F z) t
  have kH : ∀ y t, (HB (y,t) : X) ∈ range a ↔ ∃ z, q z = y := by
    intro y t
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨zp,hzp⟩ := (mXK y t).mp ⟨(d0F p.1,p.2),hp⟩
      obtain ⟨z,hz⟩ := hφsurj zp
      have lW : d0F z = zp := Subtype.ext hz
      exact ⟨z, by
        dsimp [q]
        rw [lW,hzp]⟩
    · rintro ⟨z,hzy⟩
      refine ⟨(z,t), ?_⟩
      change a (z,t) = HB (y,t)
      rw [← u7 z t, hzy]
  refine ⟨HB,a,q,ha,u7,kH,?_,hHB⟩
  intro z t
  exact ha0P (d0F z) t
end PoincareMT.aY.dO.Annuli.bRq
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (x : azS F T hT) (t : Ico (F.event T hT).kQ T)
theorem aaip
    (C : nJ (F.metric t.val)) (ayi : C.aqJ = .bcw)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ C.carrier) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  let d := bM7 (qID (F.slice t.val) C ayi)
    C.rO isClosed_singleton.isOpen_compl
  exact kaZ F T hT P x t aTR
    eBc d.toOpenPartialHomeomorph d.contMDiffOn_toFun d.contMDiffOn_invFun hsource
theorem aabQ
    (C : nJ (F.metric t.val))
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ C.carrier) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  cases ayi : C.aqJ with
  | euclidean =>
      exact aadr F T hT P x t C ayi hsource
  | bcw =>
      exact aaip F T hT P x t C ayi hsource
theorem aaaP
    (C : nJ (F.metric t.val)) {U : Set (F.slice t.val).carrier}
    (hU : IsOpen U)
    (E : ak4 (F.slice t.val) (F.slice t.val) U C.carrier)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ U) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  cases ayi : C.aqJ with
  | euclidean =>
      have C' : aRl .euclidean C.puncture C.carrier :=
        ayi ▸ C.aIN
      obtain ⟨e, hes, he, hi⟩ := kax
        (cDF E (qGo C')) hU isOpen_univ
      exact kaY F T hT P x t e he hi
        (hsource.trans hes.symm.subset)
  | bcw =>
      let d := bM7
        (cDF E (qID (F.slice t.val) C ayi))
        hU isClosed_singleton.isOpen_compl
      exact kaZ F T hT P x t aTR
        eBc d.toOpenPartialHomeomorph d.contMDiffOn_toFun
        d.contMDiffOn_invFun hsource
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (x : azS F T hT) (t : Ico (F.event T hT).kQ T)
theorem aadt
    (Q : l5.{u}) [CompactSpace Q.carrier] (B : aYj Q)
    (e : OpenPartialHomeomorph (F.slice t.val).carrier Q.carrier)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ e.source) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    (Nonempty (aYj A) ∨ Nonempty (a4J A)) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) (F.slice t.val).carrier Q.carrier ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hi }
  let c := ((F.event T hT).abr t).toPartialDiffeomorph.trans d
  apply aacT F T hT P x Q B
    c.toOpenPartialHomeomorph c.contMDiffOn_toFun c.contMDiffOn_invFun
  intro y hy
  exact ⟨mem_univ _, hsource ⟨y, hy, rfl⟩⟩
theorem aabT
    {X : Set (F.slice t.val).carrier}
    (C : bW5 (F.metric t.val) X)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ C.carrier) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    (Nonempty (aYj A) ∨ Nonempty (a4J A)) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  obtain ⟨y, hC⟩ := C.component
  let Q := av7 (F.slice t.val) y
  have hc : IsCompact (connectedComponent y) := hC ▸ C.compact
  let : CompactSpace Q.carrier := isCompact_iff_compactSpace.mp hc
  let B := qHW (F.slice t.val) C y hC
  let d := bM7 (bYu (eA0 (F.slice t.val) y))
    (bDL (F.slice t.val) y).isOpen isOpen_univ
  apply aadt F T hT P x t Q B
    d.toOpenPartialHomeomorph d.contMDiffOn_toFun d.contMDiffOn_invFun
  exact hsource.trans hC.subset
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aads
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (Q : l5.{u})
    (C : bhy Q.carrier)
    (e : Qb (F.slice (F.event T hT).kQ).carrier Q.carrier)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ e.source) :
    ∃ n : ℕ, ∃ D : Fin n → l5.{u},
      (∀ j, Qf (univ : Set (D j).carrier)) ∧
      (∀ j, IsConnected (univ : Set (D j).carrier)) ∧
      (∀ j, Nonempty (aYj (D j)) ∨ Nonempty (a4J (D j))) ∧
      Nonempty (aAG D
        (av7 (aN6 F T hT P)
          (azT F T hT P x))) := by
  classical
  obtain ⟨R, hR⟩ := kaL F T hT P x Q e he hi hsource
  by_cases aAc : ∀ i, ∃ B : ahm Q,
      frontier B.closedBall = range (R.sphere i)
  · exact aad0 F T hT P x Q C e he hi hsource R hR aAc
  · have hclosure : e '' closure
        (connectedComponentIn (F.event T hT).acuᶜ x.val) = closure R.region := by
      rw [hR]
      exact gP3 e
        (f46 F T hT x.val) hsource
    obtain ⟨i, mA6⟩ := not_forall.mp aAc
    have hn : ¬ ∃ B : ahm Q,
        frontier B.closedBall = range (fun z : aZ => R.collar i (z, 0)) := by
      simpa only [R.cUP] using mA6
    obtain ⟨q, hq, hsurj, hfibers, η, hη, aacU, D, hD⟩ :=
      (aad1 Q C (R.collar i)
        (R.b7j i) (R.b7k i) (R.anr i)
        (R.f49 i)).resolve_left hn
    let shift := f5f 1 (-η / 2) (by norm_num)
    have kO : Disjoint (closure R.region)
        (range (fun z : aZ => q ((shift.trans D) (z, 0)))) := by
      apply disjoint_left.mpr
      rintro y hy ⟨z, rfl⟩
      change q (D (z, 1 * 0 + -η / 2)) ∈ closure R.region at hy
      rw [hD _ (by rw [abs_lt]; constructor <;> linarith)] at hy
      exact R.dSZ i z (1 * 0 + -η / 2) (by linarith) (by linarith) hy
    rcases z8I q hq hsurj hfibers
        (shift.trans D).toHomeomorph R.connected.closure kO
        with ⟨s, hRs⟩ | ⟨a, n, g8V, s, hss, hRs, oA⟩
    · obtain ⟨oD, eZO⟩ := iLb F T hT P x
        (e.trans s.toOpenPartialHomeomorph)
        (s.contMDiffOn_toFun.comp (he.mono inter_subset_left) inter_subset_right)
        (hi.comp (s.contMDiffOn_invFun.mono inter_subset_left) inter_subset_right)
        (fun y hy => ⟨hsource hy, hRs (hclosure ▸ mem_image_of_mem e hy)⟩)
      exact ⟨1, fun _ => _, fun _ => (Classical.choice oD).compact,
        fun _ => (Classical.choice oD).connected, fun _ => Or.inr oD, eZO⟩
    · obtain ⟨oD, eZO⟩ := qH8 F T hT P x
        aTR eBc (e.trans s.toOpenPartialHomeomorph)
        (s.contMDiffOn_toFun.comp (he.mono inter_subset_left) inter_subset_right)
        (hi.comp (s.contMDiffOn_invFun.mono inter_subset_left) inter_subset_right)
        (fun y hy => ⟨hsource hy, hRs (hclosure ▸ mem_image_of_mem e hy)⟩)
      exact ⟨1, fun _ => _, fun _ => (Classical.choice oD).compact,
        fun _ => (Classical.choice oD).connected, fun _ => Or.inr oD, eZO⟩
end PoincareMT.M38
end
