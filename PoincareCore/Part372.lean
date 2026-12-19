/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Calculus.MeanValue
import PoincareCore.Part368
import PoincareCore.Part369
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ConnectedSpace
local notation:max "Qh" => PartialDiffeomorph
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => IsCompact
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => BorelSpace
local notation:max "Qn" => NormedAddCommGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.RiemannianMetric
theorem ahF.gDJ
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : ahF g J)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x) {t : ℝ} (ht : t ∈ J) :
    ContDiffWithinAt ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (J ×ˢ univ) (t, x) := by
  have hs := Poincare.Gluing.dOx hg hf ht
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  simp only [dNh
    (n := n) (M := EuclideanSpace ℝ (Fin n)) (fun _ _ => rfl)] at hc
  have hid : ContMDiffWithinAt 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2))
      (J ×ˢ univ) (t, x) :=
    contDiffWithinAt_fst.contMDiffWithinAt.prodMk contDiffWithinAt_snd.contMDiffWithinAt
  convert! (hc.comp (t, x) hid (fun _ hp => hp)).contDiffWithinAt using 1
end PoincareMT.RiemannianMetric
namespace PoincareMT.aaI
variable {V E : Type*} [Qn V] [NormedSpace ℝ V]
  [Qn E] [NormedSpace ℝ E]
theorem fTF {f : ℝ × V → E} {J : Set ℝ} {U : Set V}
    (hf : Ql ℝ ∞ f (J ×ˢ U)) (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) :
    Ql ℝ ∞ (fun z : ℝ × V => fderiv ℝ (fun x => f (z.1, x)) z.2)
      (J ×ˢ U) := by
  have hd := (hf.fderivWithin (hJ.prod hU.uniqueDiffOn) (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ V))
  apply hd.congr
  intro z hz
  have hcomp := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z.2
    (((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)).hasFDerivWithinAt)
    (show MapsTo (fun x : V => (z.1, x)) U (J ×ˢ U) from fun _ hx => ⟨hz.1, hx⟩)
  exact (hcomp.hasFDerivAt (hU.mem_nhds hz.2)).fderiv
theorem cSA {f : ℝ × V → E} {J : Set ℝ} {U : Set V}
    (hf : Ql ℝ ∞ f (J ×ˢ U)) (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (m : ℕ) :
    Ql ℝ ∞ (fun z : ℝ × V => iteratedFDeriv ℝ m (fun x => f (z.1, x)) z.2)
      (J ×ˢ U) := by
  induction m with
  | zero =>
      let e := (continuousMultilinearCurryFin0 ℝ V E).symm.toContinuousLinearEquiv
      exact e.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  | succ m ih =>
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) E).symm
      convert! e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        (fTF ih hJ hU) using 1
end PoincareMT.aaI
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem bdY (F : bY n M J)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qe (𝓡 n) (𝓡 n) ∞ e U) :
    Ql ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) => (F.metric z.1).c7 e z.2)
      (J ×ˢ U) := by
  intro z hz
  exact (F.smooth.gDJ
    (he.contMDiffAt (hU.mem_nhds hz.2)) hz.1).mono (prod_mono subset_rfl (subset_univ _))
theorem lHE (F : bY n M J)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qe (𝓡 n) (𝓡 n) ∞ e U)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    DifferentiableWithinAt ℝ (fun s => (F.metric s).c7 e x) J t := by
  have hs := F.bdY hU he (t, x) ⟨ht, hx⟩
  exact (hs.comp t (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
    (show MapsTo (fun s : ℝ => (s, x)) J (J ×ˢ U) from
      fun _ hs => ⟨hs, hx⟩)).differentiableWithinAt (by simp)
theorem wp7 (F : bY n M J)
    (hJ : UniqueDiffOn ℝ J) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qe (𝓡 n) (𝓡 n) ∞ e U)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U)
    (u v : Qa ℝ (Fin n)) :
    derivWithin (fun s => (F.metric s).c7 e x) J t u v =
      -2 * (F.connection t).e4 (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x u) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
  have hd := F.lHE hU he ht hx
  have hv := (hd.hasDerivWithinAt.clm_apply (hasDerivWithinAt_const t J u)).clm_apply
    (hasDerivWithinAt_const t J v)
  have hv' : HasDerivWithinAt (fun s => (F.metric s).c7 e x u v)
      (derivWithin (fun s => (F.metric s).c7 e x) J t u v) J t := by
    simpa using hv
  exact (hv'.derivWithin (hJ t ht)).symm.trans
    ((F.equation t ht (e x) _ _).derivWithin (hJ t ht))
theorem piO [T2Space M] (F : bY n M J)
    (hJ : UniqueDiffOn ℝ J) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qe (𝓡 n) (𝓡 n) ∞ e U)
    {t : ℝ} (ht : t ∈ J) {x : Qa ℝ (Fin n)} (hx : x ∈ U)
    {b K : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (j4 : ∀ v, (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2)
    (kq : (F.connection t).iQ (e x) ≤ K) :
    ‖derivWithin (fun s => (F.metric s).c7 e x) J t‖ ≤
      2 * (n : ℝ) ^ 3 * K * b := by
  have hd := F.lHE hU he ht hx
  have happ (u v : Qa ℝ (Fin n)) :
      HasDerivWithinAt (fun s => (F.metric s).c7 e x u v)
        (derivWithin (fun s => (F.metric s).c7 e x) J t u v) J t := by
    simpa using (hd.hasDerivWithinAt.clm_apply (hasDerivWithinAt_const t J u)).clm_apply
      (hasDerivWithinAt_const t J v)
  apply atf.cyO _ (by positivity)
  · intro u v
    have heq : (fun s => (F.metric s).c7 e x u v) =
        (fun s => (F.metric s).c7 e x v u) :=
      funext fun s => (F.metric s).symm _ _ _
    have huv := happ u v
    rw [heq] at huv
    exact (huv.derivWithin (hJ t ht)).symm.trans ((happ v u).derivWithin (hJ t ht))
  · intro v
    rw [F.wp7 hJ hU he ht hx, abs_mul]
    have hdim : Module.finrank ℝ (Qc (𝓡 n) (e x)) = n := by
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
theorem wp8
    [T2Space M] (F : bY n M (Iic 0))
    (e : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    {a K b : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (kq : ∀ t ∈ Icc (-a) 0, (F.connection t).iQ (e x) ≤ K)
    (hzero : ‖(F.metric 0).c7 e x‖ ≤ b)
    {t : ℝ} (ht : t ∈ Icc (-a) 0) :
    ‖(F.metric t).c7 e x‖ ≤ Real.exp (2 * (n : ℝ) ^ 3 * K * a) * b := by
  have hnonneg (s : ℝ) (v : Qa ℝ (Fin n)) :
      0 ≤ (F.metric s).c7 e x v v := by
    let w := mfderiv (𝓡 n) (𝓡 n) e x v
    change 0 ≤ (F.metric s).inner (e x) w w
    by_cases hw : w = 0
    · simp [hw]
    · exact ((F.metric s).pos (e x) w hw).le
  apply atf.cyO _ (by positivity)
  · exact fun v w => (F.metric t).symm _ _ _
  · intro v
    rw [abs_of_nonneg (hnonneg t v)]
    have m5 : ∀ s ∈ Icc (-a) 0,
        |(F.connection s).e4 (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
          (mfderiv (𝓡 n) (𝓡 n) e x v)| ≤
        ((n : ℝ) ^ 3 * K) * (F.metric s).inner (e x)
          (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
      intro s hs
      have hdim : Module.finrank ℝ (Qc (𝓡 n) (e x)) = n :=
        finrank_euclideanSpace_fin
      have h := (F.connection s).bxt
        (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
      simp only [Fintype.card_fin, hdim] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (kq s hs) (by positivity)) (hnonneg s v))
    have hcomp := (F.cHo (convex_Icc (-a) 0)
      (fun _ hs => hs.2) (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
      ((n : ℝ) ^ 3 * K) m5 (show (0 : ℝ) ∈ Icc (-a) 0 by constructor <;> linarith) ht).2
    change (F.metric t).c7 e x v v ≤
      Real.exp (2 * ((n : ℝ) ^ 3 * K) * |t - 0|) *
        (F.metric 0).c7 e x v v at hcomp
    have habs : |t - 0| ≤ a := by rw [sub_zero, abs_of_nonpos ht.2]; linarith [ht.1]
    have hexp : Real.exp (2 * ((n : ℝ) ^ 3 * K) * |t - 0|) ≤
        Real.exp (2 * (n : ℝ) ^ 3 * K * a) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left habs (show 0 ≤ 2 * ((n : ℝ) ^ 3 * K) by positivity)]
    have oC : (F.metric 0).c7 e x v v ≤ b * ‖v‖ ^ 2 := by
      have h := ((F.metric 0).c7 e x).le_opNorm₂ v v
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg 0 v)] at h
      calc
        _ ≤ ‖(F.metric 0).c7 e x‖ * ‖v‖ * ‖v‖ := h
        _ ≤ b * ‖v‖ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hzero (sq_nonneg ‖v‖)]
    exact hcomp.trans ((mul_le_mul hexp oC (hnonneg 0 v) (Real.exp_nonneg _)).trans_eq
      (by ring))
theorem wp9
    (hC : ai0.{u}) (n : ℕ) {K S ρ a : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hρ : 0 < ρ) (hρS : ρ < S / 2) (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [SecondCountableTopology M] [Qg M]
        [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        (F : bY n M (Iic 0)),
        (∀ t ≤ 0, mC (F.metric t)) →
        (∀ t ≤ 0, ∀ x, (F.connection t).aaO x) →
        ∀ p : M,
        (∀ t ≤ 0, ∀ x ∈ (F.metric 0).ball p (2 * S),
          (F.connection t).iQ x ≤ K) →
        ∀ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
        ∀ Φ : Qh (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
          Φ.source = Metric.ball 0 S → Φ 0 = p →
          (∀ v w, (F.metric 0).c7 (extChartAt (𝓡 n) p).symm
            (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) →
          HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w)) L.toContinuousLinearMap 0 →
          (∀ w ∈ Metric.ball 0 S,
            (F.metric 0).og (fun t => Φ (t • w))
              {t : ℝ | t • w ∈ Metric.ball 0 S}) →
          (∀ w ∈ Metric.ball 0 S,
            (F.metric 0).edist p (Φ w) = ENNReal.ofReal ‖w‖) →
          ∀ t ∈ Icc (-a) 0, ∀ x ∈ Metric.closedBall 0 ρ,
            ‖(F.metric t).c7 Φ x‖ ≤ B ∧
            ‖derivWithin (fun s => (F.metric s).c7 Φ x) (Iic 0) t‖ ≤ B := by
  obtain ⟨Z, hZ, yP⟩ :=
    ioV hC n 0 hK hS hρ hρS
  let b : ℝ := Real.exp (2 * (n : ℝ) ^ 3 * K * a) * Z
  have hb : 0 ≤ b := mul_nonneg (Real.exp_nonneg _) hZ
  refine ⟨max b (2 * (n : ℝ) ^ 3 * K * b), le_max_of_le_left hb, ?_⟩
  intro M _ _ _ _ _ _ F hcomplete yZ p kq L Φ hsource hzero hL hderiv ow hdist
    t ht x hx
  have hxnorm : ‖x‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hxS : x ∈ Metric.ball 0 S := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have apn : Φ x ∈ (F.metric 0).ball p (2 * S) := by
    change (F.metric 0).edist p (Φ x) < ENNReal.ofReal (2 * S)
    rw [hdist x hxS, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg x)]
    linarith
  have hz : ‖(F.metric 0).c7 Φ x‖ ≤ Z := by
    simpa only [norm_iteratedFDeriv_zero] using yP M F hcomplete yZ p kq
      L Φ hsource hzero hL hderiv ow hdist x hx
  have hnorm : ‖(F.metric t).c7 Φ x‖ ≤ b :=
    F.wp8 Φ x ha hK.le hZ
      (fun s hs => kq s hs.2 (Φ x) apn) hz ht
  refine ⟨hnorm.trans (le_max_left _ _), ?_⟩
  have he : Qe (𝓡 n) (𝓡 n) ∞ Φ (Metric.ball 0 S) := by
    simpa only [hsource] using Φ.contMDiffOn
  have j4 (v : Qa ℝ (Fin n)) :
      (F.metric t).c7 Φ x v v ≤ b * ‖v‖ ^ 2 := by
    have h := ((F.metric t).c7 Φ x).le_opNorm₂ v v
    have habs := le_abs_self ((F.metric t).c7 Φ x v v)
    rw [← Real.norm_eq_abs] at habs
    exact (habs.trans h).trans (by
      nlinarith [mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖v‖)])
  exact (F.piO (uniqueDiffOn_Iic 0)
    Metric.isOpen_ball he ht.2 hxS hb hK.le j4 (kq t ht.2 (Φ x) apn)).trans
      (le_max_right _ _)
theorem wqa
    (hC : ai0.{u}) (n k : ℕ) {K R : ℝ}
    (hK : 0 < K) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [SecondCountableTopology M] [Qg M]
        [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        (F : bY n M (Iic 0)),
        (∀ t ≤ 0, mC (F.metric t)) →
        (∀ t ≤ 0, ∀ x, (F.connection t).aaO x) →
        ∀ p : M,
        (∀ t ≤ 0, ∀ x ∈ (F.metric 0).ball p R,
          (F.connection t).iQ x ≤ K) →
        ∀ t ≤ 0, ∀ x ∈ (F.metric 0).ball p (R / 2),
          (F.connection t).aah k x ≤ D := by
  obtain ⟨D, hD, hbound⟩ := piP hC n k hK
    (by positivity : 0 < R / 2)
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ _ _ F hcomplete yZ p kq t ht x hx
  have hshift : (fun s : ℝ => s + t) '' Iic 0 ⊆ Iic 0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact add_nonpos hs ht
  have hne : (Iic (0 : ℝ)).Nontrivial :=
    ⟨-1, by norm_num, 0, by simp, by norm_num⟩
  let Ft := F.translate t hshift ordConnected_Iic hne
  have fCu : ∀ s ≤ 0, mC (Ft.metric s) :=
    fun s hs => hcomplete (s + t) (add_nonpos hs ht)
  have wqb : ∀ s ≤ 0, ∀ y, (Ft.connection s).aaO y :=
    fun s hs y => yZ (s + t) (add_nonpos hs ht) y
  have hball : (Ft.metric 0).ball x (R / 2) ⊆ (F.metric 0).ball x (R / 2) := by
    change (F.metric (0 + t)).ball x (R / 2) ⊆ _
    rw [zero_add]
    exact F.ioW x (R / 2) ht
      (fun s hs y _ v => ((F.connection s).aH9
        (hC.acO n M (F.metric s) (F.connection s)) y
          (yZ s hs y) v).1)
  have bl8 : ∀ s ≤ 0, ∀ y ∈ (Ft.metric 0).ball x (R / 2),
      (Ft.connection s).iQ y ≤ K := by
    intro s hs y hy
    apply kq (s + t) (add_nonpos hs ht) y
    have hy' := hball hy
    let := (F.metric 0).toMetricSpace
    rw [← (F.metric 0).toMetricSpace_ball] at hx hy' ⊢
    exact Metric.ball_subset_ball' (by
      have hx' : dist x p < R / 2 := hx
      linarith) hy'
  have cm1 : x ∈ (Ft.metric 0).ball x (R / 2 / 4) := by
    let := (Ft.metric 0).toMetricSpace
    rw [← (Ft.metric 0).toMetricSpace_ball]
    exact Metric.mem_ball_self (by positivity)
  have h := hbound M Ft fCu wqb x bl8 x cm1
  change (F.connection (0 + t)).aah k x ≤ D at h
  rwa [zero_add] at h
theorem piQ
    (hC : ai0.{u}) (n : ℕ) {K S : ℝ} (hK : 0 < K) (hS : 0 < S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < S / 2 ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [SecondCountableTopology M] [Qg M]
        [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        (F : bY n M (Iic 0)),
        (∀ t ≤ 0, mC (F.metric t)) →
        (∀ t ≤ 0, ∀ x, (F.connection t).aaO x) →
        ∀ p : M,
        (∀ t ≤ 0, ∀ x ∈ (F.metric 0).ball p (2 * S),
          (F.connection t).iQ x ≤ K) →
        ∀ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
        ∀ Φ : Qh (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
          Φ.source = Metric.ball 0 S → Φ 0 = p →
          (∀ v w, (F.metric 0).c7 (extChartAt (𝓡 n) p).symm
            (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) →
          HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w)) L.toContinuousLinearMap 0 →
          (∀ w ∈ Metric.ball 0 S,
            (F.metric 0).og (fun t => Φ (t • w))
              {t : ℝ | t • w ∈ Metric.ball 0 S}) →
          (∀ w ∈ Metric.ball 0 S,
            (F.metric 0).edist p (Φ w) = ENNReal.ofReal ‖w‖) →
          ∀ t ≤ 0, ∀ x ∈ Metric.closedBall 0 ρ, ∀ v,
            (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (F.metric t).c7 Φ x v v := by
  obtain ⟨Z, hZ, nQ⟩ := ioV hC n 1 hK hS
    (ρ := S / 4) (by positivity) (by linarith)
  let ρ : ℝ := min (S / 8) (1 / (2 * (Z + 1)))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρS : ρ < S / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have wqc : ρ ≤ S / 4 := (min_le_left _ _).trans (by linarith)
  have hZρ : Z * ρ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (Z + 1))).mp
      (show ρ ≤ 1 / (2 * (Z + 1)) from min_le_right _ _)
    nlinarith
  refine ⟨ρ, hρ, hρS, ?_⟩
  intro M _ _ _ _ _ _ F hcomplete yZ p kq L Φ hsource hzero hL hderiv ow hdist
    t ht x hx v
  have he : Qe (𝓡 n) (𝓡 n) ∞ Φ (Metric.ball 0 S) := by
    simpa only [hsource] using Φ.contMDiffOn
  let B := (F.metric 0).c7 Φ
  have hnorm := (F.metric 0).bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hS)))
    hzero hderiv hL
  have cQ : ‖B x - B 0‖ ≤ 1 / 2 := by
    have cRz : x ∈ Metric.closedBall 0 (S / 4) :=
      Metric.closedBall_subset_closedBall wqc hx
    have aJx := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (S / 4)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => ((F.metric 0).aii
        (he.contMDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.closedBall_subset_ball (by linarith : S / 4 < S) hy)))).differentiableAt (by simp))
      (fun y hy => by
        simpa only [norm_iteratedFDeriv_one] using nQ M F hcomplete yZ p kq
          L Φ hsource hzero hL hderiv ow hdist y hy)
      (Metric.mem_closedBall_self (by positivity : 0 ≤ S / 4)) cRz
    have hxnorm : ‖x‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    rw [sub_zero] at aJx
    exact aJx.trans ((mul_le_mul_of_nonneg_left hxnorm hZ).trans hZρ)
  have bJa := (B x - B 0).le_opNorm₂ v v
  have habs : |B x v v - ‖v‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have h : ‖(B x - B 0) v v‖ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := bJa.trans (by
      nlinarith [mul_le_mul_of_nonneg_right cQ (sq_nonneg ‖v‖)])
    simpa only [sub_apply, B, hnorm, real_inner_self_eq_norm_sq, Real.norm_eq_abs] using h
  have jG : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B x v v := by
    have h := (abs_le.mp habs).1
    linarith
  apply jG.trans
  exact F.jL7 (Φ x)
    (mfderiv (𝓡 n) (𝓡 n) Φ x v)
    (fun s hs => ((F.connection s).aH9
      (hC.acO n M (F.metric s) (F.connection s)) (Φ x)
        (yZ s hs (Φ x)) (mfderiv (𝓡 n) (𝓡 n) Φ x v)).1) ht (by simp) ht
end PoincareMT.bY
namespace PoincareMT.aaI
theorem wqe
    (n m : ℕ) (K Z : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {M : Type u} [Qb M]
        [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        (F : bY n M (Iic 0))
        {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qe (𝓡 n) (𝓡 n) ∞ e U →
        (∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible) →
        ∀ W : Set (Qa ℝ (Fin n)), W ⊆ U →
        (∀ t ∈ Icc (-a) 0, ∀ x ∈ W, ∀ v,
          α * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v ∧
          (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ j t, t ∈ Icc (-a) 0 → ∀ x ∈ W,
          (F.connection t).aah j (e x) ≤ K j) →
        (∀ j x, x ∈ W → ‖iteratedFDeriv ℝ j ((F.metric 0).c7 e) x‖ ≤ Z j) →
        ∀ t ∈ Icc (-a) 0, ∀ x ∈ W, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B := by
  induction m with
  | zero =>
      refine ⟨b, hb, ?_⟩
      intro M _ _ _ F U hU e he hi W hWU hell kq yP t ht x hx j hj
      have hj0 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_zero]
      apply atf.cyO _ hb
      · exact fun v w => (F.metric t).symm _ _ _
      · intro v
        rw [abs_of_nonneg (le_trans (by positivity) (hell t ht x hx v).1)]
        exact (hell t ht x hx v).2
  | succ q ih =>
      obtain ⟨B, hB, b4o⟩ := ih
      let A : ℝ := max B 1
      have hA : 1 ≤ A := le_max_right _ _
      obtain ⟨C, hC, aoC⟩ := c0V n q K hK hα hb A hA
      let E : ℝ := max (Z (q + 1)) 1 * Real.exp ((C + C) * a)
      have hE : 0 ≤ E := by dsimp only [E]; positivity
      refine ⟨max B E, le_max_of_le_left hB, ?_⟩
      intro M _ _ _ F U hU e he hi W hWU hell kq yP t ht x hx j hj
      have jG := b4o F hU he hi W hWU hell kq yP
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · apply le_trans _ (le_max_right B E)
        let cJl := Poincare.Geometry.bY.ad8.asr F
          (show Iio (0 : ℝ) ⊆ Iic 0 from fun s hs =>
            show s ≤ 0 from le_of_lt hs) ordConnected_Iio
          (show (Iio (0 : ℝ)).Nontrivial from
            ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩)
        have aox : Ql ℝ ∞
            (fun z : ℝ × Qa ℝ (Fin n) =>
              iteratedFDeriv ℝ (q + 1) ((F.metric z.1).c7 e) z.2)
            (Iic 0 ×ˢ U) := cSA
          (F.bdY hU he) (uniqueDiffOn_Iic 0) hU (q + 1)
        have hcont : ContinuousOn
            (fun s => iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 e) x)
            (Icc (-a) 0) := by
          have htime : Continuous (fun u : ℝ => (u, x)) :=
            continuous_id.prodMk continuous_const
          exact aox.continuousOn.comp (f := fun u : ℝ => (u, x)) htime.continuousOn
            (show MapsTo (fun u : ℝ => (u, x)) (Icc (-a) 0) (Iic 0 ×ˢ U) from
              fun _ hu => ⟨hu.2, hWU hx⟩)
        have hdiff : ∀ s ∈ Ioo (-a) 0, DifferentiableAt ℝ
            (fun u => iteratedFDeriv ℝ (q + 1) ((F.metric u).c7 e) x) s := by
          intro s hs
          have hsm := cl0
            (cJl.cux isOpen_Iio hU he) isOpen_Iio hU (q + 1)
          exact ((hsm.contDiffAt (x := (s, x))
            ((isOpen_Iio.prod hU).mem_nhds ⟨hs.2, hWU hx⟩)).comp s
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hbound : ∀ s ∈ Ioo (-a) 0,
            ‖deriv (fun u => iteratedFDeriv ℝ (q + 1)
              ((F.metric u).c7 e) x) s‖ ≤
            C + C * ‖iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 e) x‖ := by
          intro s hs
          have hsclosed : s ∈ Icc (-a) 0 := ⟨hs.1.le, hs.2.le⟩
          have h := aoC cJl isOpen_Iio hU he hi hs.2 (hWU hx)
            (fun v => (hell s hsclosed x hx v).1) (fun v => (hell s hsclosed x hx v).2)
            (fun d _ => kq d s hsclosed x hx)
            (fun d hd hdq => (jG s hsclosed x hx d hdq).trans
              ((le_max_left B 1).trans (by
                simpa only [pow_one] using pow_le_pow_right₀ hA hd)))
          simpa only [cJl, Poincare.Geometry.bY.ad8.asr, mul_add, mul_one] using h
        have a85 := wqf hcont hdiff hC hC
          (yP (q + 1) x hx) hbound ht
        apply a85.trans
        apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) (le_max_right (Z (q + 1)) 1))
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (add_nonneg hC hC)
        rw [abs_of_nonpos ht.2]
        linarith [ht.1]
      · exact (jG t ht x hx j (by omega)).trans (le_max_left B E)
end PoincareMT.aaI
namespace PoincareMT.bY
theorem piR
    (hC : ai0.{u}) (n : ℕ) {K S : ℝ} (hK : 0 < K) (hS : 0 < S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < S / 2 ∧ ∀ a : ℝ, 0 ≤ a → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ (M : Type u) [Qb M] [T3Space M]
          [SecondCountableTopology M] [Qg M]
          [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
          (F : bY n M (Iic 0)),
          (∀ t ≤ 0, mC (F.metric t)) →
          (∀ t ≤ 0, ∀ x, (F.connection t).aaO x) →
          ∀ p : M,
          (∀ t ≤ 0, ∀ x ∈ (F.metric 0).ball p (2 * S),
            (F.connection t).iQ x ≤ K) →
          ∀ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
          ∀ Φ : Qh (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
            Φ.source = Metric.ball 0 S → Φ 0 = p →
            (∀ v w, (F.metric 0).c7 (extChartAt (𝓡 n) p).symm
              (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) →
            HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w)) L.toContinuousLinearMap 0 →
            (∀ w ∈ Metric.ball 0 S,
              (F.metric 0).og (fun t => Φ (t • w))
                {t : ℝ | t • w ∈ Metric.ball 0 S}) →
            (∀ w ∈ Metric.ball 0 S,
              (F.metric 0).edist p (Φ w) = ENNReal.ofReal ‖w‖) →
            ∀ t ∈ Icc (-a) 0, ∀ x ∈ Metric.closedBall 0 ρ, ∀ j ≤ m,
              ‖iteratedFDeriv ℝ j ((F.metric t).c7 Φ) x‖ ≤ B := by
  obtain ⟨ρ, hρ, hρS, aBS⟩ := piQ hC n hK hS
  refine ⟨ρ, hρ, hρS, ?_⟩
  intro a ha m
  choose D hD acn using fun j =>
    wqa hC n j hK (by positivity : 0 < 2 * S)
  choose Z _hZ yP using fun j =>
    ioV hC n j hK hS hρ hρS
  obtain ⟨b, hb, aB6⟩ :=
    wp9 hC n hK hS hρ hρS ha
  obtain ⟨B, hB, a85⟩ := aaI.wqe
    n m D Z (fun j => (hD j).le) (a := a) (α := 1 / 2) (by norm_num) hb
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ _ _ F hcomplete yZ p kq L Φ hsource hzero hL hderiv ow hdist
  have he : Qe (𝓡 n) (𝓡 n) ∞ Φ (Metric.ball 0 S) := by
    simpa only [hsource] using Φ.contMDiffOn
  have hi : ∀ x ∈ Metric.ball 0 S, (mfderiv (𝓡 n) (𝓡 n) Φ x).IsInvertible := by
    intro x hx
    exact ⟨(Φ.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      (hsource.symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hsub : Metric.closedBall (0 : Qa ℝ (Fin n)) ρ ⊆ Metric.ball 0 S :=
    Metric.closedBall_subset_ball (by linarith)
  apply a85 F Metric.isOpen_ball he hi (Metric.closedBall 0 ρ) hsub
  · intro t ht x hx v
    refine ⟨aBS M F hcomplete yZ p kq L Φ hsource hzero hL hderiv ow hdist
      t ht.2 x hx v, ?_⟩
    have hnorm := (aB6 M F hcomplete yZ p kq L Φ hsource hzero hL hderiv
      ow hdist t ht x hx).1
    have h := ((F.metric t).c7 Φ x).le_opNorm₂ v v
    have habs := le_abs_self ((F.metric t).c7 Φ x v v)
    rw [← Real.norm_eq_abs] at habs
    exact (habs.trans h).trans (by
      nlinarith [mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖v‖)])
  · intro j t ht x hx
    apply acn j M F hcomplete yZ p kq t ht.2 (Φ x)
    change (F.metric 0).edist p (Φ x) < ENNReal.ofReal (2 * S / 2)
    rw [hdist x (hsub hx), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg x)]
    have hxnorm : ‖x‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    linarith
  · intro j x hx
    exact yP j M F hcomplete yZ p kq L Φ hsource hzero hL hderiv ow hdist x hx
theorem wqg
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [Qg M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (hC : ai0.{u}) {K S : ℝ} (hK : 0 < K) (hS : 0 < S)
    (F : ℕ → bY n M (Iic 0))
    (hcomplete : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (yZ : ∀ k t, t ≤ 0 → ∀ x,
      ((F k).connection t).aaO x)
    (p : ℕ → M)
    (kq : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (2 * S),
      ((F k).connection t).iQ x ≤ K)
    (L : ℕ → Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (Φ : ℕ → Qh (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (hzero : ∀ k, Φ k 0 = p k)
    (hL : ∀ k v w, ((F k).metric 0).c7
      (extChartAt (𝓡 n) (p k)).symm (extChartAt (𝓡 n) (p k) (p k))
        (L k v) (L k w) = inner ℝ v w)
    (hderiv : ∀ k, HasFDerivAt (fun w => extChartAt (𝓡 n) (p k) (Φ k w))
      (L k).toContinuousLinearMap 0)
    (ow : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).og (fun t => Φ k (t • w))
        {t : ℝ | t • w ∈ Metric.ball 0 S})
    (hdist : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).edist (p k) (Φ k w) = ENNReal.ofReal ‖w‖) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < S / 2 ∧ ∀ a : ℝ, 0 < a → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ∀ t ∈ Ioo (-a) 0, ∀ x ∈ Metric.closedBall 0 ρ,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
          ((F k).metric z.1).c7 (Φ k) z.2) (t, x)‖ ≤ B := by
  classical
  obtain ⟨ρs, hρs, wqh, ag1⟩ := piR hC n hK hS
  obtain ⟨ρe, hρe, _, aBS⟩ := piQ hC n hK hS
  let ρ : ℝ := min ρs ρe
  have hρ : 0 < ρ := lt_min hρs hρe
  have hρS : ρ < S / 2 := lt_of_le_of_lt (min_le_left _ _) wqh
  have hsub : Metric.closedBall (0 : Qa ℝ (Fin n)) ρ ⊆ Metric.ball 0 S :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨ρ, hρ, hρS, ?_⟩
  intro a ha m
  let f : ℕ → ℝ × Qa ℝ (Fin n) → aaI.aaT n :=
    fun k z => ((F k).metric z.1).c7 (Φ k) z.2
  let W : ℕ → Set (ℝ × Qa ℝ (Fin n)) :=
    fun _ => Ioo (-a) 0 ×ˢ Metric.closedBall 0 ρ
  let cJl (k : ℕ) := Poincare.Geometry.bY.ad8.asr (F k)
    (show Iio (0 : ℝ) ⊆ Iic 0 from fun s hs => show s ≤ 0 from le_of_lt hs) ordConnected_Iio
    (show (Iio (0 : ℝ)).Nontrivial from ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩)
  have he (k : ℕ) : Qe (𝓡 n) (𝓡 n) ∞ (Φ k) (Metric.ball 0 S) := by
    simpa only [hsource k] using (Φ k).contMDiffOn
  have hi (k : ℕ) (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 S) :
      (mfderiv (𝓡 n) (𝓡 n) (Φ k) x).IsInvertible :=
    ⟨((Φ k).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      ((hsource k).symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hf (k : ℕ) : Ql ℝ ∞ (f k) (Iio 0 ×ˢ Metric.ball 0 S) :=
    (cJl k).cux isOpen_Iio Metric.isOpen_ball (he k)
  have hrange (k : ℕ) (z : ℝ × Qa ℝ (Fin n))
      (hz : z ∈ Iio 0 ×ˢ Metric.ball 0 S) :
      aaI.Bootstrap.ah6 2 (f k) z ∈ aaI.boI n := by
    change ((aaI.aEy n
      (aaI.Bootstrap.ah6 2 (f k) z)).1).IsInvertible
    rw [aaI.aRi]
    exact ((F k).metric z.1).aVi (hi k z.2 hz.2).injective
  have aoC (k : ℕ) (z : ℝ × Qa ℝ (Fin n))
      (hz : z ∈ Iio 0 ×ˢ Metric.ball 0 S) :
      deriv (fun t => f k (t, z.2)) z.1 =
        aaI.a0J n (aaI.Bootstrap.ah6 2 (f k) z) := by
    rw [aaI.a0J, Function.comp_apply,
      aaI.aRi]
    exact aaI.dRe (cJl k)
      isOpen_Iio Metric.isOpen_ball (he k) (hi k) hz.1 hz.2
  have hall (q : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ∀ z ∈ W k, ∀ j ≤ q,
      ‖iteratedFDeriv ℝ j (fun x => f k (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ := ag1 a ha.le q
    refine ⟨B, hB, ?_⟩
    intro k z hz j hj
    exact hbound M (F k) (hcomplete k) (yZ k) (p k) (kq k) (L k) (Φ k)
      (hsource k) (hzero k) (hL k) (hderiv k) (ow k) (hdist k)
      z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2
      (Metric.closedBall_subset_closedBall (min_le_left _ _) hz.2) j hj
  have fCf (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in (⊤ : Filter ℕ), ∀ z ∈ W k,
      ‖iteratedFDeriv ℝ j (fun x => f k (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ := hall j
    exact ⟨B, hB, Filter.Eventually.of_forall (fun k z hz => hb k z hz j le_rfl)⟩
  have hcompact (j : ℕ) : ∃ Q : Set (aaI.Bootstrap.Jet
      (Qa ℝ (Fin n)) (aaI.aaT n) (2 + j)),
      Qj Q ∧ Q ⊆ (aaI.Bootstrap.aR2 2 j) ⁻¹'
        aaI.boI n ∧
      ∀ᶠ k in (⊤ : Filter ℕ), MapsTo (aaI.Bootstrap.ah6 (2 + j) (f k)) (W k) Q := by
    obtain ⟨B, hB, hb⟩ := hall (2 + j)
    obtain ⟨Q, hQ, wqj, agg⟩ :=
      aaI.da7 n j (a := 1 / 2) (by norm_num) B
    refine ⟨Q, hQ, wqj, Filter.Eventually.of_forall ?_⟩
    intro k z hz
    apply agg
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun d => hb k z hz d (by omega))
    · intro v
      exact aBS M (F k) (hcomplete k) (yZ k) (p k) (kq k) (L k) (Φ k)
        (hsource k) (hzero k) (hL k) (hderiv k) (ow k) (hdist k)
        z.1 hz.1.2.le z.2 (Metric.closedBall_subset_closedBall (min_le_right _ _) hz.2) v
  obtain ⟨B, hB, hbound⟩ := aaI.Bootstrap.eqP
    (⊤ : Filter ℕ) (aaI.bAv n)
    (aaI.bIO n) f
    (fun _ => Iio 0) (fun _ => Metric.ball 0 S) W hf
    (fun _ => isOpen_Iio) (fun _ => Metric.isOpen_ball)
    (fun _ _ hz => ⟨hz.1.2, hsub hz.2⟩) hrange aoC fCf hcompact m
  refine ⟨B, hB, ?_⟩
  intro k t ht x hx
  exact (Filter.eventually_top.mp hbound) k (t, x) ⟨ht, hx⟩
end PoincareMT.bY
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wuA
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
    (q : ℕ → M)
    (hcenter : Tendsto (fun i => Real.sqrt (Q i) * ((F.metric t₀).edist p (q i)).toReal)
      atTop (𝓝 1)) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧ ∀ᶠ i in atTop,
      let G := F.aCg (Q i) (hQ i) t₀ ht₀
      3 / 4 ≤ ((G.metric 0).edist p (q i)).toReal ∧
      (∀ s ≤ 0, ∀ x ∈ (G.metric 0).ball (q i) (2 * S),
        (G.connection s).iQ x ≤ 5) ∧
      ∃ L₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 S ∧ Φ.target = (G.metric 0).ball (q i) S ∧ Φ 0 = q i ∧
        (∀ a b, (G.metric 0).c7 (extChartAt (𝓡 n) (q i)).symm
          (extChartAt (𝓡 n) (q i) (q i)) (L₀ a) (L₀ b) = inner ℝ a b) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q i) (Φ w)) L₀.toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S,
          (G.metric 0).og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S, (G.metric 0).edist (q i) (Φ w) = ENNReal.ofReal ‖w‖ := by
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
  have ads : Tendsto (fun i =>
      (((F.aCg (Q i) (hQ i) t₀ ht₀).metric 0).edist p (q i)).toReal)
      atTop (𝓝 1) := by
    simpa only [evB] using hcenter
  refine ⟨S, hS, hSr, ?_⟩
  filter_upwards [cQ.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    ads.eventually_const_lt (by norm_num : (3 / 4 : ℝ) < 1)] with i jg hrad
  let G := F.aCg (Q i) (hQ i) t₀ ht₀
  have aby : 1 / 2 + 2 * (1 / 8) ≤ ((G.metric 0).edist p (q i)).toReal := by
    change 3 / 4 < ((G.metric 0).edist p (q i)).toReal at hrad
    linarith
  have dDL : B ≤ ((1 / 8 : ℝ)⁻¹) ^ 2 := hB4.trans (by norm_num)
  obtain ⟨_, _, L₀, Φ, hsource, htarget, dcE, horth, hderiv, ow, hdist⟩ :=
    F.lHD hC hcomplete yZ
      hK hbound hκ ark hn (Q i) (hQ i) t₀ ht₀ p (q i) hA.le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 8)
      avF jg.le aby dDL
  refine ⟨hrad.le, ?_, L₀, Φ, hsource, htarget, dcE, horth, hderiv, ?_, hdist⟩
  · intro s hs x hx
    have lIF : 1 / 2 + 2 * S ≤ ((G.metric 0).edist p (q i)).toReal := by
      linarith
    exact (F.ioU hC hcomplete
      yZ hK hbound (Q i) (hQ i) t₀ ht₀ p (by norm_num : (0 : ℝ) < 1 / 2)
      avF jg.le s hs x
      ((G.metric 0).fkD p (q i) lIF x hx).le).trans
        (hB4.trans (by norm_num))
  · intro w hw t ht
    exact ow w ((Metric.ball_subset_ball hSr.le) hw) t
      ((Metric.ball_subset_ball hSr.le) ht)
end PoincareMT.bY
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem dTt {n : ℕ}
    {B B' : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    (h : ∀ a b : Fin n, B (EuclideanSpace.basisFun (Fin n) ℝ a)
      (EuclideanSpace.basisFun (Fin n) ℝ b) =
        B' (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) :
    B = B' := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro a
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  exact h a
namespace aO
theorem pix
    {n : ℕ} {α : Type*} {l : Filter α} [l.NeBot]
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x : Qa ℝ (Fin n))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x)))
    (hpos : ∀ᶠ i in l, (aiq i).aaO x) :
    D.aaO x := by
  classical
  obtain ⟨hzero, hone, htwo⟩ :=
    RiemannianMetric.em9 x b h
  intro A hA
  let e := g.orthonormalBasis x
  have afR : Tendsto (fun i => ∑ a, ∑ b, ∑ c, ∑ d,
      A a b * A c d * (aiq i).jW x (e a) (e b) (e c) (e d)) l
      (𝓝 (D.bVG x A)) := by
    unfold bVG
    apply tendsto_finsetSum
    intro a _
    apply tendsto_finsetSum
    intro b _
    apply tendsto_finsetSum
    intro c _
    apply tendsto_finsetSum
    intro d _
    exact tendsto_const_nhds.mul (fDi aiq D x
      (e a) (e b) (e c) (e d) hzero hone htwo)
  apply ge_of_tendsto afR
  filter_upwards [hpos] with i hi
  exact (aiq i).e9l x hi e A hA
end aO
namespace d5
theorem lHn
    {n : ℕ} (C : d5 n) (gM : C.metric)
    (DM : @aO n C.carrier C.topologicalSpace C.chartedSpace C.isManifold gM)
    (q : C.carrier) (t : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (hp :
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      p ∈ (extChartAt (𝓡 n) q).target)
    (gE : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (fun _ y v w => C.aGK gM y v w) a b (t, x)) :
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
    DE.aaO p ↔
      DM.aaO ((extChartAt (𝓡 n) q).symm p) := by
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  let c := extChartAt (𝓡 n) q
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds' hp) h)
  apply DE.bOd DM hVo
    (fun x hx => (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q
      (hV hx).1).contMDiffAt (extChartAt_target_mem_nhds' (hV hx).1)
        |>.contMDiffWithinAt) (x := p) (hx := hpV)
  intro x hx
  have hB : gE.jd x = gM.c7 c.symm x :=
    dTt (hV hx).2
  intro u v
  exact congrArg (fun B => B u v) hB
end d5
namespace aNa
theorem lHn
    {n : ℕ} {T' T : ℝ} {C D : d5 n}
    {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U)
    (q : C.carrier) (p : ℝ × EuclideanSpace ℝ (Fin n))
    (ht : p.1 ∈ Ioo T' T)
    (hp :
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U)
    (gE : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p.2, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (aL1 F G e) a b (p.1, x)) :
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
    letI : TopologicalSpace D.carrier := D.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : IsManifold (𝓡 n) ∞ D.carrier := D.isManifold
    DE.aaO p.2 ↔
      (G.flow.connection p.1).aaO
        ((e.toFun (p.1, (extChartAt (𝓡 n) q).symm p.2)).2) := by
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  let : TopologicalSpace D.carrier := D.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) D.carrier := D.chartedSpace
  let : IsManifold (𝓡 n) ∞ D.carrier := D.isManifold
  let c := extChartAt (𝓡 n) q
  let f : C.carrier → D.carrier := fun y => (e.toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  have hc (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ W) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ W) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (c.symm x) :=
    e.aVQ hU ht hx.2
  have hderiv (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ W) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x =
        (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hp) h)
  apply DE.bOd (G.flow.connection p.1) hVo
    (fun x hx => ((hf x (hV hx).1).comp x (hc x (hV hx).1)).contMDiffWithinAt)
    (x := p.2) (hx := hpV)
  intro x hx
  have hcoeff := (hV hx).2
  have hB : gE.jd x =
      (G.w9 p.1).c7 (f ∘ c.symm) x := by
    apply dTt
    intro a b
    rw [hcoeff a b]
    change _ = (G.w9 p.1).inner (f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ b))
    rw [hderiv x (hV hx).1]
    rfl
  intro u v
  exact congrArg (fun B => B u v) hB
end aNa
namespace adL
theorem woT
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (t : ℝ) (ht : t ∈ Ioo T' T)
    (x : G.f9.carrier)
    (hpos : ∀ᶠ k : ℕ in atTop,
      let C := S.carrier (G.subsequence k)
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      ((S.flow (G.subsequence k)).flow.connection t).aaO
        ((G.embedding k).toFun (t, x)).2) :
    letI : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
      G.f9.chartedSpace
    letI : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
    (G.m4.flow.connection t).aaO x := by
  classical
  let : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let c := extChartAt (𝓡 n) x
  let p := c x
  have hp : p ∈ c.target := c.map_source (mem_extChartAt_source x)
  have hcx : (extChartAt (𝓡 n) x).symm p = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.f9.bDa
    (G.m4.w9 t) x t p hp
  have hg : ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
      g.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      G.f9.ahT x
        (fun _ y v w => G.f9.aGK (G.m4.w9 t) y v w)
        a b (t, y) := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)), aO g,
        ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
          gd.1.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b) =
          G.f9.ahT x
            (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
            a b (t, y) := by
    filter_upwards [G.jLA x (t, p) ht hp]
      with k hk
    obtain ⟨gk, Dk, Vk, dcz, eSE, heqk⟩ := hk
    exact ⟨⟨gk, Dk⟩, Filter.Eventually.mono (dcz.mem_nhds eSE) heqk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have woU : ∀ᶠ k in atTop, (gd k).2.aaO p := by
    obtain ⟨j, hj⟩ := G.aoZ (isCompact_singleton (x := x))
    filter_upwards [hgd, hpos, eventually_ge_atTop j] with k hk hpk hjk
    apply ((G.embedding k).lHn
      (G.ae9 k) x (t, p) ht
      ⟨hp, by rw [hcx]; exact G.auQ hjk (hj (mem_singleton x))⟩
      (gd k).1 (gd k).2 hk).2
    simpa only [hcx] using hpk
  have hlim := aO.pix
    (l := atTop) (fun k => (gd k).2) D p (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (by
      intro r _ a b
      simp only [OrthonormalBasis.coe_toBasis]
      erw [G.f9.bXw
        x _ t p g hg r a b]
      apply (G.gDx x r a b (t, p) ht hp).congr'
      filter_upwards [hgd] with k hk
      exact (G.f9.bXw
        x _ t p (gd k).1 hk r a b).symm) woU
  simpa only [hcx] using
    (G.f9.lHn
      (G.m4.w9 t) (G.m4.flow.connection t) x t p hp g D hg).1 hlim
theorem eSK
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (t : ℝ) (ht : t ∈ Ioo T' T)
    (hpos : ∀ᶠ k : ℕ in atTop,
      let C := S.carrier k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ x : C.carrier, ((S.flow k).flow.connection t).aaO x) :
    letI : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
      G.f9.chartedSpace
    letI : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
    ∀ x : G.f9.carrier,
      (G.m4.flow.connection t).aaO x := by
  intro x
  apply G.woT t ht x
  filter_upwards [G.ahP.tendsto_atTop.eventually hpos] with k hk
  exact hk _
end adL
namespace bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
end bY
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
theorem mmV
    {M : Type u} [Qb M] [T3Space M] [Qg M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iio 0))
    (yZ : ∀ s < 0, ∀ x, (F.connection s).aaO x)
    {t : ℝ} (ht : t < 0)
    (aBm : ∃ p, (F.connection t).iQ p ≠ 0)
    (hcomplete : mC (F.metric t))
    (f : M → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ y, ∀ v w, (F.connection t).e4 y v w +
      (F.connection t).k8 f y v w +
        (1 / (2 * t)) * (F.metric t).inner y v w = 0)
    (x : M) (v w : Qc (𝓡 3) x)
    (hv : (F.metric t).inner x v v = 1)
    (hw : (F.metric t).inner x w w = 1)
    (hvw : (F.metric t).inner x v w = 0)
    (hzero : (F.connection t).jW x v w v w = 0) :
    ∀ y, (F.connection t).aF y = -1 / t := by
  let c : ℝ := |t|⁻¹
  have hc : 0 < c := inv_pos.mpr (abs_pos.mpr ht.ne)
  have bvo : t + 0 / c = t := by simp
  have htime : MapsTo (fun s : ℝ => t + s / c) (Iic 0) (Iio 0) := by
    intro s hs
    exact add_lt_of_lt_of_nonpos ht (div_nonpos_of_nonpos_of_nonneg hs hc.le)
  let H := F.cmV c hc t htime ordConnected_Iic
    (show (Iic (0 : ℝ)).Nontrivial from ⟨-1, by norm_num, 0, by simp, by norm_num⟩)
  have d7 : H.metric 0 = ac3 (F.metric t) c hc := by
    simp only [H, p7m, zero_div, add_zero]
  have hop (s : ℝ) (hs : s ≤ 0) (y : M) :
      (H.connection s).aaO y :=
    F.cJk c hc t _ _ _ s y
      (yZ _ (htime hs) y)
  have hn : ∃ y, (H.connection 0).iQ y ≠ 0 := by
    obtain ⟨y, hy⟩ := aBm
    refine ⟨y, ?_⟩
    simp only [H, cmV, iF2]
    rw [congrArg (fun s => (F.connection s).iQ y) bvo]
    exact mul_ne_zero (inv_ne_zero hc.ne') hy
  have hcomp : mC (H.metric 0) := by
    rw [d7]
    exact cj3 _ _ _ hcomplete
  have zgL (y : M) (a b : Qc (𝓡 3) y) :
      (H.connection 0).e4 y a b + (H.connection 0).k8 f y a b =
        (1 / 2 : ℝ) * (H.metric 0).inner y a b := by
    simp only [H, cmV, zero_div, add_zero,
      dj1, a0l]
    change (F.connection (t + 0 / c)).e4 y a b +
      (F.connection (t + 0 / c)).k8 f y a b = _
    rw [congrArg (fun s => (F.connection s).e4 y a b +
      (F.connection s).k8 f y a b) bvo]
    have hcoeff : (1 / 2 : ℝ) * c = -(1 / (2 * t)) := by
      dsimp only [c]
      rw [abs_of_neg ht]
      field_simp
    rw [← mul_assoc, hcoeff]
    linarith only [adR y a b]
  let d := (Real.sqrt c)⁻¹
  have hdc : c * d * d = 1 := by
    dsimp only [d]
    have hs := Real.sq_sqrt hc.le
    have hn := (Real.sqrt_pos.mpr hc).ne'
    field_simp
    nlinarith
  have hvH : (H.metric 0).inner x (d • v) (d • v) = 1 := by
    rw [d7, a0l]
    simp only [map_smul, smul_apply, smul_eq_mul, hv]
    nlinarith only [hdc]
  have hwH : (H.metric 0).inner x (d • w) (d • w) = 1 := by
    rw [d7, a0l]
    simp only [map_smul, smul_apply, smul_eq_mul, hw]
    nlinarith only [hdc]
  have zgM : (H.metric 0).inner x (d • v) (d • w) = 0 := by
    rw [d7, a0l]
    simp only [map_smul, smul_apply, smul_eq_mul, hvw, mul_zero]
  have hzH : (H.connection 0).jW x (d • v) (d • w) (d • v) (d • w) = 0 := by
    simp only [H, cmV, c7x]
    rw [congrArg (fun s => (F.connection s).jW x
      (d • v) (d • w) (d • v) (d • w)) bvo]
    simp only [aO.bnX,
      aO.bxr, aO.bN8,
      aO.bst, hzero, mul_zero]
  intro y
  have hs := H.zgN hC hop hn hcomp f hf zgL
    x (d • v) (d • w) hvH hwH zgM hzH y
  simp only [H, cmV, bnW] at hs
  rw [congrArg (fun s => (F.connection s).aF y) bvo] at hs
  have he : (F.connection t).aF y = c := by
    have := congrArg (fun a : ℝ => c * a) hs
    simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_one] using this
  rw [he]
  dsimp only [c]
  rw [abs_of_neg ht]
  simp only [inv_neg, one_div, neg_div]
end PoincareMT.bY
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qi M] [Qm M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz 3 M} {S : afq K}
theorem mmV
    (L : awI S) (hC : kD.{u})
    (t : ℝ) (ht : t < 0) (x : L.convergence.limit.carrier.carrier)
    (v w : Qc (𝓡 3) x)
    (hv : (L.convergence.limit.flow.metric t).inner x v v = 1)
    (hw : (L.convergence.limit.flow.metric t).inner x w w = 1)
    (hvw : (L.convergence.limit.flow.metric t).inner x v w = 0)
    (hzero : (L.convergence.limit.flow.connection t).jW x v w v w = 0) :
    ∀ y, (L.convergence.limit.flow.connection t).aF y = -1 / t := by
  let : Qg L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  let : Qg (ULift.{u} L.convergence.limit.carrier.carrier) :=
    Homeomorph.ulift.connectedSpace_iff.mpr inferInstance
  let F := L.convergence.limit.flow
  let H : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  let e := Poincare.Manifold.bdh (𝓡 3) L.convergence.limit.carrier.carrier
  let f : ULift.{u} L.convergence.limit.carrier.carrier → ℝ :=
    fun y => L.potential (y.down, t)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) 2 f :=
    ((L.f2j t ht).comp e.contMDiff).of_le (by norm_cast)
  have hop (s : ℝ) (hs : s < 0) (y : ULift.{u} L.convergence.limit.carrier.carrier) :
      (H.connection s).aaO y :=
    (F.cAl s y).mpr
      (L.convergence.limit.au2 s hs y.down)
  have hn : ∃ y, (H.connection t).iQ y ≠ 0 := by
    obtain ⟨y, hy⟩ := L.fS6 t ht
    exact ⟨ULift.up y, by simpa only [H, F.b0V] using hy⟩
  have adR (y : ULift.{u} L.convergence.limit.carrier.carrier)
      (a b : Qc (𝓡 3) y) :
      (H.connection t).e4 y a b + (H.connection t).k8 f y a b +
        (1 / (2 * t)) * (H.metric t).inner y a b = 0 := by
    rw [F.qiW t (L.f2j t ht)]
    have awc := F.lhi e t y a b
    change (H.connection t).e4 y a b = _ at awc
    rw [awc]
    exact L.bMT t ht y.down
      (mfderiv (𝓡 3) (𝓡 3) e y a) (mfderiv (𝓡 3) (𝓡 3) e y b)
  let E := e.mfderivToContinuousLinearEquiv (by simp) (ULift.up x)
  let a := E.symm v
  let b := E.symm w
  have ha : mfderiv (𝓡 3) (𝓡 3) e (ULift.up x) a = v := E.apply_symm_apply v
  have hb : mfderiv (𝓡 3) (𝓡 3) e (ULift.up x) b = w := E.apply_symm_apply w
  have hva : (H.metric t).inner (ULift.up x) a a = 1 := by
    change (F.metric t).inner x
      (mfderiv (𝓡 3) (𝓡 3) e (ULift.up x) a)
      (mfderiv (𝓡 3) (𝓡 3) e (ULift.up x) a) = 1
    rwa [ha]
  have hwb : (H.metric t).inner (ULift.up x) b b = 1 := by
    change (F.metric t).inner x
      (mfderiv (𝓡 3) (𝓡 3) e (ULift.up x) b)
      (mfderiv (𝓡 3) (𝓡 3) e (ULift.up x) b) = 1
    rwa [hb]
  have hab : (H.metric t).inner (ULift.up x) a b = 0 := by
    change (F.metric t).inner x
      (mfderiv (𝓡 3) (𝓡 3) e (ULift.up x) a)
      (mfderiv (𝓡 3) (𝓡 3) e (ULift.up x) b) = 0
    rwa [ha, hb]
  have hz : (H.connection t).jW (ULift.up x) a b a b = 0 := by
    rw [(H.connection t).bdj (F.connection t)
      isOpen_univ e.contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ (ULift.up x)),
      ha, hb]
    exact hzero
  intro y
  have hs := H.mmV hC hop ht hn
    ((F.daL t).mpr (L.convergence.limit.complete t ht))
    f hf adR (ULift.up x) a b hva hwb hab hz (ULift.up y)
  simpa only [H, F.bWR] using hs
theorem zgO
    (L : awI S) (hC : kD.{u})
    (t : ℝ) (ht : t < 0) (x : L.convergence.limit.carrier.carrier)
    (v w : Qc (𝓡 3) x)
    (hv : (L.convergence.limit.flow.metric t).inner x v v = 1)
    (hw : (L.convergence.limit.flow.metric t).inner x w w = 1)
    (hvw : (L.convergence.limit.flow.metric t).inner x v w = 0)
    (hzero : (L.convergence.limit.flow.connection t).jW x v w v w = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : L.convergence.limit.carrier.carrier,
      |(L.convergence.limit.flow.connection t).iQ y| ≤ B := by
  refine ⟨9 * (-1 / t), mul_nonneg (by norm_num)
    (div_pos_of_neg_of_neg (by norm_num) ht).le, fun y => ?_⟩
  have hn : 0 ≤ (L.convergence.limit.flow.connection t).iQ y :=
    Real.sqrt_nonneg _
  rw [abs_of_nonneg hn]
  have hb := L.convergence.limit.b1X hC t ht y
  rwa [L.mmV hC t ht x v w hv hw hvw hzero y] at hb
end PoincareMT.awI
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
variable {M : Type u} [Qb M] [T3Space M] [SecondCountableTopology M]
  [Qg M] [Qi M] [Qm M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
omit [Qi M] [Qm M] in
theorem zeK
    (hP : byO.{u})
    (F : bY 3 M (Iio 1))
    (hcomplete : ∀ t < 1, mC (F.metric t))
    (hnonneg : ∀ t < 1, ∀ x, (F.connection t).aaO x)
    (w8 : ∀ t < 1, ∃ γ : ℝ → M, ∀ s r : ℝ,
      (F.metric t).edist (γ s) (γ r) = ENNReal.ofReal |s - r|)
    (t : ℝ) (ht : t < 1) (x : M) :
    (F.connection t).z6 x = (1 / 2 : ℝ) * (F.connection t).aF x ^ 2 := by
  obtain ⟨γ, hγ⟩ := w8 t ht
  have hD := hP.curvature.acO 3 M (F.metric t) (F.connection t)
  have m5 : (F.connection t).bKS := by
    intro y v
    exact ((F.connection t).aH9 hD y
      (hnonneg t ht y) v).1
  obtain ⟨hf, hu, _, hz, _⟩ := (F.metric t).gnN
    (F.connection t) (hcomplete t ht) m5 hγ
  exact (F.connection t).zeL hD hf hu hz x
theorem zeM
    (hP : byO.{u})
    (F : bY 3 M (Iio 1))
    (hcomplete : ∀ t < 1, mC (F.metric t))
    (hnonneg : ∀ t < 1, ∀ x, (F.connection t).aaO x)
    (hbound : ∀ T < 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ T, ∀ x,
      (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : ∀ t < 1,
      a9p (F.metric t) (F.connection t) κ)
    (w8 : ∀ t < 1, ∃ γ : ℝ → M, ∀ s r : ℝ,
      (F.metric t).edist (γ s) (γ r) = ENNReal.ofReal |s - r|)
    {c : ℝ} (hc : 0 < c)
    (jG : ∀ t < 1, ∀ x : M,
      c / (1 - t) ≤ (F.connection t).aF x) :
    ∀ t < 1, ∀ x : M, (F.connection t).aF x = 1 / (1 - t) := by
  have hpos (t : ℝ) (ht : t < 1) (x : M) :
      0 < (F.connection t).aF x :=
    (div_pos hc (sub_pos.mpr ht)).trans_le (jG t ht x)
  exact F.zeN
    (F.zeO
      hP hcomplete hnonneg hbound hκ hpos w8)
    (F.zeK hP hcomplete hnonneg w8)
    hc jG
end PoincareMT.bY
end
end
section
noncomputable section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
open RiemannianMetric
theorem jGM
    {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iic 0))
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ) (hnc : aBl F κ)
    (hscalar : ∃ p, 0 < (F.connection 0).aF p)
    (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, (F.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    let f := (F.metric 0).aiH γ
    letI : SecondCountableTopology M := (F.metric 0).secondCountableTopology
    ∃ (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (hu : aJ6 (F.connection 0) f)
      (hz : aIC (F.connection 0) f),
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) 2 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) 2 0
    ∃ hconn : ConnectedSpace (aty f),
    letI := hconn
    ∃ A : oz 2 (aty f),
      A.flow = F.ij6 hC hc hop hK hbound hf hu hz ∧
      A.kappa = κ / 2 ∧
      ∃ e : (aty f × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M,
        (∀ z, f (e z) = z.2) ∧
        (∀ (t : ℝ), t ≤ 0 → ∀ (z : aty f × ℝ)
          (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          (F.metric t).inner (e z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
              (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
        (∀ (t : ℝ), t ≤ 0 → ∀ x,
          (A.flow.connection t).iQ (e.symm x).1 =
            (F.connection t).iQ x) := by
  let f := (F.metric 0).aiH γ
  let : SecondCountableTopology M := (F.metric 0).secondCountableTopology
  let : NoncompactSpace M := (F.metric 0).nXf hγ
  have m5 : (F.connection 0).bKS := by
    intro x v
    exact ((F.connection 0).aH9
      (hC.acO 3 M (F.metric 0) (F.connection 0)) x (hop 0 le_rfl x) v).1
  obtain ⟨hf, hu, _, hz, _⟩ := (F.metric 0).gnN
    (F.connection 0) (hc 0 le_rfl) m5 hγ
  refine ⟨hf, hu, hz, ?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg 2 0
  let := alx hf (⊤ : Opens M) hreg 2 0
  have hp := F.ij7 hC (by norm_num)
    hc hop ⟨K, hK, hbound⟩ f hf hu hz
  let ckf := fun t ht => (hp t ht).2.1
  let dSq := fun t ht => (hp t ht).2.2
  let H := F.ij6 hC hc hop hK hbound hf hu hz
  obtain ⟨_, hconn, hcomplete, yZ, hnorm, hpos⟩ :=
    F.ij8 hf (show (0 : ℝ) ∈ Iic 0 by simp)
      ckf dSq hc hop hbound
  refine ⟨hconn, ?_⟩
  let : ConnectedSpace (aty f) := hconn
  have aya := F.lyu hC hc hop hK hbound hscalar
  have aBm : ∀ t ≤ 0, ∃ y, (H.connection t).iQ y ≠ 0 := by
    intro t ht
    obtain ⟨x, hx⟩ := aya t ht
    obtain ⟨y, hy⟩ := hpos t ht x hx
    refine ⟨y, ?_⟩
    intro hzero
    have hb := (H.connection t).bkD y
    rw [hzero, mul_zero] at hb
    exact hy.not_ge ((le_abs_self _).trans hb)
  let A : oz 2 (aty f) :=
    { flow := H
      kappa := κ / 2
      aqS := by positivity
      complete := hcomplete
      au2 := yZ
      a72 := fun t ht => ⟨K, hK, fun y => by
        have hnonneg : 0 ≤ (H.connection t).iQ y := Real.sqrt_nonneg _
        rw [abs_of_nonneg hnonneg]
        exact hnorm t ht y⟩
      a6N := aBm
      asd := F.vNk
        hC hc hop hK hbound hf hu hz hnc }
  refine ⟨A, rfl, rfl, ?_⟩
  obtain ⟨_, _, _, Φ, e, h0, hΦ, he, jU, _, _, _, _⟩ :=
    dNc (n := 2) (hc 0 le_rfl) hf hu hz
  have ad7 (t : ℝ) (ht : t ≤ 0) :
      (∀ (z : aty f × ℝ) (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
        (F.metric t).inner (e z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
            (H.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
      (∀ x, (H.connection t).iQ (e.symm x).1 =
        (F.connection t).iQ x) := by
    obtain ⟨_, _, _, Ψ, d, hΨ0, hΨ, hd, _, hm, _, hn, _⟩ :=
      dNc (n := 2)
        (hc t ht) hf (ckf t ht) (dSq t ht)
    have hde : d = e := by
      apply Diffeomorph.ext
      intro z
      rw [hd, he]
      have aak := hΨ (aFs f z.1)
      rw [(hp t ht).1] at aak
      have aap := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
        ((F.connection 0).bp1 hf |>.of_le (by simp)) aak
        (hΦ (aFs f z.1))
        (show Ψ 0 (aFs f z.1) = Φ 0 (aFs f z.1) by rw [hΨ0, h0])
      exact congrFun aap z.2
    rw [hde] at hm hn
    exact ⟨hm, hn⟩
  exact ⟨e, jU, fun t ht => (ad7 t ht).1, fun t ht => (ad7 t ht).2⟩
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open Proofs.je
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem xBG
    {lambda u : ℝ} (aaY : 0 ≤ lambda) (hu : u < 1)
    (beta : ℝ) (q : aZ) (z : ℝ) {r : ℕ}
    (T : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt E2 q) (chartAt E2 q q, z)
        (fun a => beta * (∏ i, aNf lambda (a i)) * T a) ≤
      beta ^ 2 * (max 1 lambda) ^ (2 * r) *
        akP u (chartAt E2 q) (chartAt E2 q q, z) T := by
  have aiL (i : Fin 3) : 0 ≤ aNf lambda i ∧
      aNf lambda i ≤ max 1 lambda := by
    unfold aNf
    split_ifs
    · exact ⟨aaY, le_max_right _ _⟩
    · exact ⟨zero_le_one, le_max_left _ _⟩
  simp only [lN.cuO hu, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have juy : 0 ≤ ∏ i, aNf lambda (a i) :=
    Finset.prod_nonneg fun i _ => (aiL (a i)).1
  have hprod : (∏ i, aNf lambda (a i)) ≤ (max 1 lambda) ^ r := by
    calc
      _ ≤ ∏ _i : Fin r, max 1 lambda :=
        Finset.prod_le_prod (fun i _ => (aiL (a i)).1) (fun i _ => (aiL (a i)).2)
      _ = _ := by simp
  have cbd : 0 ≤ max 1 lambda := zero_le_one.trans (le_max_left _ _)
  have aek := (sq_le_sq₀ juy (pow_nonneg cbd r)).mpr hprod
  have xGq : (∏ i, aNf lambda (a i)) ^ 2 ≤ (max 1 lambda) ^ (2 * r) := by
    simpa only [← pow_mul, Nat.mul_comm] using aek
  have xGr : 0 ≤ ∏ i : Fin r,
      (![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i) : ℝ) :=
    Finset.prod_nonneg fun i _ => (lN.eUs hu (a i)).le
  have h := mul_le_mul_of_nonneg_left xGq
    (mul_nonneg (mul_nonneg xGr (sq_nonneg beta)) (sq_nonneg (T a)))
  nlinarith only [h]
theorem xBI (q : aZ) (z d : ℝ) :
    akP 0 (chartAt E2 q) (chartAt E2 q q, z)
      (fun a : Fin 2 → Fin 3 => d *
        (ab6 0 (chartAt E2 q) (chartAt E2 q q, z) (a 0) (a 1) -
          c2Q 1 a)) = 2 * d ^ 2 := by
  rw [lN.cuO zero_lt_one]
  let f : (Fin 2 → Fin 3) → ℝ := fun a =>
    (∏ i, ![(2 * (1 - (0 : ℝ)))⁻¹, (2 * (1 - (0 : ℝ)))⁻¹, 1] (a i)) *
      (d * (ab6 0 (chartAt E2 q) (chartAt E2 q q, z) (a 0) (a 1) -
        c2Q 1 a)) ^ 2
  change (∑ a : Fin 2 → Fin 3, f a) = _
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [f, lN.fWh, c2Q]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Matrix.diagonal,
    Fin.forall_fin_two, h02, h12, h21]
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open Proofs.je
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem xBH
    (beta lambda c u : ℝ) (jg : beta * lambda ^ 2 = 1)
    (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (q : aZ) (p : V) (a : Fin 2 → Fin 3) :
    abt u (chartAt E2 q)
        (fun z v w => beta * awJ lambda c
          (fun z v w => B z v w) z v w) 0 p a =
      beta * cCq lambda c
        (abt u (chartAt E2 q) (fun z v w => B z v w) 0) p a +
      (beta - 1) * (ab6 u (chartAt E2 q) p (a 0) (a 1) -
        c2Q 1 a) := by
  have h := lXB lambda c u B q p a
  have abK : abt u (chartAt E2 q)
        (fun z v w => beta * awJ lambda c
          (fun z v w => B z v w) z v w) 0 p a =
      beta * abt u (chartAt E2 q)
        (awJ lambda c (fun z v w => B z v w)) 0 p a +
      (beta - 1) * ab6 u (chartAt E2 q) p (a 0) (a 1) := by
    simp only [abt, vh]
    ring
  rw [abK, h]
  simp only [c2Q, Fin.forall_fin_two, one_mul]
  by_cases hax : a 0 = 2 ∧ a 1 = 2
  · simp only [if_pos hax]
    nlinarith only [jg]
  · simp only [if_neg hax, mul_zero, add_zero, sub_zero]
theorem xBK
    (beta lambda c : ℝ) {u : ℝ} (hu : u < 1)
    (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (q : aZ) {U : Set V} (hU : IsOpen U)
    (hB : ∀ i j : Fin 3, Ql ℝ ∞
      (fun y => vh (fun z v w => B z v w) (chartAt E2 q) y i j) U)
    (k : ℕ) (p : V) (hp : aCj lambda c p ∈ U)
    (a : Fin (2 + (k + 1)) → Fin 3) :
    abt u (chartAt E2 q)
        (fun z v w => beta * awJ lambda c
          (fun z v w => B z v w) z v w) (k + 1) p a =
      beta * cCq lambda c
        (abt u (chartAt E2 q)
          (fun z v w => B z v w) (k + 1)) p a := by
  let Bs : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z => beta • B z
  have hBs (i j : Fin 3) : Ql ℝ ∞
      (fun y => vh (fun z v w => Bs z v w)
        (chartAt E2 q) y i j) U := by
    simpa only [Bs, vh, smul_apply, smul_eq_mul] using
      (contDiffOn_const.mul (hB i j) : Ql ℝ ∞
        (fun y => beta * vh (fun z v w => B z v w)
          (chartAt E2 q) y i j) U)
  have h := pH1 lambda c hu Bs q
    hU hBs k p hp a
  change abt u (chartAt E2 q)
      (fun z v w => beta * awJ lambda c
        (fun z v w => B z v w) z v w) (k + 1) p a =
    cCq lambda c
      (abt u (chartAt E2 q)
        (fun z v w => beta * B z v w) (k + 1)) p a at h
  rw [h]
  unfold cCq
  rw [xyM beta u hu (fun z v w => B z v w) q
    hU hB k _ hp a]
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
private theorem pLs (v : V) :
    Qe (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x : V => Bundle.TotalSpace.mk' V x (E := Qc (𝓡 n)) v) univ := by
  intro x _
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
theorem lXz
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0) (D1 : aO g1)
    (e : V ≃L[ℝ] V) (x u v : V) (i : Fin n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let H : r6 n V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    inner ℝ (b i) (e.symm (D1.aeZ u v x - D0.aeZ u v x)) =
      (1 / 2 : ℝ) * ∑ j, M04.aXd g1 x e.toContinuousLinearMap i j *
        (D0.j7 H x ![u, v, e (b j)] +
          D0.j7 H x ![v, u, e (b j)] -
          D0.j7 H x ![e (b j), u, v]) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let H : r6 n V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  have hconst (w : V) : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y : V => Bundle.TotalSpace.mk' V y (E := TangentSpace (𝓡 n)) w) x :=
    ((pLs w).contMDiffAt (by simp)).mdifferentiableAt (by simp)
  have hd (a c d : V) :
      M04.aHm D0 H
        ![fun _ => a, fun _ => c, fun _ => d] x =
      D0.j7 H x ![a, c, d] := by
    apply M04.bWh D0 (cCk g0 g1)
      isOpen_univ _ (mem_univ x)
    intro k
    fin_cases k <;> exact pLs _
  have h := xEe D0 D1 e
    (fun j _ => e (b j)) (hconst u) (hconst v) (fun j => hconst (e (b j)))
    (fun _ => rfl) i
  dsimp only at h ⊢
  dsimp only [H, b] at hd
  simp only [hd] at h
  convert! h using 1
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem pI4 (g : RiemannianMetric n M) (x : M)
    (e : Qa ℝ (Fin n) ≃L[ℝ] Qc (𝓡 n) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w) :
    M04.aSO g x e.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  exact fng g x e.toContinuousLinearMap v w |>.trans (he v w)
theorem xzR (g : RiemannianMetric n M) (x : M)
    (e : Qa ℝ (Fin n) ≃L[ℝ] Qc (𝓡 n) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w) (i j : Fin n) :
    M04.aXd g x e.toContinuousLinearMap i j = if i = j then 1 else 0 := by
  change inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
    ((M04.aSO g x e.toContinuousLinearMap).inverse
      (EuclideanSpace.basisFun (Fin n) ℝ j)) = _
  rw [pI4 g x e he, ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
theorem lYt {r : ℕ} (g : RiemannianMetric n M)
    (T : r6 n M r) (x : M)
    (hT : ∃ A : MultilinearMap ℝ (fun _ : Fin r => Qc (𝓡 n) x) ℝ,
      ∀ v, T x v = A v)
    (e : Qa ℝ (Fin n) ≃L[ℝ] Qc (𝓡 n) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w) :
    ‖(WithLp.toLp 2 (fun a : Fin r → Fin n =>
      T x (fun j => e (EuclideanSpace.basisFun (Fin n) ℝ (a j)))) :
      Qa ℝ (Fin r → Fin n))‖ = g.acp T x := by
  classical
  have hprod (a b : Fin r → Fin n) :
      (∏ j : Fin r, if a j = b j then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst b
      simp
    · rw [if_neg hab]
      obtain ⟨j, hj⟩ := not_forall.mp (fun h => hab (funext h))
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  have hN : 0 ≤ g.acp T x := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) hN).mp
  rw [dqG, M04.fMm g T x hT e]
  symm
  apply Finset.sum_congr rfl
  intro a _
  simp only [xzR g x e he, hprod, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, pow_two]
theorem lYn (g : RiemannianMetric n M)
    (T : r6 n M 2) (x : M)
    (hT : ∃ A : MultilinearMap ℝ (fun _ : Fin 2 => Qc (𝓡 n) x) ℝ,
      ∀ v, T x v = A v)
    (e : Qa ℝ (Fin n) ≃L[ℝ] Qc (𝓡 n) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w) :
    ‖(WithLp.toLp 2 (fun p : Fin n × Fin n =>
      T x ![e (EuclideanSpace.basisFun (Fin n) ℝ p.1),
        e (EuclideanSpace.basisFun (Fin n) ℝ p.2)]) :
      Qa ℝ (Fin n × Fin n))‖ = g.acp T x := by
  have h := fm9 (finTwoArrowEquiv (Fin n)).symm
    (fun a : Fin 2 → Fin n => T x (fun j => e (EuclideanSpace.basisFun (Fin n) ℝ (a j))))
  refine Eq.trans ?_ (h.trans (lYt g T x hT e he))
  apply congrArg (fun f : Fin n × Fin n → ℝ =>
    ‖(WithLp.toLp 2 f : Qa ℝ (Fin n × Fin n))‖)
  funext p
  apply congrArg (T x)
  funext j
  fin_cases j <;> rfl
theorem xzS
    {M : Type*} [Qb M] [Qd (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (T : r6 3 M 3) (x : M)
    (hT : ∃ A : MultilinearMap ℝ (fun _ : Fin 3 => Qc (𝓡 3) x) ℝ,
      ∀ v, T x v = A v)
    (e : Qa ℝ (Fin 3) ≃L[ℝ] Qc (𝓡 3) x)
    (he : ∀ v w, g.inner x (e v) (e w) = inner ℝ v w) :
    ‖aSV (fun i j k => T x
      ![e (EuclideanSpace.basisFun (Fin 3) ℝ i), e (EuclideanSpace.basisFun (Fin 3) ℝ j),
        e (EuclideanSpace.basisFun (Fin 3) ℝ k)])‖ = g.acp T x := by
  let f : (Fin 3 × (Fin 3 × Fin 3)) ≃ (Fin 3 → Fin 3) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun a => (a 0, a 1, a 2)
      left_inv := fun _ => rfl
      right_inv := by intro a; funext j; fin_cases j <;> rfl }
  have h := fm9 f
    (fun a : Fin 3 → Fin 3 => T x (fun j => e (EuclideanSpace.basisFun (Fin 3) ℝ (a j))))
  refine Eq.trans ?_ (h.trans (lYt g T x hT e he))
  apply congrArg (fun f : Fin 3 × (Fin 3 × Fin 3) → ℝ =>
    ‖(WithLp.toLp 2 f : Qa ℝ (Fin 3 × (Fin 3 × Fin 3)))‖)
  funext p
  apply congrArg (T x)
  funext j
  fin_cases j <;> rfl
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
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qi M] [Qm M] [T3Space M]
theorem xGA
    {X : Type v} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
    [Qi X] [Qm X] [T3Space X] [CompactSpace X]
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
    (N : nJ g) (E : d9 h) (D : aO h)
    (e : OpenPartialHomeomorph M X) (hsource : N.carrier ⊆ e.source)
    (aeS : E.connection = D)
    (o7 : E.carrier = e '' N.j9.carrier)
    (yQ : E.dD = N.j9.dD ∘ e.symm)
    (mo : ∀ x ∈ N.core, 0 < D.aF (e x)) :
    ∃ r : X → ℝ, ∀ y ∈ e '' N.core,
      0 < r y ∧ aem h D (h.ball y (r y)) = (r y)⁻¹ ^ 2 ∧
      Qj (closure (h.ball y (r y))) ∧
      closure (h.ball y (r y)) ⊆ e '' N.carrier := by
  classical
  have bLB : ∀ y : X, ∃ r : ℝ, y ∈ e '' N.core →
      0 < r ∧ aem h D (h.ball y r) = r⁻¹ ^ 2 ∧
      Qj (closure (h.ball y r)) ∧ closure (h.ball y r) ⊆ e '' N.carrier := by
    intro y
    by_cases hy : y ∈ e '' N.core
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨r, hr, _, hnorm, hcompact⟩ := Proofs.je.pG2
        h D (e x) (mo x hx)
      have hbounded : BddAbove (D.aF '' h.ball (e x) r) :=
        (hcompact.image (nD.atH D).continuous).bddAbove.mono
          (image_mono subset_closure)
      have bty : x ∈ N.vQ :=
        interior_subset (N.ar6 ▸ hx)
      have w7 := xB6 N E D e hsource
        aeS o7 yQ (mem_image_of_mem e bty) hr hbounded hnorm
      exact ⟨r, fun _ => ⟨hr, hnorm, w7⟩⟩
    · exact ⟨1, fun hmem => (hy hmem).elim⟩
  choose r hr using bLB
  exact ⟨r, hr⟩
theorem xGB
    [SecondCountableTopology M] [Qg M]
    {g : RiemannianMetric 3 M} (N : nJ g) (hcomplete : mC g)
    (m5 : ∀ x, ∀ w : Qc (𝓡 3) x, 0 ≤ N.connection.e4 x w w) :
    ∃ Lambda : ℝ, 1 < Lambda ∧ ∃ nu : ℝ, 0 < nu ∧
      ∃ b' : ℝ, N.aan⁻¹ < b' ∧
      ∀ {X : Type v} [Qb X]
        [Qd (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
        [Qi X] [Qm X] [T3Space X]
        [SecondCountableTopology X] [CompactSpace X]
        (h : RiemannianMetric 3 X) (D : aO h)
        (e : OpenPartialHomeomorph M X),
      Qe (𝓡 3) (𝓡 3) 1 e e.source →
      Qe (𝓡 3) (𝓡 3) 1 e.symm e.target → N.carrier ⊆ e.source →
      (∀ x ∈ e.source, ∀ w : Qc (𝓡 3) x,
        h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤
          Lambda * g.cV x w) →
      (∀ x ∈ e.source, ∀ w : Qc (𝓡 3) x,
        g.cV x w ≤
          Lambda * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w)) →
      (∀ x ∈ N.carrier, N.connection.aF x ≤ D.aF (e x) + nu) →
      ∀ E : d9 h, E.connection = D →
        E.carrier = e '' N.j9.carrier →
        E.dD = N.j9.dD ∘ e.symm →
      ∃ r : X → ℝ, ∀ y ∈ e '' N.core,
        0 < r y ∧ aem h D (h.ball y (r y)) = (r y)⁻¹ ^ 2 ∧
        Qj (closure (h.ball y (r y))) ∧
        closure (h.ball y (r y)) ⊆ e '' N.carrier ∧
        ENNReal.ofReal (b' * r y ^ 3) ≤ m7 h (h.ball y (r y)) := by
  obtain ⟨Lambda, aA9, nu0, cPO, b', hb', z9⟩ :=
    xFq N hcomplete m5
  obtain ⟨m, hm, _, _, _, hfloor, _⟩ := Proofs.je.gHD N
  let nu := min nu0 (m / 2)
  have hnu : 0 < nu := lt_min cPO (half_pos hm)
  refine ⟨Lambda, aA9, nu, hnu, b', hb', ?_⟩
  intro X _ _ _ _ _ _ _ _ h D e hf hi hsource j4 jG hscalar E aeS
    o7 yQ
  have mo (x : M) (hx : x ∈ N.core) : 0 < D.aF (e x) := by
    have bDp := N.ebs hx
    have nW := hfloor x bDp
    have acM := hscalar x bDp
    have cQ : nu ≤ m / 2 := min_le_right _ _
    linarith
  obtain ⟨r, hr⟩ := xGA N E D e hsource aeS o7
    yQ mo
  refine ⟨r, ?_⟩
  intro y hy
  have z4 := hr y hy
  refine ⟨z4.1, z4.2.1, z4.2.2.1, z4.2.2.2, ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  have hbounded : BddAbove (D.aF '' h.ball (e x) (r (e x))) :=
    (z4.2.2.1.image (nD.atH D).continuous).bddAbove.mono
      (image_mono subset_closure)
  exact z9 h D e hf hi hsource j4 jG
    (fun z hz => (hscalar z hz).trans (add_le_add le_rfl (min_le_left _ _)))
    x hx (r (e x)) z4.1 hbounded z4.2.1
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem xBh (g : RiemannianMetric n V)
    (e : V ≃L[ℝ] V) (i j : Fin n) :
    ContDiff ℝ ∞ (fun y : V => M04.aXd g y e.toContinuousLinearMap i j) := by
  change ContDiff ℝ ∞ (fun y : V =>
    inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      ((M04.aSO g y e.toContinuousLinearMap).inverse
        (EuclideanSpace.basisFun (Fin n) ℝ j)))
  exact ContDiff.inner ℝ contDiff_const
    ((pJV g e).clm_apply contDiff_const)
theorem pIh (g : RiemannianMetric n V)
    (e : V ≃L[ℝ] V) (x u : V) (i j : Fin n) :
    let A : V → V →L[ℝ] V := fun y => M04.aSO g y e.toContinuousLinearMap
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    fderiv ℝ (fun y => M04.aXd g y e.toContinuousLinearMap i j) x u =
      inner ℝ (b i) ((-((A x).inverse * (fderiv ℝ A x u) * (A x).inverse)) (b j)) := by
  let A : V → V →L[ℝ] V := fun y => M04.aSO g y e.toContinuousLinearMap
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hA : DifferentiableAt ℝ A x :=
    (gHO g e.toContinuousLinearMap).differentiable (by simp) x
  have hAi : DifferentiableAt ℝ (fun y => (A y).inverse) x :=
    (pJV g e).differentiable (by simp) x
  have hv := hAi.hasFDerivAt.clm_apply (hasFDerivAt_const (b j) x)
  have hd := (innerSL ℝ (b i)).hasFDerivAt.comp x hv
  have h := congrArg (fun L : V →L[ℝ] ℝ => L u) hd.fderiv
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    add_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at h
  rw [iv7 A hA (M04.c0v g x e) u] at h
  exact h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem jT4
    {epsilon u : ℝ} (hepsilon : 0 < epsilon) (hu : u < 1)
    (B : abl) (lZ : acF epsilon u B)
    (g1 : RiemannianMetric 3 E)
    (D0 : aO (lN.ayN u hu))
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E2 q) (lN.wP x) i j)
    (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hx : lN.wP.symm (0, s) ∈ U)
    (k : ℕ) (hk : k ≤ ⌊epsilon⁻¹⌋₊) :
    let H : r6 3 E 2 := fun y v =>
      g1.inner y (v 0) (v 1) - (lN.ayN u hu).inner y (v 0) (v 1)
    (lN.ayN u hu).acp
      (D0.aaC H k)
      (lN.wP.symm (0, s)) ≤ epsilon := by
  let H : r6 3 E 2 := fun y v =>
    g1.inner y (v 0) (v 1) - (lN.ayN u hu).inner y (v 0) (v 1)
  have hn := pKz u hu g1 D0 q B hU hcoeff s hx k
  have hterm := lN.fWi hu B (q, s) hk
  obtain ⟨bound, hbound, nQ⟩ := lZ.2
  have hsq : ((lN.ayN u hu).acp
      (D0.aaC H k)
      (lN.wP.symm (0, s))) ^ 2 ≤ epsilon ^ 2 :=
    hn.le.trans (hterm.trans ((nQ (q, s) hs).trans hbound.le))
  have hnonneg : 0 ≤ (lN.ayN u hu).acp
      (D0.aaC H k)
      (lN.wP.symm (0, s)) := Real.sqrt_nonneg _
  exact (sq_le_sq₀ hnonneg hepsilon.le).mp hsq
theorem pJv
    (u : ℝ) (hu : u < 1) (B : abl)
    (g1 : RiemannianMetric 3 E)
    (D0 : aO (lN.ayN u hu))
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E2 q) (lN.wP x) i j)
    (s : ℝ) (hx : lN.wP.symm (0, s) ∈ U)
    (order : ℕ) (horder : 2 ≤ order) :
    let H : r6 3 E 2 := fun y v =>
      g1.inner y (v 0) (v 1) - (lN.ayN u hu).inner y (v 0) (v 1)
    let g0 := lN.ayN u hu
    let x := lN.wP.symm (0, s)
    (g0.acp H x) ^ 2 + (g0.acp (D0.j7 H) x) ^ 2 +
      (g0.acp (D0.j7 (D0.j7 H)) x) ^ 2 ≤
        ah1 u B order (q, s) := by
  let H : r6 3 E 2 := fun y v =>
    g1.inner y (v 0) (v 1) - (lN.ayN u hu).inner y (v 0) (v 1)
  let f : ℕ → ℝ := fun j => akP u (chartAt E2 q)
    (chartAt E2 q q, s)
    (abt u (chartAt E2 q) B j (chartAt E2 q q, s))
  have hnorm (j : ℕ) : ((lN.ayN u hu).acp
      (D0.aaC H j)
      (lN.wP.symm (0, s))) ^ 2 = f j :=
    pKz u hu g1 D0 q B hU hcoeff s hx j
  have hnonneg (j : ℕ) : 0 ≤ f j := by rw [← hnorm j]; exact sq_nonneg _
  have hsum : ∑ j ∈ Finset.range 3, f j ≤ ∑ j ∈ Finset.range (order + 1), f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => hnonneg j)
  have aGy : f 0 + f 1 + f 2 ≤ ah1 u B order (q, s) := by
    change f 0 + f 1 + f 2 ≤ ∑ j ∈ Finset.range (order + 1), f j
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using hsum
  dsimp only
  change ((lN.ayN u hu).acp
      (D0.aaC H 0) _) ^ 2 +
    ((lN.ayN u hu).acp
      (D0.aaC H 1) _) ^ 2 +
    ((lN.ayN u hu).acp
      (D0.aaC H 2) _) ^ 2 ≤ _
  simpa only [hnorm] using aGy
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem xEa (u : ℝ) (hu : u < 1)
    (D0 : aO (lN.ayN u hu))
    (q : aZ) (s : ℝ) :
    ((lN.ayN u hu).acp D0.v9
      (lN.wP.symm (0, s))) ^ 2 =
      2 * ((2 * (1 - u))⁻¹) ^ 2 := by
  rw [pKx u hu q s _
    ((M04.isSmoothCovariantTensor_ricciEvaluation D0).1 _),
    lN.cuO hu]
  let f : (Fin 2 → Fin 3) → ℝ := fun a =>
    (∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i)) *
      (D0.v9 (lN.wP.symm (0, s))
        (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))) ^ 2
  change (∑ a : Fin 2 → Fin 3, f a) = _
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp f, Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j : Fin 3,
    (∏ k : Fin 2, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (![i, j] k)) *
      (D0.e4 (lN.wP.symm (0, s))
        (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2) = _
  simp_rw [lN.fmi u hu D0 q]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, oK,
    EuclideanSpace.inner_single_left]
  ring
theorem pJZ (u : ℝ) (hu : u ≤ 0)
    (D0 : aO (lN.ayN u (by linarith)))
    (q : aZ) (s : ℝ) :
    (lN.ayN u (by linarith)).acp D0.v9
      (lN.wP.symm (0, s)) ≤ (71 / 100 : ℝ) := by
  have hd : (2 : ℝ) ≤ 2 * (1 - u) := by linarith
  have hp : 0 < 2 * (1 - u) := by linarith
  have hi0 : 0 ≤ (2 * (1 - u))⁻¹ := (inv_pos.mpr hp).le
  have hi : (2 * (1 - u))⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hp (by norm_num)]
    linarith
  have hsq := xEa u (by linarith) D0 q s
  nlinarith only [hsq, hi, hi0]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xHr {X : Type u} [Qb X]
    [Qd E X] [Qf (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 E} (N : d9 g) (h : RiemannianMetric 3 X)
    {f : E → X} {U : Set E} (hU : IsOpen U)
    (hf : Qe (𝓡 3) (𝓡 3) ∞ f U) (hNU : N.carrier ⊆ U)
    (A : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ x ∈ U, ∀ v w : E,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) = A x v w)
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    oP h (f ∘ N.cO) z v w -
      oP g N.cO z v w =
        (A (N.cO z) - g.jd (N.cO z))
          (mfderiv Ic (𝓡 3) N.cO z v)
          (mfderiv Ic (𝓡 3) N.cO z w) := by
  have hx := hNU (N.a4z hz)
  have jU := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have htarget := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  unfold oP
  rw [mfderiv_comp z htarget jU]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, sub_apply]
  rw [hA _ hx]
  rfl
theorem xve {X : Type u} [Qb X]
    [Qd E X] [Qf (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 E} (N : d9 g) (h : RiemannianMetric 3 X)
    {f : E → X} {U : Set E} (hU : IsOpen U)
    (hf : Qe (𝓡 3) (𝓡 3) ∞ f U) (hNU : N.carrier ⊆ U)
    (A : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ x ∈ U, ∀ v w : E,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) = A x v w)
    (q : aZ) {y : n6}
    (hy : y.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (i l : Fin 3) :
    vh (oP h (f ∘ N.cO))
        (chartAt E₂ q) y i l -
      vh (oP g N.cO)
        (chartAt E₂ q) y i l =
      vh
        (fun z v w => (A (N.cO z) - g.jd (N.cO z))
          (mfderiv Ic (𝓡 3) N.cO z v)
          (mfderiv Ic (𝓡 3) N.cO z w)) (chartAt E₂ q) y i l :=
  xHr N h hU hf hNU A hA hy _ _
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "Tensor" => I → I → I → ℝ
theorem xBs
    (A : I → I → ℝ) (U S B : Tensor) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hA : ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2) :
      Qa ℝ (I × I))‖ ≤ Real.sqrt 3 * a)
    (hU : ‖aSV U‖ ≤ a ^ 2 * y)
    (hS : ‖aSV S‖ ≤ 3 * y)
    (hB : ‖aSV B‖ ≤ (3 / 2 : ℝ) * a * y) :
    |(1 / 2 : ℝ) *
        ((∑ i, ∑ j, ∑ k, ∑ l, A i j * U k k l * S l i j) -
          (∑ i, ∑ j, ∑ k, ∑ l, A i j * U i k l * S l k j)) +
      ((∑ i, ∑ j, ∑ k, ∑ l, A i j * B k k l * B l i j) -
        (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k i l * B l k j))| ≤
      18 * a ^ 3 * y ^ 2 := by
  let NA := ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2) :
    Qa ℝ (I × I))‖
  let NU := ‖aSV U‖
  let NS := ‖aSV S‖
  let NB := ‖aSV B‖
  let q1 := ∑ i, ∑ j, ∑ k, ∑ l, A i j * U k k l * S l i j
  let q2 := ∑ i, ∑ j, ∑ k, ∑ l, A i j * U i k l * S l k j
  let q3 := ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k k l * B l i j
  let q4 := ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k i l * B l k j
  have h1 : |q1| ≤ Real.sqrt 3 * NA * NU * NS :=
    pKc A U S
  have h2 : |q2| ≤ NA * NU * NS := pKd A U S
  have h3 : |q3| ≤ Real.sqrt 3 * NA * NB * NB :=
    pKc A B B
  have h4 : |q4| ≤ NA * NB * NB := by
    have h := pKd A (fun i k l => B k i l) B
    rw [lZf] at h
    exact h
  have hN : 0 ≤ NU * NS / 2 + NB ^ 2 := by
    dsimp only [NU, NS, NB]
    positivity
  have hUS : NU * NS ≤ (a ^ 2 * y) * (3 * y) :=
    mul_le_mul hU hS (norm_nonneg _) (by positivity)
  have hBs : NB ^ 2 ≤ ((3 / 2 : ℝ) * a * y) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hB
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ca2 : Real.sqrt 3 ≤ (9 / 5 : ℝ) := by nlinarith
  change |(1 / 2 : ℝ) * (q1 - q2) + (q3 - q4)| ≤ _
  calc
    _ ≤ (1 / 2 : ℝ) * (|q1| + |q2|) + (|q3| + |q4|) := by
      calc
        _ ≤ |(1 / 2 : ℝ) * (q1 - q2)| + |q3 - q4| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |q1 - q2| + |q3 - q4| := by rw [abs_mul]; norm_num
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (abs_sub q1 q2) (by norm_num)) (abs_sub q3 q4)
    _ ≤ (Real.sqrt 3 + 1) * NA * (NU * NS / 2 + NB ^ 2) := by
      nlinarith only [h1, h2, h3, h4]
    _ ≤ (Real.sqrt 3 + 1) * (Real.sqrt 3 * a) *
        (NU * NS / 2 + NB ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by positivity)) hN
    _ ≤ (Real.sqrt 3 + 1) * (Real.sqrt 3 * a) *
        (((a ^ 2 * y) * (3 * y)) / 2 + ((3 / 2 : ℝ) * a * y) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hUS (by norm_num)) hBs)
        (by positivity)
    _ = ((3 + Real.sqrt 3) * (15 / 4 : ℝ)) * (a ^ 3 * y ^ 2) := by
      ring_nf
      rw [hs2]
      ring
    _ ≤ 18 * (a ^ 3 * y ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [ca2]
    _ = _ := by ring
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xvc
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
    {S : anL F.n5} {eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 A) :
    let Q := (F.parameters.h t)⁻¹ ^ 2
    let hQ := sq_pos_of_pos (inv_pos.mpr hh)
    let g' := aEY (F.metric (t + s / Q)) Q hQ
    let D' := byK (F.metric (t + s / Q))
      (F.connection (t + s / Q)) Q hQ
    let q := aXu e initial comparison s hs
    (D'.aF (q x), aje g' D' (q x),
      D'.laplacian D'.aF (q x) + 2 * D'.z6 (q x)) =
    ((F.parameters.h t) ^ 2 * (F.connection (t + s / Q)).aF (q x),
      (F.parameters.h t) ^ 3 * aje (F.metric (t + s / Q))
        (F.connection (t + s / Q)) (q x),
      (F.parameters.h t) ^ 4 *
        ((F.connection (t + s / Q)).laplacian
          (F.connection (t + s / Q)).aF (q x) +
          2 * (F.connection (t + s / Q)).z6 (q x))) := by
  let Q := (F.parameters.h t)⁻¹ ^ 2
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr hh)
  let D := F.connection (t + s / Q)
  let q := aXu e initial comparison s hs
  change ((M13.aol D Q hQ).aF (q x),
    aje (M13.ado (F.metric (t + s / Q)) Q hQ)
      (M13.aol D Q hQ) (q x),
    (M13.aol D Q hQ).laplacian
      (M13.aol D Q hQ).aF (q x) +
      2 * (M13.aol D Q hQ).z6 (q x)) = _
  rw [M13.dEp, M13.lNe,
    M13.lNf]
  exact (pJB e initial comparison hh s hs hx).symm.trans
    (pJD e initial comparison hh s hs hx)
theorem pHs
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qi M] [Qm M] [T3Space M]
    (g : RiemannianMetric 3 M) (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    (N : nJ (aEY g Q hQ)) :
    ∃ H : nJ g, H.epsilon = N.epsilon ∧ H.aan = N.aan ∧
      H.connection = D ∧ H.core = N.core ∧ H.carrier = N.carrier := by
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  let H := N.cJC Q⁻¹ (inv_pos.mpr hQ)
  have aro : ame
      (M13.ado (aEY g Q hQ) Q⁻¹ (inv_pos.mpr hQ)) g
      (Diffeomorph.refl (𝓡 3) M ∞) 1 := by
    intro x v w
    simp only [Diffeomorph.coe_refl, mfderiv_id,
      one_mul, M13.bHZ, dpM]
    field_simp
    rfl
  obtain ⟨K, hE, hC, hD, lP, o7⟩ := H.gFo
    (Diffeomorph.refl (𝓡 3) M ∞) aro D
  refine ⟨K, hE, hC, hD, ?_, ?_⟩
  · have hc : K.core = H.core := by
      simpa only [Diffeomorph.coe_refl, image_id] using lP
    exact hc
  · have hc : K.carrier = H.carrier := by
      simpa only [Diffeomorph.coe_refl, image_id] using o7
    exact hc
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qi M] [Qm M] [T3Space M]
theorem xy7 {g : RiemannianMetric 3 M}
    (N : nJ g) :
    ∃ nu : ℝ, 0 < nu ∧ ∃ bR bG bE : ℝ,
      bR < N.aan ∧ bG < N.aan ∧ bE < N.aan ∧
      ∀ R G E : M → ℝ,
        (∀ x ∈ N.carrier,
          |R x - N.connection.aF x| ≤ nu ∧
          |G x - aje g N.connection x| ≤ nu ∧
          |E x - (N.connection.laplacian N.connection.aF x +
            2 * N.connection.z6 x)| ≤ nu) →
        (∀ x ∈ N.carrier, 0 < R x) ∧
        (∀ x ∈ N.carrier, ∀ y ∈ N.carrier, R y ≤ bR * R x) ∧
        (∀ x ∈ N.carrier, G x ≤ bG * R x ^ (3 / 2 : ℝ)) ∧
        ∀ x ∈ N.carrier, |E x| ≤ bE * R x ^ 2 := by
  obtain ⟨m, hm, b, hb, hbC, hfloor, hratio⟩ := Proofs.je.gHD N
  obtain ⟨o, ho⟩ := N.aA1
  have hoc : o ∈ N.carrier := by
    have hclosed : o ∈ N.vQ :=
      interior_subset (N.ar6 ▸ ho)
    exact (N.al8 ▸ hclosed).1
  let upper := b * N.connection.aF o
  have hrange (x : M) (hx : x ∈ N.carrier) :
      N.connection.aF x ∈ Icc m upper :=
    ⟨hfloor x hx, hratio o hoc x hx⟩
  obtain ⟨nuR, xy8, bR, hbR, hR⟩ := xy9 hm hb hbC
  obtain ⟨g0, hg0, awQ⟩ := N.aND
  have hgC : max g0 0 < N.aan := max_lt hg0 N.axN
  obtain ⟨nuG, lYl, bG, _, hbG, hG⟩ := pIL
    (M := upper) hm (le_max_right g0 0) hgC (show 0 ≤ (3 / 2 : ℝ) by norm_num)
  obtain ⟨e0, he0, ay2⟩ := N.aUC
  have heC : max e0 0 < N.aan := max_lt he0 N.axN
  obtain ⟨nuE, xza, bE, _, hbE, hE⟩ := pIL
    (M := upper) hm (le_max_right e0 0) heC (show (0 : ℝ) ≤ 2 by norm_num)
  let nu := min nuR (min nuG nuE)
  have hnu : 0 < nu := lt_min xy8 (lt_min lYl xza)
  have hnR : nu ≤ nuR := min_le_left _ _
  have hnG : nu ≤ nuG := (min_le_right _ _).trans (min_le_left _ _)
  have hnE : nu ≤ nuE := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨nu, hnu, bR, bG, bE, hbR, hbG, hbE, ?_⟩
  intro R G E lZ
  have hscalar (x : M) (hx : x ∈ N.carrier) (y : M) (hy : y ∈ N.carrier) :=
    hR _ _ (R x) (R y) (hfloor x hx) (hratio x hx y hy)
      ((lZ x hx).1.trans hnR) ((lZ y hy).1.trans hnR)
  refine ⟨fun x hx => (hscalar x hx x hx).1,
    fun x hx y hy => (hscalar x hx y hy).2, ?_, ?_⟩
  · intro x hx
    have hbound := (awQ x hx).trans (mul_le_mul_of_nonneg_right
      (le_max_left g0 0) (Real.rpow_nonneg (N.ahx x hx).le _))
    exact (hG _ (hrange x hx) _ (R x) (G x) hbound
      ((lZ x hx).1.trans hnG) ((lZ x hx).2.1.trans hnG)).2
  · intro x hx
    have hbound := (ay2 x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left e0 0) (sq_nonneg _))
    have hdiff := (abs_abs_sub_abs_le_abs_sub (E x)
      (N.connection.laplacian N.connection.aF x +
        2 * N.connection.z6 x)).trans ((lZ x hx).2.2.trans hnE)
    have h := (hE _ (hrange x hx) _ (R x) |E x|
      (by simpa only [Real.rpow_two] using hbound)
      ((lZ x hx).1.trans hnE) hdiff).2
    simpa only [Real.rpow_two] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
local notation "E" => cZ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem xGj {A B eta Lambda : ℝ}
    (hB : 0 ≤ B) (aA9 : 0 < Lambda)
    (jG : (1 - eta) * B ≤ A) (j4 : A ≤ (1 + eta) * B)
    (jBB : eta ≤ Lambda ^ 2 - 1)
    (lZW : eta ≤ 1 - Lambda⁻¹ ^ 2) :
    Real.sqrt A ≤ Lambda * Real.sqrt B ∧ Real.sqrt B ≤ Lambda * Real.sqrt A := by
  have aKe : 0 ≤ 1 - eta := by nlinarith [sq_nonneg Lambda⁻¹]
  have hA : 0 ≤ A := (mul_nonneg aKe hB).trans jG
  have hcancel : Lambda ^ 2 * Lambda⁻¹ ^ 2 = 1 := by field_simp [aA9.ne']
  have xg : 1 ≤ Lambda ^ 2 * (1 - eta) := by
    have h := mul_le_mul_of_nonneg_left lZW (sq_nonneg Lambda)
    nlinarith
  have yI : A ≤ Lambda ^ 2 * B :=
    j4.trans (mul_le_mul_of_nonneg_right (by linarith) hB)
  have aEm : B ≤ Lambda ^ 2 * A := by
    calc
      B = 1 * B := by ring
      _ ≤ (Lambda ^ 2 * (1 - eta)) * B := mul_le_mul_of_nonneg_right xg hB
      _ = Lambda ^ 2 * ((1 - eta) * B) := by ring
      _ ≤ Lambda ^ 2 * A := mul_le_mul_of_nonneg_left jG (sq_nonneg Lambda)
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg aA9.le (Real.sqrt_nonneg B), ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hB] using yI
  · apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg aA9.le (Real.sqrt_nonneg A), ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hA] using aEm
theorem pHr
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
    {S : anL F.n5} {eta Lambda : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (aA9 : 0 < Lambda)
    (jBB : eta ≤ Lambda ^ 2 - 1)
    (lZW : eta ≤ 1 - Lambda⁻¹ ^ 2) (s : ℝ) (hs : s ∈ J)
    {x : E} (hx : x ∈ F.n5.metric.ball 0 A) (v : E) :
    let q := aXu e initial comparison s hs
    let g' := aEY (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2)))
      ((F.parameters.h t)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hh))
    g'.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x v) ≤
        Lambda * (S.metric s).cV x v ∧
      (S.metric s).cV x v ≤
        Lambda * g'.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x v) := by
  have hB : 0 ≤ (S.metric s).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((S.metric s).pos x v hv).le
  obtain ⟨jG, j4⟩ := fXB e initial.chart comparison jh s hs hx v
  have h := xGj hB aA9 jG j4 jBB lZW
  simpa only [RiemannianMetric.cV,
    jTE e initial comparison s hs hh hx v v] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C)
  (p : afC S.constants)
  {F : kW.{u}} (O : adG F)
  (awR : F.n5 = S.setup.n5)
  (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
  {base Q T r : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
  (hT : 0 ≤ T) (aN1 : 64 * (T + 1) ≤ Q)
  (aAE : B.bo6 ≤ Q) (aCi : r⁻¹ ^ 2 ≤ Q)
  (awX : ai7 F)
  (auz : apl F (abg O ∩ Iio base) r)
  (aGp : ∀ u ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
    F.parameters.delta u ≤ B.delta S.setup.n5 S.constants)
include awR aPY hC hBase hT aN1 aAE aCi awX auz aGp
theorem xDH
    (h04 : kD.{u}) {W : al9 F}
    (H : apc W) {Z : l5.{u}} {U : Set Z.carrier}
    (e : abI H.generalized Z base Q (Icc (-T) 0) U)
    {x : Z.carrier} {L : ℝ} (hL : 1 ≤ L) (s : ℝ) (hs : s ∈ Ioo (-T) 0)
    (jJG : L < bee e x s) :
    let q := e.aaF s (Ioo_subset_Icc_self hs) x
    bhI (H.generalized.metric q.1)
      (H.generalized.connection q.1) q.2 (aTJ S B) := by
  classical
  let q := e.aaF s (Ioo_subset_Icc_self hs) x
  have ht : q.1 ∈ H.generalized.interval :=
    (H.generalized.aXf q.1).mp ⟨q.2⟩
  have aLS : q.1 ∈ Ico (base - T / Q) base := by
    have a6x := div_le_div_of_nonneg_right hs.1.le e.iO.le
    have clP : s / Q < 0 := div_neg_of_neg_of_pos hs.2 e.iO
    change base - T / Q ≤ base + s / Q ∧ base + s / Q < base
    rw [neg_div] at a6x
    constructor <;> linarith
  have bau : Q ≤ H.generalized.scalar q := by
    have dQI : bee e x s = H.generalized.scalar q / Q := by
      simp only [bee, dif_pos (Ioo_subset_Icc_self hs), q]
    rw [dQI] at jJG
    simpa only [one_mul] using (le_div_iff₀ e.iO).mp (hL.trans jJG.le)
  exact xDI S B p O awR aPY hC
    hBase hT aN1 aAE aCi awX auz aGp h04 H ht aLS q.2 bau
theorem pFF
    (P : aBn.{u}) {W : al9 F}
    (H : apc W) {Z : l5.{u}} {U : Set Z.carrier}
    (e : abI H.generalized Z base Q (Icc (-T) 0) U)
    {x : Z.carrier} (hx : x ∈ U) {L : ℝ} (hL : 1 ≤ L)
    (bGm : bee e x 0 ≤ L)
    (bCI : aTJ S B * L * T ≤ 1 / 4) {eta : ℝ} (jh : 0 < eta)
    (bT5 : bP8 (4 * L / 3) eta ≤ Q) :
    ∀ s (hs : s ∈ Icc (-T) 0),
      let q := e.aaF s hs x
      |H.generalized.aPX q| ≤ (13 * max (4 * L / 3) 1) * Q ∧
        (H.generalized.connection q.1).agn q.2 ≤ eta * Q := by
  have xDJ := pEi H
    (fun t ht => awX t (W.afN ht))
  apply xAO P xDJ e hx (neg_nonpos.mpr hT)
    (dqy S B).le (zero_lt_one.trans_le hL) bGm ?_ (by
      simpa only [neg_neg] using bCI) jh bT5
  exact xDH S B p O awR aPY hC
    hBase hT aN1 aAE aCi awX auz aGp P.m04 H e hL
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xGL
    {A m rate theta : ℝ} (hA : 0 < A) (hm : 0 < m)
    (apU : 0 < rate) (lX : 0 < theta) :
    ∃ L d : ℝ, 1 ≤ L ∧ 2 / m ≤ L ∧ 0 < d ∧ d ≤ m ∧ d ≤ 1 ∧
      64 * A * L * (2 * d) ≤ 1 ∧ 16 * L * d ≤ rate * theta := by
  obtain ⟨L, d0, hL, hmL, hd0, xHT, xHU, tO⟩ :=
    xHp hA hm
  let d := min d0 (rate * theta / (16 * L))
  have alq : 0 < L := zero_lt_one.trans_le hL
  have hd : 0 < d := lt_min hd0 (div_pos (mul_pos apU lX) (by positivity))
  have dzM : d ≤ d0 := min_le_left _ _
  refine ⟨L, d, hL, hmL, hd, dzM.trans xHT, dzM.trans xHU, ?_, ?_⟩
  · calc
      _ ≤ 64 * A * L * (2 * d0) :=
        mul_le_mul_of_nonneg_left (by linarith only [dzM]) (by positivity)
      _ ≤ 1 := tO
  · have h := (le_div_iff₀ (show 0 < 16 * L by positivity)).mp
      (min_le_right d0 (rate * theta / (16 * L)))
    change d * (16 * L) ≤ rate * theta at h
    nlinarith only [h]
theorem xGI
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ theta : ℝ, 0 < theta → theta < 1 →
      ∀ A : ℝ, S.n5.s9.radius + 5 < A →
      ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 2 ∧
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
          ∀ {C : l5.{u}} {V : Set C.carrier}
            {base Q shift T b c d L : ℝ},
            base ∈ Ico (wO p.i) O.H → 0 ≤ T → 64 * (T + 1) ≤ Q →
            apl F (abg O ∩ Iio base) nO →
            shift ≤ 0 → -T ≤ shift + b →
          ∀ E : rJ F C (base + shift / Q) Q (Icc b 0) V,
            IsOpen V → ∀ hc : c < 0, ∀ hb : b ∈ Icc (c - d) c,
            0 < L → 16 * L * d ≤ rate * theta →
          ∀ (hT : (base + shift / Q) + b / Q ∈ F.lG)
            [Nonempty (F.slice ((base + shift / Q) + b / Q)).carrier]
            (i : Fin (F.event ((base + shift / Q) + b / Q) hT).w6)
            (x : C.carrier), x ∈ V →
            E.forward b ⟨le_rfl, hb.2.trans hc.le⟩ x ∈
              ((F.event ((base + shift / Q) + b / Q) hT).caps i).carrier →
            (F.connection ((base + shift / Q) + b / Q)).aF
              (E.forward b ⟨le_rfl, hb.2.trans hc.le⟩ x) ≤ 4 * L * Q →
          let origin := base + shift / Q
          let birth := origin + b / Q
          let h := F.parameters.h birth
          let sigma := (c - b) / (Q * h ^ 2)
          rate / (8 * L) ≤ Q * h ^ 2 ∧
            ∃ e : rJ F (F.slice birth) birth (h⁻¹ ^ 2)
                (Ico 0 (bXI birth origin h theta))
                ((F.metric birth).ball ((F.event birth hT).caps i).tip (A * h)),
              ∃ initial : asT F birth hT i A,
                atT F (O.aUS old.alW).anT
                  A eta e initial.chart ∧
                (∀ hs y, y ∈ (F.metric birth).ball ((F.event birth hT).caps i).tip
                  (A * h) → HEq (e.forward 0 hs y) y) ∧
                ∃ dE5 : sigma ∈ Ico 0 (bXI birth origin h theta),
                  sigma ≤ theta / 2 ∧
                  (⟨birth + sigma / (h⁻¹ ^ 2),
                    e.forward sigma dE5 (E.forward b ⟨le_rfl, hb.2.trans hc.le⟩ x)⟩ :
                      Σ t, (F.slice t).carrier) =
                    ⟨origin + c / Q, E.forward c ⟨hb.2, hc.le⟩ x⟩ := by
  obtain ⟨rate, apU, tolerance⟩ := ivX S.apM
  refine ⟨rate, apU, ?_⟩
  intro theta lX chP A hA
  have agt : 0 < A := by linarith [S.n5.s9.radius_pos]
  obtain ⟨adu, aqQ, a5R, cIr⟩ := tolerance A agt theta chP
  refine ⟨adu, aqQ, a5R, ?_⟩
  intro eta jh auU nO aqL akr
  obtain ⟨cutoff, aix, bT6, eUX⟩ :=
    ivY S p hp nO aqL akr A eta theta agt jh
      lX chP
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O hH old aGd aLl next overlap C V base Q shift T b c d L
    hBase xHV aN1 aXo lZZ gIe E hV hc hb hL ddv aAm hn i x hx
    hcap hscalar
  let origin := base + shift / Q
  let birth := origin + b / Q
  have hQ := E.iO
  have fXj : b < 0 := hb.2.trans_lt hc
  have lZ9 : birth < origin :=
    add_lt_of_neg_right _ (div_neg_of_neg_of_pos fXj hQ)
  have l0a : origin ≤ base := by
    dsimp only [origin]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg lZZ hQ.le)
  have xHW : birth < base := lZ9.trans_le l0a
  have xHX : birth ∈ Ico (base - T / Q) base := by
    refine ⟨?_, xHW⟩
    have h := div_le_div_of_nonneg_right gIe hQ.le
    dsimp only [birth, origin]
    rw [add_div, neg_div] at h
    linarith only [h]
  have aGp := iwL p hBase xHV aN1
    (le_refl Q) (by norm_num : (0 : ℝ) ≤ 1) xHX
    (show birth ∈ Icc (birth - 0 / Q) birth by simp)
  have jUy : 0 < origin := aGp.1.1.trans_lt lZ9
  have l0b : origin ≤ O.H := l0a.trans hBase.2.le
  let raw := O.ecp origin jUy l0b
  let dqA : apF p F raw := old.cnD l0b
  let short := raw.aUS dqA.alW
  have ae8 : apl F (abg O ∩ Iio origin) nO :=
    aXo.restrict (fun _ ht => ⟨ht.1, ht.2.trans_le l0a⟩)
  have caps := eUX F O hH old aGd aLl next overlap
    origin jUy l0b ae8
  have ffK : birth ∈ abg raw := ⟨aGp.1.1, lZ9⟩
  have aSc : bJn F short birth aAm i A eta theta :=
    caps birth aAm ffK aGp.2.1 i
  have z5 : F.n5 = S.n5 := by
    rw [old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq short.anT S.apM.agW.flow :=
    (Proofs.wI.b2q raw dqA.alW).trans bjw
  have hh : 0 < F.parameters.h birth := F.parameters.h_pos birth aGp.1.1
  have czu : F.n5.s9.radius + 5 < A :=
    z5.symm ▸ hA
  let _inst : Nonempty (F.slice (short.H + b / Q)).carrier := hn
  apply xzj short E hV hc hb hL lX ddv
    aAm i czu x hx hcap hscalar ?_ aSc
  intro J U f initial comparison s hs hst z hz
  exact cIr F z5 short oq birth aAm hn i J U f initial
    (Proofs.je.ivQ jh auU comparison) hh s hs hst z hz
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem pII
    {F : kW.{u}} {C : l5.{u}}
    {origin scale a c : ℝ} {U : Set C.carrier}
    (D : rJ F C origin scale (Icc a c) U)
    (e0 : rJ F C origin scale (Icc c 0) U)
    (hac : a ≤ c) (hc : c ≤ 0) (hU : IsOpen U) (hne : U.Nonempty)
    (hjoin : ∀ x ∈ U, D.forward c ⟨hac, le_rfl⟩ x =
      e0.forward c ⟨le_rfl, hc⟩ x) :
    ∃ E : rJ F C origin scale (Icc a 0) U,
      (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc a 0) x,
        E.forward s hs' x = e0.forward s hs x) ∧
      ∀ s (hs : s ∈ Icc a c) (hs' : s ∈ Icc a 0) x, x ∈ U →
        E.forward s hs' x = D.forward s hs x := by
  classical
  let x0 := hne.choose
  let Q (s : ℝ) : Prop :=
    ∃ E : rJ F C origin scale (Icc s 0) U,
      ∀ t (ht : t ∈ Icc c 0) (ht' : t ∈ Icc s 0) x,
        E.forward t ht' x = e0.forward t ht x
  have hQc : Q c := ⟨e0, fun _ _ _ _ => rfl⟩
  have jg := e0.iO
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    simpa only [add_comm] using
      add_lt_add_left ((div_lt_div_iff_of_pos_right jg).mpr hst) origin
  have hJ : Icc (origin + a / scale) (origin + c / scale) ⊆ F.vO := by
    intro z hz
    have hinv : origin + (scale * (z - origin)) / scale = z := by
      rw [mul_div_cancel_left₀ _ jg.ne', add_sub_cancel]
    have hs : scale * (z - origin) ∈ Icc a c := by
      constructor
      · apply lB.le_iff_le.mp
        rw [hinv]
        exact hz.1
      · apply lB.le_iff_le.mp
        rw [hinv]
        exact hz.2
    exact D.afN ⟨scale * (z - origin), hs, hinv⟩
  let events : Set ℝ := (fun s : ℝ => origin + s / scale) ⁻¹' F.lG
  have hfinite : (events ∩ Ioc a c).Finite := by
    have hf := F.chl isCompact_Icc hJ
    apply (hf.preimage lB.injective.injOn).subset
    intro s hs
    exact ⟨hs.1, lB.monotone hs.2.1.le, lB.monotone hs.2.2⟩
  have hord : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, s ≤ t →
      Disjoint events (Ioc s t) → Q t → Q s := by
    intro s hs t ht hst hfree hQt
    obtain ⟨e, he⟩ := hQt
    rcases lt_or_eq_of_le hst with hst | heq
    · have cQ : Icc (origin + s / scale) (origin + t / scale) ⊆
          F.vO := by
        intro z hz
        exact hJ ⟨(lB.monotone hs.1).trans hz.1,
          hz.2.trans (lB.monotone ht.2)⟩
      have aGM : Disjoint F.lG
          (Ioc (origin + s / scale) (origin + t / scale)) := by
        apply Set.disjoint_left.mpr
        intro z hz hzI
        have hinv : origin + (scale * (z - origin)) / scale = z := by
          rw [mul_div_cancel_left₀ _ jg.ne', add_sub_cancel]
        have hze : scale * (z - origin) ∈ events := by
          change origin + (scale * (z - origin)) / scale ∈ F.lG
          rwa [hinv]
        apply Set.disjoint_left.mp hfree hze
        constructor
        · apply lB.lt_iff_lt.mp
          rw [hinv]
          exact hzI.1
        · apply lB.le_iff_le.mp
          rw [hinv]
          exact hzI.2
      obtain ⟨E, hE⟩ := Proofs.wI.fmO
        e hU (ht.2.trans hc) hst cQ aGM
      refine ⟨E, ?_⟩
      intro r hr hr' x
      rw [hE r ⟨ht.2.trans hr.1, hr.2⟩ hr' x]
      exact he r hr _ x
    · subst s
      exact ⟨e, he⟩
  have ae3 : ∀ t ∈ events ∩ Ioc a c, Q t →
      ∃ d ∈ Icc a t, d < t ∧ Q d := by
    intro t ht hQt
    obtain ⟨e, he⟩ := hQt
    have ht0 : t ≤ 0 := ht.2.2.trans hc
    let : Nonempty (F.slice (origin + t / scale)).carrier :=
      ⟨e.forward t ⟨le_rfl, ht0⟩ x0⟩
    have hT : origin + t / scale ∈ F.lG := ht.1
    let event := F.event (origin + t / scale) hT
    have hagree (x : C.carrier) (hx : x ∈ U) :
        e.forward t ⟨le_rfl, ht0⟩ x = D.forward t ⟨ht.2.1.le, ht.2.2⟩ x := by
      apply lYQ e D ht.2.2
        (fun _ hr => ⟨hr.1, hr.2.trans hc⟩)
        (fun _ hr => ⟨ht.2.1.le.trans hr.1, hr.2⟩) x hx x hx
      exact (he c ⟨le_rfl, hc⟩ _ x).trans (hjoin x hx).symm
    have hret : e.forward t ⟨le_rfl, ht0⟩ '' U ⊆ interior event.at5 := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hagree x hx]
      exact D.bcA t ⟨ht.2.1.le, ht.2.2⟩ hT
        ⟨a, ⟨le_rfl, hac⟩, ht.2.1⟩ (mem_image_of_mem _ hx)
    let d := max a (scale * (event.kQ - origin))
    have had : a ≤ d := le_max_left _ _
    have hdt : d < t := by
      apply max_lt ht.2.1
      have hpre : event.kQ - origin < t / scale := by
        linarith [event.ag9]
      simpa only [mul_comm] using (lt_div_iff₀ jg).mp hpre
    have hd : event.kQ ≤ origin + d / scale := by
      have hmul : (event.kQ - origin) * scale ≤ d := by
        simpa only [mul_comm] using le_max_right a (scale * (event.kQ - origin))
      have hdiv := (le_div_iff₀ jg).mpr hmul
      linarith
    obtain ⟨E, hE⟩ := gHc
      e hU ht0 hdt hT hd hret
    refine ⟨d, ⟨had, hdt.le⟩, hdt, E, ?_⟩
    intro r hr hr' x
    rw [hE r ⟨ht.2.2.trans hr.1, hr.2⟩ hr' x]
    exact he r hr _ x
  obtain ⟨E, hE⟩ :=
    Proofs.wI.fWW hac hfinite Q hQc hord ae3
  refine ⟨E, hE, ?_⟩
  intro s hs hs' x hx
  apply lYQ E D hs.2
    (fun _ hr => ⟨hs.1.trans hr.1, hr.2.trans hc⟩)
    (fun _ hr => ⟨hs.1.trans hr.1, hr.2⟩) x hx x hx
  exact (hE c ⟨le_rfl, hc⟩ _ x).trans (hjoin x hx).symm
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
noncomputable def exl (u : ℝ) (hu : u < 1) : E ≃L[ℝ] E :=
  lN.wP.trans
    (((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E2)
      (Units.mk0 (Real.sqrt (2 * (1 - u)))⁻¹
        (by
          have h : 0 < 2 * (1 - u) := by linarith only [hu]
          exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr h))))).prodCongr
          (ContinuousLinearEquiv.refl ℝ ℝ)).trans lN.wP.symm)
theorem lZF (u : ℝ) (hu : u < 1) (v : E) :
    lN.wP (exl u hu v) =
      ((Real.sqrt (2 * (1 - u)))⁻¹ • (lN.wP v).1,
        (lN.wP v).2) := by
  simp only [exl, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply]
  rfl
theorem lZB (u : ℝ) (hu : u < 1) :
    exl u hu (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  apply lN.wP.injective
  rw [lZF, lN.cTh]
  simp [oK]
theorem pKH (u : ℝ) (hu : u < 1)
    (s : ℝ) (v w : E) :
    (lN.ayN u hu).inner
      (lN.wP.symm (0, s))
      (exl u hu v) (exl u hu w) = inner ℝ v w := by
  have xg : 0 < 2 * (1 - u) := by linarith only [hu]
  have hcancel : (2 * (1 - u)) *
      ((Real.sqrt (2 * (1 - u)))⁻¹ * (Real.sqrt (2 * (1 - u)))⁻¹) = 1 := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt xg.le, mul_inv_cancel₀ xg.ne']
  have hsplit : inner ℝ (lN.wP v).1
      (lN.wP w).1 +
        (lN.wP v).2 * (lN.wP w).2 =
      inner ℝ v w := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      lN.itP, lN.itQ,
      RCLike.inner_apply, conj_trivial]
    change w 0 * v 0 + w 1 * v 1 + v 2 * w 2 =
      w 0 * v 0 + w 1 * v 1 + w 2 * v 2
    ring
  change lN.bJw u
    (lN.wP.symm (0, s))
      (exl u hu v) (exl u hu w) = _
  rw [lN.dEJ, ContinuousLinearEquiv.apply_symm_apply,
    lZF, lZF]
  simp only [norm_zero, zero_pow (by omega : 2 ≠ 0), zero_add,
    real_inner_smul_left, real_inner_smul_right]
  calc
    _ = ((2 * (1 - u)) *
        ((Real.sqrt (2 * (1 - u)))⁻¹ * (Real.sqrt (2 * (1 - u)))⁻¹)) *
        inner ℝ (lN.wP v).1 (lN.wP w).1 +
        (lN.wP v).2 * (lN.wP w).2 := by ring
    _ = _ := by rw [hcancel, one_mul]; exact hsplit
theorem xEG (u : ℝ) (hu : u < 1)
    (D : aO (lN.ayN u hu))
    (q : aZ) (s : ℝ) :
    D.e4 (lN.wP.symm (0, s))
      (exl u hu (EuclideanSpace.basisFun (Fin 3) ℝ 2))
      (exl u hu (EuclideanSpace.basisFun (Fin 3) ℝ 2)) = 0 := by
  rw [lZB]
  convert lN.fmi u hu D q s 2 2 using 1
  norm_num [oK, Matrix.cons_val_two]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
local notation "E" => cZ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
noncomputable local instance afey :
    Qn (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afez :
    NormedSpace ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem xz0
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
    {S : anL F.n5} {eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J)
    {x : E} (hx : x ∈ F.n5.metric.ball 0 A) {mu : ℝ}
    (jG : ∀ v : E, mu * a6Z e initial.chart s hs x v v ≤
      rH.bGa (aax (a6Z e initial.chart s hs) x) v v)
    (w : Qc (𝓡 3) (e.forward s hs (initial.chart x))) :
    (mu / (F.parameters.h t) ^ 2) *
        (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))).inner
          (e.forward s hs (initial.chart x)) w w ≤
      (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).e4
        (e.forward s hs (initial.chart x)) w w := by
  let Q := (F.parameters.h t)⁻¹ ^ 2
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr hh)
  let g := F.metric (t + s / Q)
  let D := F.connection (t + s / Q)
  let gQ := aEY g Q hQ
  let DQ := byK g D Q hQ
  let f := aXu e initial comparison s hs
  have ax7 : x ∈ f.source := by
    rwa [ddz]
  have hinv (y : E) (hy : y ∈ f.source) :
      (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    ⟨(f.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  obtain ⟨gE, DE, V, hV, hxV, hVU, d7⟩ :=
    gQ.eT0 f f.open_source ax7
      f.contMDiffOn (fun y hy => (hinv y hy).injective)
  have acP : gE.jd =ᶠ[𝓝 x]
      a6Z e initial.chart s hs := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    have dRJ : y ∈ F.n5.metric.ball 0 A := by
      have h := hVU hy
      rwa [ddz] at h
    exact (congrArg (fun B : aaT 3 => B a b) (d7 y hy)).trans
      (jTE e initial comparison s hs hh dRJ a b)
  have hlocal (v : E) : mu * gE.inner x v v ≤ DE.e4 x v v := by
    have h := jG v
    rw [← dnM acP,
      rH.iqH DE, ← acP.self_of_nhds] at h
    exact h
  have c9l (y : E) (hy : y ∈ V) (a b : E) :
      gE.inner y a b = gQ.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b) :=
    congrArg (fun B : aaT 3 => B a b) (d7 y hy)
  have hhom : ame g gQ
      (Diffeomorph.refl (𝓡 3) (F.slice (t + s / Q)).carrier ∞) Q := by
    intro y a b
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  have jg (y : (F.slice (t + s / Q)).carrier)
      (a b : Qc (𝓡 3) y) : DQ.e4 y a b = D.e4 y a b := by
    simpa only [Diffeomorph.coe_refl, mfderiv_id, ContinuousLinearMap.id_apply, id_eq] using
      M13.cGE g gQ
        (Diffeomorph.refl (𝓡 3) (F.slice (t + s / Q)).carrier ∞) Q hQ hhom D DQ y a b
  obtain ⟨v, hv⟩ := (hinv x ax7).surjective w
  have asQ := DE.bgB DQ hV (f.contMDiffOn.mono hVU)
    c9l hxV v v
  have h := hlocal v
  rw [asQ, jg, c9l x hxV, hv] at h
  change mu * (Q * g.inner (f x) w w) ≤ D.e4 (f x) w w at h
  have xg : mu / (F.parameters.h t) ^ 2 = mu * Q := by
    dsimp only [Q]
    rw [inv_pow, div_eq_mul_inv]
  change (mu / (F.parameters.h t) ^ 2) * g.inner (f x) w w ≤ D.e4 (f x) w w
  rw [xg, mul_assoc]
  exact h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je aaI Proofs.wI
noncomputable local instance afea :
    Qn (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeb : NormedSpace ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
theorem xuV {g0 : k5}
    (standard : agj g0) {theta A nu : ℝ}
    (lX : theta < 1) (hA : 0 < A) (m : ℕ) (hnu : 0 < nu) :
    ∃ adu delta : ℝ, 0 < adu ∧ 0 < delta ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ v ∈ Icc 0 theta, |s - v| < delta →
      ∀ x ∈ F.n5.metric.ball 0 A, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (a6Z e initial.chart s hs) x -
          iteratedFDeriv ℝ j (S.metric v).jd x‖ ≤ nu := by
  obtain ⟨C, hC, apV⟩ :=
    lXl standard lX hA m
  obtain ⟨delta, hdelta, htime⟩ := xuu standard.flow
    (by simpa only [standard.aNY] using lX)
    (M36.byJ g0 hA.le) m (half_pos hnu)
  refine ⟨min (1 / ((m : ℝ) + 1)) (nu / (2 * C)), delta,
    lt_min (by positivity) (div_pos hnu (mul_pos (by norm_num) hC)), hdelta, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh aqQ comparison s hs hst
    v hv iJ x hx j hj
  have fO := apV F z5 S hS t hT hn i J U e initial eta jh
    (aqQ.trans (min_le_left _ _)) comparison s hs hst x hx j hj
  have ad7 : C * eta ≤ nu / 2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hC)).mp
      (aqQ.trans (min_le_right _ _))
    nlinarith
  have dbJ : s ∈ Icc 0 theta := ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  have hclosed : x ∈ {y | g0.metric.edist 0 y ≤ ENNReal.ofReal A} := by
    rw [← z5]
    exact (show F.n5.metric.edist 0 x < ENNReal.ofReal A from hx).le
  cases z5
  cases hS
  have kJ := htime s dbJ v hv iJ x hclosed j hj
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (a6Z e initial.chart s hs) x -
          iteratedFDeriv ℝ j (standard.flow.metric s).jd x‖ +
        ‖iteratedFDeriv ℝ j (standard.flow.metric s).jd x -
          iteratedFDeriv ℝ j (standard.flow.metric v).jd x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ nu / 2 + nu / 2 := add_le_add (fO.trans ad7) kJ.le
    _ = nu := by ring
theorem jTB {g0 : k5}
    (standard : agj g0) {theta A nu : ℝ}
    (lX : theta < 1) (hA : 0 < A) (hnu : 0 < nu) :
    ∃ adu delta : ℝ, 0 < adu ∧ 0 < delta ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart →
      0 < F.parameters.h t →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ v ∈ Icc 0 theta, |s - v| < delta →
      ∀ x ∈ F.n5.metric.ball 0 A,
      let h := F.parameters.h t
      let D := F.connection (t + s / (h⁻¹ ^ 2))
      let p := e.forward s hs (initial.chart x)
      ‖(h ^ 2 * D.aF p,
          h ^ 3 * aje (F.metric (t + s / (h⁻¹ ^ 2))) D p,
          h ^ 4 * (D.laplacian D.aF p + 2 * D.z6 p)) -
        ((S.connection v).aF x,
          aje (S.metric v) (S.connection v) x,
          (S.connection v).laplacian (S.connection v).aF x +
            2 * (S.connection v).z6 x)‖ ≤ nu := by
  obtain ⟨adu, aqQ, aVy⟩ :=
    pHk standard lX hA (half_pos hnu)
  obtain ⟨delta, hdelta, htime⟩ := xuv standard.flow
    (by simpa only [standard.aNY] using lX)
    (M36.byJ g0 hA.le) (half_pos hnu)
  refine ⟨adu, delta, aqQ, hdelta, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh ivL comparison hh s hs hst
    v hv iJ x hx
  have fO := aVy F z5 S hS t hT hn i J U e initial eta jh ivL
    comparison hh s hs hst x hx
  have dbJ : s ∈ Icc 0 theta := ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  have hclosed : x ∈ {y | g0.metric.edist 0 y ≤ ENNReal.ofReal A} := by
    rw [← z5]
    exact (show F.n5.metric.edist 0 x < ENNReal.ofReal A from hx).le
  cases z5
  cases hS
  have kJ := htime s dbJ v hv iJ x hclosed
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add fO kJ.le).trans (by linarith))
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.Proofs.je
section fXu
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xvT {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200) (hu : u ∈ Icc (-1) 0)
    (lZ : acF epsilon u (oP g N.coordinate))
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v : Qa ℝ (Fin 3)) :
    (97 / 100 : ℝ) * ‖v‖ ^ 2 ≤
      g.c7 (N.coordinate ∘ lN.ak1 q)
        (lN.wP.symm (0, s)) v v := by
  let p := lN.wP.symm (0, s)
  let B := g.c7 (N.coordinate ∘ lN.ak1 q) p
  let C := lN.bJw u p
  have hp : lN.wP p = (0, s) :=
    lN.wP.apply_symm_apply (0, s)
  have hdom : (lN.wP p).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    simpa only [hp] using hs
  have bL1 : u < 1 := hu.2.trans_lt (by norm_num)
  have hB (i j : Fin 3) :
      |(B - C) (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ 4 * epsilon := by
    have hb := lZ.ewK he hu.1 bL1 (z := (q, s)) hs (Nat.zero_le _) ![i, j]
    dsimp only at hb
    rw [lN.aLa] at hb
    norm_num [abt] at hb
    have hC := lN.eUr u bL1 q p i j
    change C (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = _ at hC
    change |B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) -
      C (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ _
    rw [hC, N.gGv g q hdom, hp]
    exact hb.le
  have zL := lN.itS (B - C) (by positivity) hB v
  change |B v v - C v v| ≤ 3 * (4 * epsilon) * ‖v‖ ^ 2 at zL
  have oq := lN.gGu hu.2 s v
  have yJ : 3 * (4 * epsilon) * ‖v‖ ^ 2 ≤ (3 / 100 : ℝ) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  change (97 / 100 : ℝ) * ‖v‖ ^ 2 ≤ B v v
  have hlo := (abs_le.mp (zL.trans yJ)).1
  change ‖v‖ ^ 2 ≤ C v v at oq
  linarith
theorem xvU {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200) (hu : u ∈ Icc (-1) 0)
    (lZ : acF epsilon u (oP g N.coordinate))
    {y : cZ} (hy : y ∈ N.carrier) (w : Qc (𝓡 3) y) :
    |mvfderiv (𝓡 3) (fun z => (N.inverse z).2) y w| ≤
      (21 / 20 : ℝ) * g.cV y w := by
  obtain ⟨⟨q, s⟩, hs, rfl⟩ := N.baW.symm ▸ hy
  let p := lN.wP.symm (0, s)
  have hp : lN.wP p = (0, s) :=
    lN.wP.apply_symm_apply (0, s)
  have hdom : (lN.wP p).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    simpa only [hp] using hs.2
  have lC : lN.ak1 q p = (q, s) := by
    change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm
      (lN.wP p).1, (lN.wP p).2) = _
    rw [hp]
    apply Prod.ext
    · have h := (chartAt (Qa ℝ (Fin 2)) q).left_inv
        (mem_chart_source (Qa ℝ (Fin 2)) q)
      simpa only [lN.aLa] using h
    · rfl
  let f := N.coordinate ∘ lN.ak1 q
  let A := mfderiv (𝓡 3) (𝓡 3) f p
  obtain ⟨e, heA⟩ := N.fmu q hdom
  let v : Qa ℝ (Fin 3) := e.symm w
  have hv : A v = w := by
    change mfderiv (𝓡 3) (𝓡 3) f p (e.symm w) = w
    rw [← heA]
    exact e.apply_symm_apply w
  have d7 := xvT N g he cQ hu lZ q s hs.2 v
  change (97 / 100 : ℝ) * ‖v‖ ^ 2 ≤ g.inner (f p) (A v) (A v) at d7
  have hroot : (g.cV (f p) (A v)) ^ 2 = g.inner (f p) (A v) (A v) :=
    Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ (97 / 100 : ℝ) * ‖v‖ ^ 2).trans d7)
  have hnorm : ‖v‖ ≤ (21 / 20 : ℝ) * g.cV (f p) (A v) := by
    have hnonneg : 0 ≤ g.cV (f p) (A v) := Real.sqrt_nonneg _
    nlinarith [norm_nonneg v]
  have mJ : |(lN.wP v).2| ≤ ‖v‖ :=
    PiLp.norm_apply_le v (2 : Fin 3)
  have hdiff : mvfderiv (𝓡 3) (fun z => (N.inverse z).2) (f p) (A v) =
      (lN.wP v).2 := N.lSq q hdom v
  have hbound := (congrArg abs hdiff).trans_le (mJ.trans hnorm)
  rw [hv] at hbound
  change |mvfderiv (𝓡 3) (fun z => (N.inverse z).2)
    (N.coordinate (lN.ak1 q p)) w| ≤
      (21 / 20 : ℝ) * g.cV (N.coordinate (lN.ak1 q p)) w at hbound
  rw [lC] at hbound
  exact hbound
end fXu
theorem xvV
    {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200) (hu : u ∈ Icc (-1) 0)
    (lZ : acF epsilon u (oP g N.coordinate))
    (gamma : ℝ → cZ)
    (kN : Qe 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 1))
    (himage : MapsTo gamma (Icc (0 : ℝ) 1) N.carrier) :
    edist (N.inverse (gamma 0)).2 (N.inverse (gamma 1)).2 ≤
      ENNReal.ofReal (21 / 20 : ℝ) * g.pathELength gamma 0 1 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm (z : cZ) (v : Qc (𝓡 3) z) :
      ‖v‖ = g.cV z v := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hbound (z : cZ) (hz : z ∈ N.carrier) :
      ‖mvfderiv (𝓡 3) (fun y => (N.inverse y).2) z‖ₑ ≤ ENNReal.ofReal (21 / 20 : ℝ) := by
    apply ContinuousLinearMap.opENorm_le_bound
    intro v
    have hb := ENNReal.ofReal_le_ofReal
      (xvU N g he cQ hu lZ hz v)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 21 / 20)] at hb
    simpa only [← ofReal_norm, hnorm, Real.norm_eq_abs] using hb
  exact Poincare.eKT
    (M := cZ) (E := Qa ℝ (Fin 3)) (F := ℝ)
    (I := 𝓡 3) (f := fun y => (N.inverse y).2) (s := N.carrier)
    (K := Real.toNNReal (21 / 20 : ℝ))
    (fun z hz => (N.itZ hz).of_le (by simp))
    (fun z hz => by exact hbound z hz) kN himage
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xxd {g0 : k5}
    (P : bTO.{u} g0) {theta A : ℝ}
    (lX : theta < 1) (hA : 0 < A) :
    ∃ adu : ℝ, 0 < adu ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S P.agW.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart →
      0 < F.parameters.h t →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
      let R := (S.connection s).aF x
      let V := (F.parameters.h t) ^ 2 *
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (e.forward s hs (initial.chart x))
      0 < V ∧ R ≤ (101 / 100 : ℝ) * V ∧ V ≤ (101 / 100 : ℝ) * R := by
  obtain ⟨unique⟩ := P.eba
  obtain ⟨c, hc, apU⟩ := unique.clO
  obtain ⟨adu, aqQ, hbound⟩ :=
    PoincareMT.je.pHk P.agW
      lX hA (show 0 < c / 1000 by positivity)
  refine ⟨adu, aqQ, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh auU comparison hh s hs hst x hx
  have h := hbound F z5 S hS t hT hn i J U e initial eta jh auU comparison
    hh s hs hst x hx
  let R := (S.connection s).aF x
  let V := (F.parameters.h t) ^ 2 *
    (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
      (e.forward s hs (initial.chart x))
  have yJ : |V - R| ≤ c / 1000 := by
    simpa only [Prod.fst_sub, Real.norm_eq_abs] using (norm_fst_le _).trans h
  have hfloor : c ≤ R := by
    have ht := comparison.choose_spec.2.2.1 s hs
    cases z5
    cases hS
    have htime : s < 1 := by
      rw [← P.agW.aNY]
      exact ht.2
    have hden : 0 < 1 - s := sub_pos.mpr htime
    have oq : c ≤ c / (1 - s) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith only [mul_nonneg hc.le ht.1]
    exact oq.trans (apU s ht x)
  change 0 < V ∧ R ≤ (101 / 100 : ℝ) * V ∧ V ≤ (101 / 100 : ℝ) * R
  obtain ⟨hlo, hhi⟩ := abs_le.mp yJ
  refine ⟨by linarith only [hlo, hfloor, hc], ?_, ?_⟩ <;>
    linarith only [hlo, hhi, hfloor, hc]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
noncomputable def chK : E ≃L[ℝ] E :=
  lN.wP.trans
    (((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E2)
      (Units.mk0 (Real.sqrt 2)⁻¹ (by positivity))).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)).trans lN.wP.symm)
theorem lX0 (v : E) :
    lN.wP (chK v) =
      ((Real.sqrt 2)⁻¹ • (lN.wP v).1,
        (lN.wP v).2) := by
  simp [chK, ContinuousLinearEquiv.smulLeft]
theorem jS3 (i : Fin 3) :
    chK (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (if i = 2 then 1 else (Real.sqrt 2)⁻¹) •
        EuclideanSpace.basisFun (Fin 3) ℝ i := by
  apply lN.wP.injective
  rw [lX0, map_smul, lN.cTh]
  fin_cases i <;> simp [oK]
private theorem pIl : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
theorem pFc (s : ℝ) (v w : E) :
    (lN.ayN 0 (by norm_num)).inner
      (lN.wP.symm (0, s))
      (chK v) (chK w) = inner ℝ v w := by
  have hsplit : inner ℝ (lN.wP v).1
      (lN.wP w).1 +
        (lN.wP v).2 * (lN.wP w).2 =
      inner ℝ v w := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      lN.itP, lN.itQ,
      RCLike.inner_apply, conj_trivial]
    change w 0 * v 0 + w 1 * v 1 + v 2 * w 2 =
      w 0 * v 0 + w 1 * v 1 + w 2 * v 2
    ring
  change lN.bJw 0
    (lN.wP.symm (0, s)) (chK v) (chK w) = _
  rw [lN.dEJ,
    ContinuousLinearEquiv.apply_symm_apply, lX0,
    lX0]
  simp only [norm_zero, zero_pow (by omega : 2 ≠ 0), zero_add,
    real_inner_smul_left, real_inner_smul_right]
  norm_num
  calc
    _ = (2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹)) *
        inner ℝ (lN.wP v).1 (lN.wP w).1 +
        (lN.wP v).2 * (lN.wP w).2 := by ring
    _ = _ := by rw [pIl]; norm_num; exact hsplit
theorem xxq
    (D : aO (lN.ayN 0 (by norm_num)))
    (q : aZ) (s : ℝ) :
    D.e4 (lN.wP.symm (0, s))
      (chK (EuclideanSpace.basisFun (Fin 3) ℝ 0))
      (chK (EuclideanSpace.basisFun (Fin 3) ℝ 0)) = 1 / 2 ∧
    D.e4 (lN.wP.symm (0, s))
      (chK (EuclideanSpace.basisFun (Fin 3) ℝ 2))
      (chK (EuclideanSpace.basisFun (Fin 3) ℝ 2)) = 0 := by
  let p := lN.wP.symm ((0, s) : n6)
  have hang : D.e4 p (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1 := by
    convert lN.fmi 0 zero_lt_one D q s 0 0 using 1
    norm_num [oK, Matrix.cons_val_zero]
  have mJ : D.e4 p (EuclideanSpace.basisFun (Fin 3) ℝ 2)
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
    convert lN.fmi 0 zero_lt_one D q s 2 2 using 1
    norm_num [oK, Matrix.cons_val_two]
  constructor
  · rw [jS3]
    norm_num only [Fin.reduceEq, if_false]
    change (M13.a9V D p) ((Real.sqrt 2)⁻¹ • _) ((Real.sqrt 2)⁻¹ • _) = _
    simp only [map_smul, smul_eq_mul]
    change (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * D.e4 p _ _) = _
    rw [hang, mul_one, pIl]
  · rw [jS3]
    norm_num only [Fin.reduceEq, if_true, one_smul]
    exact mJ
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
theorem xvA
    (hC : kD.{u}) {F : kW.{u}}
    {C : l5.{u}} {origin a b : ℝ} (hab : a < b)
    (e : rJ F C origin 1 (Icc a b) univ)
    (G : bY 3 C.carrier (Icc (origin + a) (origin + b)))
    (d7 : ∀ (s : ℝ) (hs : s ∈ Icc a b) (x : C.carrier)
      (v w : Qc (𝓡 3) x),
      e.abL s hs x v w = (G.metric (origin + s / 1)).inner x v w)
    (t0 : Icc (origin + a) (origin + b)) (N : d9 (G.metric t0.val))
    (aeS : N.connection = G.connection t0.val)
    (acR : origin + a < t0.val - ((G.connection t0.val).aF N.center)⁻¹)
    (htop : t0.val < origin + b)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => (G.connection t0.val).aF N.center *
        oP
          (G.metric (t0.val + u / (G.connection t0.val).aF N.center))
          N.cO z v w)) :
    ∀ᶠ p : Icc (origin + a) (origin + b) × C.carrier in 𝓝 (t0, N.center),
      ∃ S : bfY F p.1.val N.epsilon,
        ∃ ht : p.1.val - origin ∈ Icc a b,
          HEq S.b9.center (e.forward (p.1.val - origin) ht p.2) := by
  have hab' : origin + a < origin + b := by linarith only [hab]
  obtain ⟨_lambda, _hlambda, iJ⟩ := xvB
    hC hab' G t0 N aeS acR htop acg
  filter_upwards [iJ] with p hp
  obtain ⟨N', hepsilon, hcenter, jTF, _hcarrier, _hsubset,
    _hcoordinate, aiA⟩ := hp.2.2
  have jg : N'.scale⁻¹ ^ 2 = (G.connection p.1.val).aF p.2 := by
    rw [iuQ, jTF, hcenter]
  have avE : ∀ u ∈ Ioc (-1 : ℝ) 0,
      p.1.val + u / (N'.scale⁻¹ ^ 2) ∈ Icc (origin + a) (origin + b) := by
    intro u hu
    rw [jg]
    exact hp.2.1 u (Ioc_subset_Icc_self hu)
  have cej : aiP N'.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => N'.scale⁻¹ ^ 2 *
        oP (G.metric (p.1.val + u / (N'.scale⁻¹ ^ 2)))
          N'.cO z v w) := by
    rw [hepsilon, jg]
    exact aiA
  obtain ⟨S, ht, w8⟩ := xvC e G d7
    N' jTF avE cej
  refine ⟨{
    b9 := S.b9
    aaX := S.aaX.trans hepsilon
    a9U := S.a9U
    cylinder := S.cylinder
    dpx := S.dpx
    aj0 := hepsilon ▸ S.aj0 }, ht, ?_⟩
  exact w8.trans (heq_of_eq (congrArg (e.forward (p.1.val - origin) ht) hcenter))
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xwv
    {F : kW.{u}} {T epsilon l H : ℝ}
    (N : bfY F T epsilon)
    (hl : l < T - (N.b9.scale⁻¹ ^ 2)⁻¹) (hH : T < H)
    (hJ : Ico l H ⊆ F.vO) :
    (∃ d b : ℝ, d < -(N.b9.scale⁻¹ ^ 2)⁻¹ ∧ 0 < b ∧
      l ≤ T + d ∧ T + b < H ∧
      ∃ E : rJ F (F.slice T) T 1 (Icc d b) N.b9.carrier,
        (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
          (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc d b), ∀ x ∈ N.b9.carrier,
            HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x)
              (N.cylinder.forward s hs x)) ∧
        ∀ hs x, x ∈ N.b9.carrier → HEq (E.forward 0 hs x) x) ∨
    (∃ E : rJ F (F.slice T) T 1
        (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) N.b9.carrier,
      (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
        (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
        ∀ x ∈ N.b9.carrier,
          HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) ∧
      (∀ hs x, x ∈ N.b9.carrier → HEq (E.forward 0 hs x) x) ∧
      ∃ hT : T + (-(N.b9.scale⁻¹ ^ 2)⁻¹) / 1 ∈ F.lG,
        ∀ [Nonempty (F.slice (T + (-(N.b9.scale⁻¹ ^ 2)⁻¹) / 1)).carrier],
          ∃ i : Fin (F.event (T + (-(N.b9.scale⁻¹ ^ 2)⁻¹) / 1) hT).w6,
            (E.forward (-(N.b9.scale⁻¹ ^ 2)⁻¹)
                ⟨le_rfl, (neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le)⟩ ''
                N.b9.carrier ∩
              ((F.event (T + (-(N.b9.scale⁻¹ ^ 2)⁻¹) / 1) hT).caps i).carrier).Nonempty) := by
  let e := lXM N
  have ha : -(N.b9.scale⁻¹ ^ 2)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr N.cylinder.iO)
  have hz : (0 : ℝ) ∈ Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0 := ⟨ha, le_rfl⟩
  have hne : N.b9.carrier.Nonempty :=
    ⟨N.b9.center, N.b9.abQ N.b9.aay⟩
  have bId (J : Set ℝ)
      (E : rJ F (F.slice T) T 1 J N.b9.carrier)
      (hE : ∀ s (hs : s ∈ Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0)
        (hs' : s ∈ J), ∀ x ∈ N.b9.carrier, E.forward s hs' x = e.forward s hs x) :
      (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0) (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ J),
        ∀ x ∈ N.b9.carrier,
          HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) ∧
      ∀ hs x, x ∈ N.b9.carrier → HEq (E.forward 0 hs x) x := by
    constructor
    · intro s hs hs' x hx
      exact (heq_of_eq (hE _ (gHH N hs) hs' x hx)).trans
        (xww N s hs _ x)
    · intro hs x hx
      exact (heq_of_eq (hE 0 hz hs x hx)).trans (xwx N hz x hx)
  rcases xwy e ha N.b9.rO hne
      (by simpa only [sub_eq_add_neg] using hl) hH hJ with adr | hcap
  · obtain ⟨d, b, hd, hb, hld, hbH, E, hE⟩ := adr
    exact Or.inl ⟨d, b, hd, hb, hld, hbH, E, bId _ E hE⟩
  · obtain ⟨E, hE, hcap⟩ := hcap
    obtain ⟨cJT, xwz⟩ := bId _ E hE
    exact Or.inr ⟨E, cJT, xwz, hcap⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem lVK
    (P : alX.{u}) (PA : ecb.{u})
    (C : ℝ) (hC : 1 ≤ C) : Nonempty (aG5.{u} C) := by
  obtain ⟨d, hd, hd1, delta, hdelta, ddr⟩ := xmk P PA C hC
  let L := 4 * (C + 1)
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hK : 0 < 13 * L := by positivity
  obtain ⟨A, hA, ao4⟩ := xmy P.m04 PA
    (d / 2) (13 * L) (half_pos hd) (by linarith) hK
  refine ⟨{
    duration := d
    cRJ := hd
    lVL := hd1
    bo6 := max 6 (Real.exp 4)
    fWU := (by norm_num : (1 : ℝ) ≤ 6).trans (le_max_left _ _)
    constant := A
    an2 := hA
    delta := delta
    avI := hdelta
    estimate := ?_
  }⟩
  intro g₀ K F oq bsQ _hparameter _hepsilon t Q x hxQ ap3
    htime ab5 ae8 aix N hx
  have hQ6 : 6 ≤ Q := (le_max_left _ _).trans ap3
  have dES : Real.exp 4 ≤ Q := (le_max_right _ _).trans ap3
  have hQ : 0 < Q := by linarith
  let : LocallyConnectedSpace (F.slice t).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (F.slice t).carrier
  have hopen : IsOpen N.carrier := by rw [N.arX]; exact isOpen_connectedComponent
  let U : TopologicalSpace.Opens (F.slice t).carrier := ⟨N.carrier, hopen⟩
  let : CompactSpace U := isCompact_iff_compactSpace.mp N.compact
  have xmA : ∀ T ∈ Icc (t - d / Q) t, T ∈ F.lG →
      F.parameters.delta T ≤ delta F.n5 F.aj5 := by
    intro T hT hS
    rw [oq, bsQ]
    exact aix T hT hS
  obtain ⟨e, he, hscalar⟩ := ddr F t Q x hxQ hQ6 dES htime ab5 ae8
    xmA N hx U rfl
  obtain ⟨G, acn, d7⟩ := xmB P hd hQ dES hL
    U ⟨x, hx⟩ e he (fun s hs y => (hscalar s hs y).le) ab5
  let z : U := ⟨x, hx⟩
  have hbounds := ao4 U G acn z
  have hsmooth : Qe (𝓡 3) (𝓡 3) ∞
      (Subtype.val : U → (F.slice t).carrier) univ := contMDiff_subtype_val.contMDiffOn
  have oR := gFJ
    (G.connection (d / 2)) (F.connection t) hQ isOpen_univ hsmooth
    (fun y _hy => d7 y) (x := z) (mem_univ z)
  have ay2 := (G.connection (d / 2)).fU7
    (F.connection t) hQ isOpen_univ hsmooth
    (fun y _hy => d7 y) (x := z) (mem_univ z)
  have xmC : aje (F.metric t) (F.connection t) x /
      Q ^ (3 / 2 : ℝ) ≤ A := oR.symm.trans_le hbounds.1
  have pED : |((F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x) / Q ^ 2| ≤ A := by
    rw [← ay2]
    exact hbounds.2
  rw [abs_div, abs_of_pos (pow_pos hQ 2)] at pED
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hxQ] using hQ
  · rw [hxQ]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hQ _)).1 xmC
  · rw [hxQ]
    exact (div_le_iff₀ (pow_pos hQ 2)).1 pED
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W)
theorem xlD {s a : ℝ}
    (hs : s ∈ H.generalized.interval) (agR : 0 < s) (has : a < s) :
    ∃ u ∈ H.generalized.interval, a < u ∧ u < s ∧ u ∉ F.lG := by
  have hmax : max 0 a < s := max_lt agR has
  obtain ⟨u, hu, hnot⟩ := ((Ioo_infinite hmax).sdiff W.eTg).nonempty
  have huW : u ∈ W.interval := W.aJd.out W.zero_mem (H.aPg ▸ hs)
    ⟨(le_max_left 0 a).trans hu.1.le, hu.2.le⟩
  refine ⟨u, H.aPg.symm ▸ huW, (le_max_right 0 a).trans_lt hu.1, hu.2, ?_⟩
  intro aAm
  exact hnot ⟨aAm, huW⟩
theorem xlE {epsilon C t : ℝ} (htpos : 0 < t)
    (x : (H.generalized.slice t).carrier)
    (ae8 : ∀ s ∈ W.interval, s < t → s ∉ F.lG →
      ∀ y : (F.slice s).carrier,
        4 * H.generalized.scalar ⟨t, x⟩ ≤ (F.connection s).aF y →
          ajR F s y epsilon C) :
    c0I H.generalized epsilon C t x := by
  intro s hs hst a has
  have aKe := jSO H hs
  have xlF : ∃ u ∈ H.generalized.interval,
      a < u ∧ u ≤ s ∧ u < t ∧ u ∉ F.lG := by
    by_cases hz : s = 0
    · subst s
      exact ⟨0, hs, has, le_rfl, htpos, F.cAv⟩
    · have agR : 0 < s := lt_of_le_of_ne aKe (Ne.symm hz)
      obtain ⟨u, hu, hau, hus, l7⟩ := xlD H hs agR has
      exact ⟨u, hu, hau, hus.le, hus.trans_le hst, l7⟩
  obtain ⟨u, hu, hau, hus, hut, l7⟩ := xlF
  refine ⟨u, hu, hau, hus, ?_⟩
  intro y hy
  apply xlr H hu l7 y
  apply ae8 u (H.aPg ▸ hu) hut l7
  simpa only [uO.scalar, H.aBH u hu] using hy
theorem lVv
    (S : afB.{u}) (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (aIk : epsilon ≤ S.aiz.bwf)
    (C : ℝ) (hC : 0 < C) (A : ℝ) (hA : 0 ≤ A) :
    ∃ D₀ D : ℝ, 0 < D₀ ∧ 0 < D ∧
      ∀ (F : kW.{u}) (W : al9 F)
        (H : apc W),
      (∀ s ∈ W.interval, aUJ (F.connection s) s) →
      ∀ t, t ∈ H.generalized.interval → 0 < t →
      ∀ x : (H.generalized.slice t).carrier, D₀ ≤ H.generalized.scalar ⟨t, x⟩ →
      (∀ s ∈ W.interval, s < t → s ∉ F.lG →
        ∀ y : (F.slice s).carrier,
          4 * H.generalized.scalar ⟨t, x⟩ ≤ (F.connection s).aF y →
            ajR F s y epsilon C) →
      esL H.generalized A D t x := by
  obtain ⟨D₀, D, hD₀, hD, hbound⟩ :=
    S.aiz.pEh epsilon hepsilon aIk C hC A hA
  refine ⟨D₀, D, hD₀, hD, ?_⟩
  intro F W H aLl t ht htpos x hx ae8
  exact hbound H.generalized
    (pEi H aLl).weak t ht x hx
    (xlE H htpos x ae8)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qd (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qf (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} (L : akC.{u} J) :
    T3Space L.carrier.carrier := L.carrier.t3Space
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qg L.carrier.carrier := L.connectedSpace
theorem xM0 (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {B0 : ℝ}
    (yP : ∀ x : L.carrier.carrier,
      (L.flow.connection 0).iQ x ≤ B0)
    {X : Set L.carrier.carrier} (hX : Qj X) :
    ∃ DX : ℝ, 1 ≤ DX ∧ ∀ t ∈ acV H,
      ∀ x ∈ X, ∀ y ∈ X, ((L.flow.metric t).edist x y).toReal ≤ DX := by
  let g := L.flow.metric 0
  obtain ⟨b, hb⟩ := (hX.image (g.aSv L.base)).bddAbove
  let DX := max 1 (2 * max b 0 + 80 * H.toReal * Real.sqrt (max 1 (3 * B0)))
  refine ⟨DX, le_max_left _ _, ?_⟩
  intro t ht x hx y hy
  have hx0 : (g.edist L.base x).toReal ≤ max b 0 :=
    (hb ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hy0 : (g.edist L.base y).toReal ≤ max b 0 :=
    (hb ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hcomm : g.edist x L.base = g.edist L.base x := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : L.carrier.carrier → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_comm
  have hxy := g.toReal_edist_triangle x L.base y
  rw [hcomm] at hxy
  have hdist := (pNV h04 hH hfinite L yP t ht x y).2
  apply hdist.trans
  apply le_trans _ (le_max_right _ _)
  change (g.edist x y).toReal + _ ≤ _
  linarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
private theorem xMT {F : kW.{u}} {s t : ℝ}
    {x : (F.slice s).carrier} {y : (F.slice t).carrier} (hst : s = t) (hxy : HEq x y) :
    (F.connection s).aF x = (F.connection t).aF y := by
  cases hst
  cases hxy
  rfl
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C)
  (p : afC S.constants)
  {F : kW.{u}} (O : adG F)
  (awR : F.n5 = S.setup.n5)
  (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
  {base Q T r : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
  (hT : 0 ≤ T) (aN1 : 64 * (T + 1) ≤ Q)
  (aAE : B.bo6 ≤ Q) (aCi : r⁻¹ ^ 2 ≤ Q)
  (awX : ai7 F)
  (auz : apl F (abg O ∩ Iio base) r)
  (aGp : ∀ u ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
    F.parameters.delta u ≤ B.delta S.setup.n5 S.constants)
include awR aPY hC hBase hT aN1 aAE aCi awX auz aGp
theorem pNP
    (P : aqZ.{u})
    {Z : l5.{u}} {U : Set Z.carrier} {shift a L : ℝ}
    (e : rJ F Z (base + shift / Q) Q (Icc a 0) U)
    (hshift : shift ≤ 0) (ha : a ≤ 0) (adr : -T ≤ shift + a)
    {x : Z.carrier} (hx : x ∈ U) (hL : 1 ≤ L)
    (bGm : (F.connection ((base + shift / Q) + 0 / Q)).aF
      (e.forward 0 ⟨ha, le_rfl⟩ x) ≤ L * Q)
    (bCI : 64 * aTJ S B * L * (-a) ≤ 1) :
    ∀ s (hs : s ∈ Icc a 0),
      (F.connection ((base + shift / Q) + s / Q)).aF
        (e.forward s hs x) ≤ 4 * L * Q := by
  have hQ := e.iO
  have alq : 0 < L := zero_lt_one.trans_le hL
  have hLQ : 0 < L * Q := mul_pos alq hQ
  have hmem : MapsTo (fun z : ℝ => Q * z) (Icc (a / Q) 0) (Icc a 0) := by
    intro z hz
    constructor
    · simpa only [mul_comm] using (div_le_iff₀ hQ).mp hz.1
    · exact mul_nonpos_of_nonneg_of_nonpos hQ.le hz.2
  have hmono : StrictMonoOn (fun z : ℝ => Q * z) (Icc (a / Q) 0) := by
    intro z _ w _ hzw
    exact mul_lt_mul_of_pos_left hzw hQ
  have lB (z : ℝ) (_hz : z ∈ Icc (a / Q) 0) :
      (base + shift / Q) + z / 1 = (base + shift / Q) + (Q * z) / Q := by
    rw [div_one, mul_div_cancel_left₀ z hQ.ne']
  let f : rJ F Z (base + shift / Q) 1 (Icc (a / Q) 0) U :=
    Proofs.je.bm9 e (by norm_num) ordConnected_Icc
      (fun z => Q * z) hmem hmono lB
  have yA (z : ℝ) (hz : z ∈ Icc (a / Q) 0) :
      aUQ f x z = aUQ e x (Q * z) := by
    rw [byR f x z hz, byR e x (Q * z) (hmem hz)]
    exact xMT (lB z hz)
      (Proofs.je.bo7 e
        (by norm_num) ordConnected_Icc (fun z => Q * z) hmem hmono lB z hz x)
  let rho := (Real.sqrt (L * Q))⁻¹
  have jD : 0 < rho := inv_pos.mpr (Real.sqrt_pos.mpr hLQ)
  have dqJ : rho⁻¹ ^ 2 = L * Q := by
    dsimp only [rho]
    rw [inv_inv, Real.sq_sqrt hLQ.le]
  have hzero : (0 : ℝ) ∈ Icc (a / Q) 0 :=
    ⟨div_nonpos_of_nonpos_of_nonneg ha hQ.le, le_rfl⟩
  have hstart : aUQ f x 0 ≤ 2 * rho⁻¹ ^ 2 := by
    rw [yA 0 hzero, mul_zero, byR e x 0 ⟨ha, le_rfl⟩, dqJ]
    exact bGm.trans (by linarith only [hLQ])
  have apU : ∀ z ∈ Ioo (a / Q) 0,
      (base + shift / Q) + z / 1 ∉ F.lG →
      rho⁻¹ ^ 2 ≤ aUQ f x z →
        |cvb f x z| ≤ aTJ S B * aUQ f x z ^ 2 := by
    intro z hz _hnot tW
    have hzI := Ioo_subset_Icc_self hz
    have b1n : Q ≤ (F.connection ((base + shift / Q) + z / 1)).aF
        (f.forward z hzI x) := by
      rw [dqJ, byR f x z hzI] at tW
      exact (by nlinarith only [hL, hQ] : Q ≤ L * Q).trans tW
    have htime : (base + shift / Q) + z / 1 ∈ Ico (base - T / Q) base := by
      have hleft := div_le_div_of_nonneg_right adr hQ.le
      rw [neg_div, add_div] at hleft
      have hright := div_nonpos_of_nonpos_of_nonneg hshift hQ.le
      simp only [mem_Ico, div_one]
      constructor <;> linarith only [hleft, hright, hz.1, hz.2]
    have h := iwN S B p O awR aPY hC
      hBase hT aN1 aAE aCi awX auz aGp htime
      (f.forward z hzI x) b1n
    classical
    simpa only [aUQ, cvb, dif_pos hzI] using h.2.2
  have tO : 64 * aTJ S B * rho⁻¹ ^ 2 * (-(a / Q)) ≤ 1 := by
    rw [dqJ]
    have heq : 64 * aTJ S B * (L * Q) * (-(a / Q)) =
        64 * aTJ S B * L * (-a) := by field_simp [hQ.ne']
    rw [heq]
    exact bCI
  have hbound := gH2 P awX f hx hzero.1
    (dqy S B) jD hstart apU tO
  intro s hs
  have hs' : s / Q ∈ Icc (a / Q) 0 :=
    ⟨div_le_div_of_nonneg_right hs.1 hQ.le, div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le⟩
  have h := hbound (s / Q) hs'
  have hcancel : Q * (s / Q) = s := by field_simp
  rw [yA (s / Q) hs', hcancel, byR e x s hs, dqJ] at h
  simpa only [mul_assoc] using h
theorem xMU
    (P : aBn.{u})
    {Z : l5.{u}} {U : Set Z.carrier} {shift a L eta : ℝ}
    (e : rJ F Z (base + shift / Q) Q (Icc a 0) U)
    (hshift : shift ≤ 0) (ha : a ≤ 0) (adr : -T ≤ shift + a)
    {x : Z.carrier} (hx : x ∈ U) (hL : 1 ≤ L)
    (bGm : (F.connection ((base + shift / Q) + 0 / Q)).aF
      (e.forward 0 ⟨ha, le_rfl⟩ x) ≤ L * Q)
    (bCI : 64 * aTJ S B * L * (-a) ≤ 1)
    (jh : 0 < eta) (bT5 : bP8 (4 * L) eta ≤ Q) :
    ∀ s (hs : s ∈ Icc a 0),
      |(F.connection ((base + shift / Q) + s / Q)).iQ
        (e.forward s hs x)| ≤ (13 * max (4 * L) 1) * Q ∧
      (F.connection ((base + shift / Q) + s / Q)).agn
        (e.forward s hs x) ≤ eta * Q := by
  have hscalar := pNP S B p O awR aPY hC
    hBase hT aN1 aAE aCi awX auz aGp
    ⟨P.m04, P.m13.a4h⟩ e hshift ha adr hx hL bGm bCI
  intro s hs
  apply gHW P
    (awX _ (e.afN (mem_image_of_mem _ hs))) (by linarith only [hL])
    jh bT5 (mem_univ _)
  exact hscalar s hs
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xxK (P : alX.{u})
    (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    (H : ℝ) (oW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H) :
    ∃ d k : ℝ, 0 < d ∧ 0 < k ∧ d ≤ (Real.sqrt H)⁻¹ ∧
      ∀ (F : kW.{u}) (O : adG F),
        apF p F O →
        ∀ T ∈ abg O ∩ cu7 p,
          ∀ (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier],
            ∀ i : Fin (F.event T hT).w6, ∀ z ∈ ((F.event T hT).caps i).carrier,
              ¬ auT F T z →
              (F.connection T).aF z ≤ H →
              ENNReal.ofReal (k * d ^ 3) ≤ m7 (F.metric T)
                ((F.metric T).ball z d) := by
  let L := 2 * p.setup.epsilon *
    (p.setup.n5.s9.radius + 5) + 1
  have hL : 0 < L := by
    have he := p.setup.epsilon_pos
    have hA : 0 < p.setup.n5.s9.radius + 5 := by
      linarith [p.setup.n5.s9.radius_pos]
    dsimp only [L]
    positivity
  let k0 := min (gHP S.setup.C) (wI.cCp / 512)
  have hk0 : 0 < k0 := lt_min (pIv _)
    (div_pos wI.ivD (by norm_num))
  obtain ⟨d, k, hd, hk, hds, aeF⟩ :=
    xxP P S p compatible H L k0 oW hk0
  refine ⟨d, k, hd, hk, hds, ?_⟩
  intro F O old T ht hT _ i z hz mo nW
  let E := F.event T hT
  let c := E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center)
  let : CompactSpace (F.slice T).carrier :=
    isCompact_univ_iff.mp (F.aLV T (O.adn ht.1))
  obtain ⟨gamma, hzero, hone, _, kN, oM⟩ :=
    xxQ (F.metric T) z c hL (xxR old hT i hz)
  obtain ⟨delta, hd1, hcomp, hdelta, hbound, djF, hstart⟩ :=
    xxS (F.metric T) (F.connection T) gamma kN
      (H := H) (L := L) hL.le (by simpa only [hzero] using nW) oM
  have fXF : ¬ auT F T (delta 0) :=
    jTS mo (by simpa only [hzero] using hcomp)
  have hH : 0 < H :=
    (pow_pos (inv_pos.mpr (p.r_pos (Fin.last p.i))) 2).trans_le oW
  have z9 : ENNReal.ofReal (k0 * d ^ 3) ≤ m7 (F.metric T)
      ((F.metric T).ball (delta 0) d) := by
    rcases hstart with mD | j6
    · have hC : F.parameters.C = S.setup.C := by rw [old.C_eq, compatible.ayk]
      have tW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤
          (F.connection T).aF (delta 0) := by rwa [mD]
      have c2S : ajR F T (delta 0)
          F.parameters.epsilon F.parameters.C := by
        rw [hC]
        exact iwc S p compatible old ht (delta 0) tW
      have cll : p.r (Fin.last p.i) ≤ 1 / 200 :=
        (p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _))
      have hs : 0 < (Real.sqrt H)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hH)
      have yQ : ((Real.sqrt H)⁻¹)⁻¹ ≤ d⁻¹ := (inv_le_inv₀ hs hd).mpr hds
      have aoK := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) yQ 2
      rw [inv_inv, Real.sq_sqrt hH.le] at aoK
      have af3 : (F.connection T).aF (delta 0) ≤ 9 * d⁻¹ ^ 2 := by
        rw [mD]
        nlinarith [sq_nonneg d⁻¹]
      have aqD := xxT P c2S fXF (p.r_pos _) cll
        tW (old.amQ T ht.1 (O.adn ht.1)) hd af3
      rw [hC] at aqD
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hd.le 3))).trans aqD
    · have hcenter : delta 0 = c := j6.trans hone
      have xxU := pIo E (F.connection T) i
      have hscalar : (E.vP i).b9.scale⁻¹ ^ 2 ≤ H := by
        have h := hbound 0 ⟨le_rfl, zero_le_one⟩
        rw [hcenter] at h
        change (F.connection T).aF
          (E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center)) ≤ H at h
        rwa [xxU] at h
      have hh := (E.vP i).b9.iO
      have hroot := Real.sqrt_pos.mpr hH
      have yQ : (E.vP i).b9.scale⁻¹ ≤ Real.sqrt H := by
        have hi := inv_pos.mpr hh
        nlinarith [Real.sq_sqrt hH.le]
      have jg : (Real.sqrt H)⁻¹ ≤ (E.vP i).b9.scale := by
        have h := (inv_le_inv₀ hroot (inv_pos.mpr hh)).mpr yQ
        simpa only [inv_inv] using h
      have aqD := pIp E i hd (hds.trans jg)
      rw [hcenter]
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hd.le 3))).trans aqD
  have h := aeF F O old T ht delta hdelta fXF hbound djF z9
  simpa only [hd1, hzero] using h
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
variable {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric 3 M}
theorem xnY (D : aO g)
    (hD : D.adt) (hc : mC g) (p : M)
    {delta Q : ℝ} (hdelta : 0 < delta) (hQ : 0 < Q) (hp : D.aF p = Q)
    (awQ : ∀ y, g.inner y (D.gradient D.aF y)
      (D.gradient D.aF y) ≤ (delta / 320) * Q ^ 3)
    (m5 : ∀ y (v : Qc (𝓡 3) y),
      delta * D.aF y * g.inner y v v ≤ D.e4 y v v) :
    ∀ x : M, Q / 2 ≤ D.aF x := by
  let A := Real.sqrt ((delta / 320) * Q ^ 3)
  let rho := Real.sqrt (80 / (delta * Q))
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have jD : 0 < rho := Real.sqrt_pos.mpr (by positivity)
  have c7T : A ^ 2 = (delta / 320) * Q ^ 3 := Real.sq_sqrt (by positivity)
  have ePk : rho ^ 2 = 80 / (delta * Q) := Real.sq_sqrt (by positivity)
  have ad7 : A * rho = Q / 2 := by
    apply (sq_eq_sq₀ (mul_nonneg hA.le jD.le) (by positivity)).mp
    rw [mul_pow, c7T, ePk]
    field_simp [hdelta.ne', hQ.ne']
    ring
  have zO (y : M) : |Q - D.aF y| ≤ A * (g.edist p y).toReal := by
    have h := xnM D hD.atH
      hA (fun z => by rw [c7T]; exact awQ z) p y
    rwa [hp] at h
  have hlocal (y : M) (hy : (g.edist p y).toReal ≤ rho) : Q / 2 ≤ D.aF y := by
    have h := (zO y).trans (mul_le_mul_of_nonneg_left hy hA.le)
    rw [ad7] at h
    have hle := le_abs_self (Q - D.aF y)
    linarith only [h, hle]
  have hball (x : M) : (g.edist p x).toReal < rho := by
    by_contra hx
    obtain ⟨y, hy⟩ := xnm g hc p x jD (le_of_not_gt hx)
    have lV1 := xnp g D hc p y (k := delta * Q / 2) (by
      intro z hz v
      have hzR := hlocal z (hz.trans_eq hy)
      have hv : 0 ≤ g.inner z v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (g.pos z v hv).le
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzR hdelta.le) hv
      have jG := m5 z v
      nlinarith only [h, jG])
    rw [hy, ePk] at lV1
    have hid : delta * Q / 2 * (80 / (delta * Q)) = 40 := by
      field_simp [hdelta.ne', hQ.ne']
      ring
    rw [hid] at lV1
    norm_num at lV1
  exact fun x => hlocal x (hball x).le
theorem xnS
    [CompactSpace M] [SecondCountableTopology M]
    (hC : kD.{u}) {T : ℝ} (hT : 0 < T)
    (F : bY 3 M (Ico 0 T))
    (hpos : ∀ x : M, ∀ v w : Qc (𝓡 3) x,
      aO.afl (F.metric 0) x v w →
        0 < (F.connection 0).oH x v w) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Ico 0 T, ∀ p : M,
      B ≤ (F.connection t).aF p →
      (∀ y, (F.connection t).aF y ≤ (F.connection t).aF p) →
      ∀ x, (F.connection t).aF p / 2 ≤ (F.connection t).aF x := by
  obtain ⟨delta, hdelta, _, ab5⟩ := lVX hC hT F hpos
  let eta := delta / 640
  have jh : 0 < eta := by dsimp only [eta]; positivity
  obtain ⟨K, _, awQ⟩ := xnr hC hT F hpos jh
  obtain ⟨r, hr, jG⟩ := jSV hT F hpos
  let B := max 1 (K / eta)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro t ht p hp hmax x
  let D := F.connection t
  let Q := D.aF p
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hp
  have hQ : 0 < Q := (by norm_num : (0 : ℝ) < 1).trans_le hQ1
  have hKQ : K ≤ Q * eta := (div_le_iff₀ jh).mp ((le_max_right _ _).trans hp)
  have xnZ : Q ≤ Q ^ 3 := by nlinarith only [hQ1, sq_nonneg (Q - 1)]
  have pEV : K ≤ eta * Q ^ 3 := by
    have h := mul_le_mul_of_nonneg_left xnZ jh.le
    nlinarith only [hKQ, h]
  apply xnY D
    (hC.acO 3 M (F.metric t) D) (F.metric t).lO4 p hdelta hQ rfl
  · intro y
    have hRy : 0 ≤ D.aF y := (hr.trans_le (jG t ht y)).le
    have bav : D.aF y ^ 3 ≤ Q ^ 3 := by gcongr; exact hmax y
    have h := awQ t ht y
    have hmul := mul_le_mul_of_nonneg_left bav jh.le
    change _ ≤ (delta / 320) * Q ^ 3
    dsimp only [eta] at h hmul pEV
    nlinarith only [h, hmul, pEV]
  · intro y v
    exact xnK D y (ab5 t ht y) v
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
noncomputable def gIr (g0 : k5) : ℝ :=
  (wI.cCp / 512) / (6 * (g0.s9.radius + 5) + 3) ^ 3
theorem xKk (g0 : k5) : 0 < gIr g0 := by
  unfold gIr
  apply div_pos (div_pos wI.ivD (by norm_num))
  apply pow_pos
  linarith [g0.s9.radius_pos]
variable {g0 : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem xKn [CompactSpace (slice T).carrier]
    (E : amG g0 K P slice metric T) (D : aO (metric T))
    (i : Fin E.w6) (q z : (slice T).carrier) {r H s : ℝ}
    (hr : 0 < r) (hH : 0 < H) (aed : H * r ^ 2 ≤ 1)
    (hz : z ∈ (E.caps i).carrier) (lZ : (metric T).edist q z < ENNReal.ofReal r)
    (hscalar : ∀ y ∈ (metric T).ball q (2 * r), D.aF y ≤ H)
    (m5 : ∀ y ∈ connectedComponent q, ∀ v : Qc (𝓡 3) y, 0 ≤ D.e4 y v v)
    (hs : 0 < s) (hsr : s ≤ r) :
    ENNReal.ofReal (gIr g0 * s ^ 3) ≤
      m7 (metric T) ((metric T).ball q s) := by
  let d := g0.s9.radius + 5
  let B := 4 * d + 2
  let L := 6 * d + 3
  let h := (E.vP i).b9.scale
  let c := E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center)
  have hd : 0 < d := by dsimp only [d]; linarith [g0.s9.radius_pos]
  have hB : 0 < B := by dsimp only [B]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hh : 0 < h := (E.vP i).b9.iO
  have ju : r / B ≤ h := xKH E D i q z hr hH aed hz lZ hscalar
  have hrBh : r ≤ B * h := by simpa only [mul_comm] using (div_le_iff₀ hB).mp ju
  have xKI : r ≤ L * h := by dsimp only [B, L] at *; nlinarith
  have hdist : (metric T).edist q c ≤ ENNReal.ofReal (r + 2 * h * d) := by
    apply (M36.cuN (metric T) q z c).trans
    have kS : (metric T).edist z c ≤ ENNReal.ofReal (2 * h * d) :=
      lX6 E i hz
    simpa only [ENNReal.ofReal_add hr.le (by positivity : 0 ≤ 2 * h * d)] using
      add_le_add                              lZ.le kS
  have hball : (metric T).ball c h ⊆ (metric T).ball q (L * h) := by
    intro y hy
    have hsum := ENNReal.add_lt_add_left
      (a := ENNReal.ofReal (r + 2 * h * d)) ENNReal.ofReal_ne_top hy
    have j4 : r + 2 * h * d + h ≤ L * h := by dsimp only [B, L] at *; nlinarith
    calc
      (metric T).edist q y ≤ (metric T).edist q c + (metric T).edist c y :=
        M36.cuN (metric T) q c y
      _ ≤ ENNReal.ofReal (r + 2 * h * d) + (metric T).edist c y :=
        add_le_add hdist le_rfl
      _ < ENNReal.ofReal (r + 2 * h * d) + ENNReal.ofReal h := hsum
      _ = ENNReal.ofReal (r + 2 * h * d + h) :=
        (ENNReal.ofReal_add (by positivity) hh.le).symm
      _ ≤ ENNReal.ofReal (L * h) := ENNReal.ofReal_le_ofReal j4
  have z9 : ENNReal.ofReal (gIr g0 * (L * h) ^ 3) ≤
      m7 (metric T) ((metric T).ball q (L * h)) := by
    have aqD := (pIp E i hh le_rfl).trans (measure_mono hball)
    have hvalue : gIr g0 * (L * h) ^ 3 =
        (wI.cCp / 512) * h ^ 3 := by
      change ((wI.cCp / 512) / L ^ 3) * (L * h) ^ 3 = _
      field_simp [hL.ne']
    rwa [hvalue]
  exact pME (metric T) D q (mul_pos hL hh) hs (hsr.trans xKI)
    isClosed_closure.isCompact
    (fun y hy v => m5 y (wI.ecu (metric T) q (L * h) hy) v)
    z9
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xLB (g0 : k5)
    {bhH aZH : ℝ} (htip : 0 < bhH) (hmax : 0 < aZH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (O : adG F) (t : ℝ) (hT : t ∈ F.lG)
        (_hn : Nonempty (F.slice t).carrier) (i : Fin (F.event t hT).w6)
        (A eta theta : ℝ),
        2 * bhH + aZH ≤ A → 0 < eta → eta ≤ 1 / 2 →
        0 < theta → t < O.H →
        bJn F O t hT i A eta theta →
          ∀ z ∈ (F.metric t).ball ((F.event t hT).caps i).tip (bhH * F.parameters.h t),
            ∀ r : ℝ, 0 < r → r ≤ aZH * F.parameters.h t →
              ENNReal.ofReal (k * r ^ 3) ≤
                m7 (F.metric t) ((F.metric t).ball z r) := by
  obtain ⟨k, hk, ahL⟩ := xLD g0 htip hmax
  refine ⟨k, hk, ?_⟩
  intro F z5 O t hT hn i A eta theta hA jh a5R lX htH aSc
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  rcases aSc with ⟨e, initial, comparison, aro⟩ |
    ⟨aKV, fhI, _, _, e, initial, comparison, aro, _⟩
  · have hzero : (0 : ℝ) ∈ Ico 0 (bXI t O.H (F.parameters.h t) theta) :=
      ⟨le_rfl, lKO htH hh lX⟩
    exact ahL F z5 O.anT t hT hn i A eta hA jh a5R _ e
      initial comparison hzero (aro hzero)
  · have hzero : (0 : ℝ) ∈ Ico 0 ((aKV - t) / (F.parameters.h t) ^ 2) :=
      ⟨le_rfl, div_pos (sub_pos.mpr fhI) (sq_pos_of_pos hh)⟩
    exact ahL F z5 O.anT t hT hn i A eta hA jh a5R _ e
      initial comparison hzero (aro hzero)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.je
open Proofs.wI Proofs.M12
theorem fYb.iw8
    {F : kW.{u}} {T : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO}
    {x : (F.slice T).carrier} {r : ℝ} {H : cJ5 T hT hTF x r}
    {rho a budget : ℝ} {ha : 0 < a}
    (Q : fYb H rho a ha) (j5 : aaM.{u} 3)
    (jD : 0 < rho) (ap3 : budget < rho ^ 2 / (16 * Real.sqrt a))
    {tau : ℝ} {y : H.e9.geometry.toacL.Point}
    (p : zH H.e9.geometry.toacL T 0 tau
      ((H.e9.geometry.ag2 T).identification H.center).val y)
    (aed : (∫ t in 0..tau, Real.sqrt t * bwk p t) ≤ budget) :
    ∀ s ∈ Icc 0 tau, s ≤ a →
      afA H.e9.geometry.toacL.wC (p.curve s) ≤
        9 * rho⁻¹ ^ 2 := by
  let : CompactSpace (F.slice T).carrier :=
    isCompact_univ_iff.mp (F.aLV T hTF)
  let G := H.e9.geometry
  let b := Real.sqrt (min tau a)
  have hmin : 0 < min tau a := lt_min p.ad4 ha
  have hb : 0 < b := Real.sqrt_pos.mpr hmin
  have a8a : b ≤ Real.sqrt tau := Real.sqrt_le_sqrt (min_le_left _ _)
  have hba : b ≤ Real.sqrt a := Real.sqrt_le_sqrt (min_le_right _ _)
  have lB : ∀ s ∈ Icc 0 b,
      G.realization.e9.rW (p.curve (s ^ 2)) ∈
        (ap5 T 1 Q.cylinder.iO
          (cJ6 a ha)).domain := by
    intro s hs
    have aek : s ^ 2 ≤ min tau a := by
      have hsq : b ^ 2 = min tau a := Real.sq_sqrt hmin.le
      nlinarith [hs.1, hs.2]
    rw [Q.dUQ]
    change G.toacL.e9.rW (p.curve (s ^ 2)) ∈ Icc (T - a) T
    rw [p.ay6 (s ^ 2) ⟨sq_nonneg s, aek.trans (min_le_left _ _)⟩]
    constructor <;> nlinarith [aek.trans (min_le_right tau a), sq_nonneg s]
  have hzero : (0 : ℝ) ∈ (cJ6 a ha).domain := ⟨by linarith, le_rfl⟩
  let z : (G.realization.oZ.interval
      (ap5 T 1 Q.cylinder.iO (cJ6 a ha))).Point ×
        Q.source :=
    ((bCH T 1 Q.cylinder.iO (cJ6 a ha)).symm
      ⟨0, hzero⟩, ⟨x, Q.aCc⟩)
  have hbase : p.curve 0 = ato G.realization Q.cylinder z := by
    rw [dUR, Q.based, p.aTy]
  have mo : (∫ t in 0..tau, Real.sqrt t * bwk p t) <
      rho ^ 2 / (16 * b) := by
    apply (aed.trans_lt ap3).trans_le
    exact div_le_div_of_nonneg_left (sq_nonneg rho) (mul_pos (by norm_num) hb)
      (mul_le_mul_of_nonneg_left hba (by norm_num))
  have w7 := pLJ G j5 Q.cylinder Q.afN
    (F.metric T) jD (by simpa only [one_mul] using Q.exo)
    x Q.source_eq p hb a8a lB z hbase rfl mo
  intro s hs hsa
  have fYc : Real.sqrt s ∈ Icc 0 b :=
    ⟨Real.sqrt_nonneg s, Real.sqrt_le_sqrt (le_min hs.2 hsa)⟩
  have hcap := w7 fYc
  change p.curve (Real.sqrt s ^ 2) ∈ range (ato G.realization Q.cylinder) at hcap
  rw [Real.sq_sqrt hs.1] at hcap
  obtain ⟨w, hw⟩ := hcap
  rw [← hw]
  exact Q.iw9 w
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem xJP
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p) :
    ∃ A : ℝ, 1 ≤ A ∧ S.setup.C ≤ A ∧
      ∀ (nO cutoff : ℝ) (F : kW.{u}) (O : adG F),
        wI.a4C p nO cutoff F O →
        ∀ (C : l5.{u}) (origin scale : ℝ) (I J : Set ℝ)
          (U : TopologicalSpace.Opens C.carrier),
          Qj (U : Set C.carrier) → IsConnected (U : Set C.carrier) →
          ∀ (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I),
            origin + s / scale ∈ abg O →
            ∀ (G : bY 3 U J) (t L : ℝ),
              origin + s / scale ≤ t → Icc (origin + s / scale) t ⊆ J →
              (∀ y : U, ∀ v w : Qc (𝓡 3) y,
                (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                    (G.metric (origin + s / scale)).inner y v w) →
              (∀ y : U, (G.connection (origin + s / scale)).aF y =
                (F.connection (origin + s / scale)).aF (e.forward s hs y.val)) →
              (∀ y : U, 0 ≤ (G.connection (origin + s / scale)).aF y) →
              ∀ q z : U, S.setup.C * (G.connection t).aF q ≤ L →
                nO⁻¹ ^ 2 ≤ L →
                L < (G.connection (origin + s / scale)).aF z →
                bhI (G.metric (origin + s / scale))
                  (G.connection (origin + s / scale)) z A := by
  obtain ⟨A, hA, hCA, oq⟩ := je.l01.{u} S.setup.C
  let PS : cnA.{u} := {
    acO := fun M _ _ _ => P.m04.acO 3 M
    azp := fun M _ _ _ => P.m04.azp 3 M
    ay4 := fun M _ _ _ => P.m04.ay4 3 M }
  refine ⟨A, hA, hCA, ?_⟩
  intro nO cutoff F O inputs C origin scale I J U hcompact hconnected e s hs htime
    G t L hst hJ d7 yA aKe q z yP oW tW
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  have himage := je.dUF e U.isOpen hcompact hconnected s hs z.property
  have xO (y : U) : e.forward s hs y.val ∈ connectedComponent (e.forward s hs z.val) := by
    rw [← himage]
    exact mem_image_of_mem _ y.property
  obtain ⟨y, hy, o8⟩ := je.pMF PS G F q z
    (fun y : U => e.forward s hs y.val) xO yA hst hJ S.setup.eca
    aKe yP tW
  have hscalar : nO⁻¹ ^ 2 ≤
      (F.connection (origin + s / scale)).aF (e.forward s hs z.val) := by
    rw [← yA]
    exact oW.trans tW.le
  have ae8 := inputs.canonical (origin + s / scale) htime
    (O.adn htime) (e.forward s hs z.val) hscalar
  have hC : F.parameters.C = S.setup.C := by
    rw [inputs.old.C_eq, compatible.ayk]
  rw [hC] at ae8
  have aVy := oq F _ y (e.forward s hs z.val) hy o8 ae8
  exact aKp.pET U e s hs
    (G.metric (origin + s / scale)) (G.connection (origin + s / scale))
    (P.m04.acO 3 _ (F.metric (origin + s / scale))
      (F.connection (origin + s / scale))) d7 aVy
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem pM6
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p) :
    ∃ A alpha B : ℝ, 1 ≤ A ∧ 0 < alpha ∧ alpha < 1 / 2 ∧ 1 ≤ B ∧
      ∀ (F : kW.{u}) (O : adG F),
        apF p F O →
        ∀ (b T : ℝ), b < T → T - b ≤ (p.r (Fin.last p.i)) ^ 2 / (32 * A) →
          T ≤ wO p.i → Icc b T ⊆ abg O →
          ∀ (U : TopologicalSpace.Opens (F.slice T).carrier),
            Qj (U : Set (F.slice T).carrier) →
            IsConnected (U : Set (F.slice T).carrier) →
            ∀ (e : rJ F (F.slice T) T 1 (Icc (b - T) 0) U)
              (G : bY 3 U (Icc b T)),
              (∀ s (hs : s ∈ Icc (b - T) 0) (y : U) (v w : Qc (𝓡 3) y),
                (F.metric (T + s / 1)).inner (e.forward s hs y.val)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                    (G.metric (T + s / 1)).inner y v w) →
              (∀ s (hs : s ∈ Icc (b - T) 0) (y : U),
                (G.connection (T + s / 1)).aF y =
                  (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
              (∀ t ∈ Icc b T, ∀ y : U, ∀ v w : Qc (𝓡 3) y,
                0 ≤ (G.connection t).jW y v w v w) →
              ∀ x : U, ∃ (v : ℝ) (q : U),
                v ∈ Icc (alpha * (T - b)) ((T - b) / 2) ∧
                (∀ z ∈ closure ((G.metric b).ball q (Real.sqrt (alpha * (T - b)) / (4 * A))),
                  (G.connection b).aF z ≤ 4 * B / (T - b)) ∧
                (∀ z ∈ closure ((G.metric b).ball q (Real.sqrt (alpha * (T - b)) / (4 * A))),
                  ∀ s ∈ Icc b (b + v), (G.connection s).aF z ≤ 8 * B / (T - b)) ∧
                (∀ y ∈ (G.metric (b + v / 2)).ball q
                    ((Real.sqrt (alpha * (T - b)) / (4 * A)) / 2),
                  aat G T x y (T - b - v / 2) ≤ 2) ∧
                3 * (T - b) / 4 ≤ T - b - v / 2 ∧ T - b - v / 2 < T - b := by
  obtain ⟨A, hA, _hCA, aVy⟩ := pM7 P S p compatible
  let rho := p.r (Fin.last p.i)
  have jD : 0 < rho := p.r_pos _
  let C := S.setup.C
  have hC : 1 ≤ C := S.setup.eca
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have agt : 0 < A := zero_lt_one.trans_le hA
  let c := 1 / (64 * A * C)
  let alpha := Real.exp (-5 / c) / 2
  let B := max 1 (C * c / alpha)
  have hc : 0 < c := by dsimp only [c]; positivity
  have aal : 0 < alpha := by dsimp only [alpha]; positivity
  have l1n : alpha < 1 / 2 := by
    have hexp : Real.exp (-5 / c) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc)
    dsimp only [alpha]
    linarith only [hexp]
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨A, alpha, B, hA, aal, l1n, hB, ?_⟩
  intro F O old b T hbT aRM b2t auN U hcompact hconnected e G metric scalar hsec x
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : Qg U := isConnected_iff_connectedSpace.mp hconnected
  let d := T - b
  let sigma := d / 2
  let a := alpha * d
  let eta := a / 2
  have hd : 0 < d := sub_pos.mpr hbT
  have oO : 0 < sigma := half_pos hd
  have ha : 0 < a := mul_pos aal hd
  have jh : 0 < eta := half_pos ha
  have c2P : eta < a := half_lt_self ha
  have hae : a = sigma * Real.exp (-5 / c) := by dsimp only [a, alpha, sigma]; ring
  have aKe : ∀ s ∈ Icc b T, ∀ y : U, 0 ≤ (G.connection s).aF y :=
    fun s hs y => M04.ffU (G.connection s) y (hsec s hs y)
  obtain ⟨hL, path, hstart, hmin, afT, v, hv, fnF, _hvBound, _hred⟩ :=
    je.l1o P.ordinary hbT hc oO le_rfl hae jh c2P G aKe x
  let q := path.curve (d - v)
  have alA : 0 < v := ha.trans_le hv.1
  have hvd : v ≤ d / 2 := hv.2
  have cbM : v ≤ rho ^ 2 / (64 * A) := by
    have kF := div_le_div_of_nonneg_right aRM (by norm_num : (0 : ℝ) ≤ 2)
    have hid : rho ^ 2 / (32 * A) / 2 = rho ^ 2 / (64 * A) := by ring
    rw [hid] at kF
    exact hvd.trans kF
  let L := max (rho⁻¹ ^ 2) (C * c / v)
  obtain ⟨alq, aed⟩ := je.l1p agt hCpos jD alA
    (show c ≤ 1 / (64 * A * C) from le_rfl) cbM
  have ddh : d ≤ rho ^ 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 32 * A)).mp aRM
    have hcoeff : 1 ≤ 32 * A := by linarith only [hA]
    exact (by nlinarith only [hcoeff, hd] : d ≤ d * (32 * A)).trans hmul
  have jg : rho⁻¹ ^ 2 ≤ 1 / d := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hd ddh
  have hquot : C * c / v ≤ B / d := by
    calc
      C * c / v ≤ C * c / a := div_le_div_of_nonneg_left (by positivity) ha hv.1
      _ = (C * c / alpha) / d := by dsimp only [a]; ring
      _ ≤ B / d := div_le_div_of_nonneg_right (le_max_right _ _) hd.le
  have dFi : L ≤ B / d := max_le
    (jg.trans (div_le_div_of_nonneg_right hB hd.le)) hquot
  have hbv : b + v ∈ Icc b T := ⟨by linarith only [alA],
    by dsimp only [d] at hvd; linarith only [hvd, hbT]⟩
  have yP := je.l1q (rho := rho) hC alA
    (aKe _ hbv q) fnF
  have aBW : Icc b (b + v) ⊆ Icc b T := Icc_subset_Icc le_rfl hbv.2
  let PS : cnA.{u} := {
    acO := fun M _ _ _ => P.m04.acO 3 M
    azp := fun M _ _ _ => P.m04.azp 3 M
    ay4 := fun M _ _ _ => P.m04.ay4 3 M }
  have tW (s : ℝ) (hs : s ∈ Icc b (b + v)) (z : U)
      (hz : L < (G.connection s).aF z) :
      bhI (G.metric s) (G.connection s) z A := by
    have hp : s - T ∈ Icc (b - T) 0 := by
      have hsI := aBW hs
      constructor <;> linarith only [hsI.1, hsI.2]
    have lB : T + (s - T) / 1 = s := by simp
    have hJ : Icc (T + (s - T) / 1) (b + v) ⊆ Icc b T := by
      rw [lB]
      exact Icc_subset_Icc hs.1 hbv.2
    have cva : s < wO p.i := by
      have hmid : b + v < T := by dsimp only [d] at hvd; linarith only [hvd, hbT]
      exact (hs.2.trans_lt hmid).trans_le b2t
    have aFd : s ∈ abg O ∩ cu7 p :=
      ⟨auN (aBW hs), (auN (aBW hs)).1, cva⟩
    have h := aVy F O old (F.slice T) T 1 (Icc (b - T) 0) (Icc b T)
      U hcompact hconnected e (s - T) hp (by simpa only [lB] using aFd)
      G (b + v) L (by simpa only [lB] using hs.2) hJ
      (metric (s - T) hp) (scalar (s - T) hp)
      ((congrArg (fun t => ∀ y : U, 0 ≤ (G.connection t).aF y)
        lB).mpr (aKe s (aBW hs)))
      q z yP.2 (le_max_left _ _)
      ((congrArg (fun t => L < (G.connection t).aF z) lB).mpr hz)
    exact (congrArg (fun t => bhI
      (G.metric t) (G.connection t) z A) lB).mp h
  have bMD := je.l1r PS G q hbv.1 aBW
    agt.le alq yP.1
    (fun s hs hz => (tW s (Ioo_subset_Icc_self hs) q hz).2.2)
    (by simpa only [add_sub_cancel_left] using
      aed.trans (by norm_num : (1 : ℝ) / 64 ≤ 1 / 4))
  have a2H := je.l1s hA (le_rfl (a := (1 : ℝ)))
    alq ha hv.1 aed
  have dqO := je.l1t (G.metric b)
    (G.connection b) agt alq q a2H.2
    (by linarith only [bMD b ⟨le_rfl, hbv.1⟩, alq])
    (fun z hz => (tW b ⟨le_rfl, hbv.1⟩ z (by linarith only [hz, alq])).2.1)
  have dqP := je.l1u PS G q alA.le aBW agt.le
    alq dqO (fun z _hz s hs hz =>
      (tW s (Ioo_subset_Icc_self hs) z (by linarith only [hz, alq])).2.2) aed
  have dqQ : T - d = b := by dsimp only [d]; ring
  have ko : Icc (T - d) T ⊆ Icc b T := by rw [dqQ]
  have cb4 := je.l1v P.m04 hd jh
    (c2P.trans_le hv.1) hvd hA (le_rfl (a := (1 : ℝ))) alq ha hv.1
    ko hL x path hstart hmin afT aKe
    (by simpa only [dqQ] using fun s hs => hsec s (aBW hs))
    (by simpa only [dqQ] using fun z hz s hs => (dqP z hz s hs).le) aed
  refine ⟨v, q, hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ closure ((G.metric b).ball q (Real.sqrt a / (4 * A * 1))) := by
      simpa only [mul_one] using hz
    calc
      (G.connection b).aF z ≤ 4 * L := dqO z hz'
      _ ≤ 4 * (B / d) := mul_le_mul_of_nonneg_left dFi (by norm_num)
      _ = 4 * B / (T - b) := by dsimp only [d]; ring
  · intro z hz s hs
    have hz' : z ∈ closure ((G.metric b).ball q (Real.sqrt a / (4 * A * 1))) := by
      simpa only [mul_one] using hz
    calc
      (G.connection s).aF z ≤ 8 * L := (dqP z hz' s hs).le
      _ ≤ 8 * (B / d) := mul_le_mul_of_nonneg_left dFi (by norm_num)
      _ = 8 * B / (T - b) := by dsimp only [d]; ring
  · simpa only [dqQ, mul_one] using cb4
  · change 3 * d / 4 ≤ d - v / 2
    linarith only [hvd]
  · change d - v / 2 < d
    linarith only [alA]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xpL
    {ι : Type*} [Finite ι] [Nonempty ι]
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qd E (M k)]
    [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
    [∀ k, Qi (M k)] [∀ k, Qm (M k)]
    {X : Type v} [Qb X] [Qd E X]
    [Qf (𝓡 3) ∞ X] [T2Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (h : RiemannianMetric 3 X) (D : aO h)
    (psi : ∀ k, Qh (𝓡 3) (𝓡 3) (M k) X ∞)
    (c : ι → Qh (𝓡 3) (𝓡 3) X E ∞)
    (K : ι → Set E) (hK : ∀ i, Qj (K i))
    (aWm : ∀ i, K i ⊆ (c i).target)
    (hsource : ∀ i, ∀ᶠ k in atTop, K i ⊆ ((psi k).trans (c i)).target)
    (nQ : ∀ i j, TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j ((ac3 (g k) (Q k) (hQ k)).c7
        ((psi k).trans (c i)).symm))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop (K i))
    {epsilon C H J : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (hC : 0 < C) (hH : 0 < H) :
    ∀ᶠ k in atTop, ∀ N : nJ (g k), N.epsilon = epsilon →
      N.aan ≤ C → ∀ x ∈ N.core,
      H ≤ (asA (g k) N.connection (Q k) (hQ k)).aF x →
      (asA (g k) N.connection (Q k) (hQ k)).aF x ≤ J →
      N.carrier ⊆ (psi k).source →
      (∀ z ∈ N.carrier, ∃ i, psi k z ∈ (c i).source ∧ c i (psi k z) ∈ K i) →
      ∃ W : d9 h,
        W.epsilon = 2 * epsilon ∧ W.center = psi k N.j9.center ∧
        W.connection = D ∧
        D.aF (psi k x) ≤ (4 * max 1 C) * D.aF W.center ∧
        W.carrier = psi k '' N.j9.region (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ ∧
        W.cO = psi k ∘ N.j9.cO := by
  let gQ := fun k => ac3 (g k) (Q k) (hQ k)
  have ach := pE5
    gQ h D psi c K hK aWm hsource nQ hepsilon cQ
      (div_pos hH hC) (H := C * J)
  have yJ : 0 < H / (4 * max 1 C) :=
    div_pos hH (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)))
  have hscalar := pFC
    gQ h D psi c K hK aWm hsource (fun i j _ => nQ i j) yJ
  filter_upwards [ach, hscalar] with k ecf b2h N hN hNC x hx hlo hhi blh hcover
  let DQ := asA (g k) N.connection (Q k) (hQ k)
  let NQ := N.j9.rescale (Q k) (hQ k)
  have hDQ : NQ.connection = DQ := by
    change asA (g k) N.j9.connection (Q k) (hQ k) = _
    rw [N.baK]
  have hxN := N.ebs hx
  have ivf : N.j9.center ∈ N.carrier :=
    N.aoh (N.j9.abQ N.j9.aay)
  obtain ⟨jDS, xp7, xp8, acM⟩ :=
    xox N (hQ k) hNC hx hlo hhi
  have xp9 : NQ.epsilon = epsilon := N.afa.trans hN
  have xqa : H / C ≤ NQ.connection.aF NQ.center := by
    rw [hDQ]
    exact xp7
  have xqb : NQ.connection.aF NQ.center ≤ C * J := by
    rw [hDQ]
    exact xp8
  obtain ⟨W, dET, bkS, dEU, fgK, fW8⟩ :=
    ecf NQ xp9 xqa xqb
      (N.aoh.trans blh) (fun z hz => hcover z (N.aoh hz))
  have hratio := xow jDS acM hlo
    (b2h DQ x (blh hxN) (hcover x hxN)).le
    (b2h DQ N.j9.center (blh ivf) (hcover _ ivf)).le
  refine ⟨W, dET, bkS, dEU, ?_, fgK, fW8⟩
  rw [bkS]
  exact hratio.2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xoB
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) (theta : aZ)
    (D0 : aO (lN.ayN 0 (by norm_num))) :
    ∃ (g1 : RiemannianMetric 3 E) (_D1 : aO g1) (U : Set E),
      IsOpen U ∧ (0 : E) ∈ U ∧ U ⊆ aL0 N 0 ∧
      (∀ x ∈ U, g1.jd x =
        (aZW N).c7 (aku N theta 0) x) ∧
      let H : r6 3 E 2 := fun y v =>
        g1.inner y (v 0) (v 1) - (lN.ayN 0 (by norm_num)).inner y (v 0) (v 1)
      let g0 := lN.ayN 0 (by norm_num)
      g0.acp H 0 ≤ N.epsilon ∧
        g0.acp (D0.j7 H) 0 ≤ N.epsilon ∧
        g0.acp (D0.j7 (D0.j7 H)) 0 ≤
          N.epsilon := by
  have hs : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  obtain ⟨g1, D1, U, hU, h0, hdomain, hcoeff⟩ :=
    lLv N theta 0 (bmU N hs)
  have baO (x : E) (hx : x ∈ U) (i j : Fin 3) :
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh (fun z v w => byE N z v w)
        (chartAt (EuclideanSpace ℝ (Fin 2)) theta) (lN.wP x) i j := by
    have hh := congrArg (fun B => B (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j))
      ((hcoeff x hx).trans (evk N theta 0 (hdomain hx)))
    rw [amj, bMn] at hh
    simp only [RiemannianMetric.jd, aqK,
      show ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) = 0 from rfl, add_zero] at hh
    convert! hh using 1
  have hx : lN.wP.symm ((0, 0) : n6) ∈ U := by
    simpa only [show ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) = 0 from rfl,
      map_zero] using h0
  have hbound := pFN N.epsilon_pos
    N.aiJ.le (fun z v w => byE N z v w) N.aj0.close
    g1 D0 theta hU baO 0 hs hx
  refine ⟨g1, D1, U, hU, h0, hdomain, hcoeff, ?_⟩
  simpa only [show ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) = 0 from rfl,
    map_zero] using hbound
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pFg
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qd E (M k)]
    [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
    [∀ k, Qi (M k)] [∀ k, Qm (M k)]
    {X : Type v} [Qb X] [Qd E X]
    [Qf (𝓡 3) ∞ X] [T2Space X] [T3Space X] [Qg X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (h : RiemannianMetric 3 X) (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (bjv : (⋃ k, U k) = univ)
    (phi : ∀ k, Qh (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qh (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qj K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j ((ac3 (g k) (Q k) (hQ k)).c7
        (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X) (bIW : 0 < D.aF x)
    (ahJ : ∀ R : ℝ, 0 < R → ∃ j, ∀ᶠ k in atTop,
      (ac3 (g k) (Q k) (hQ k)).ball (phi k x) R ⊆ phi k '' U j)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ k in atTop, ∀ Dk : aO (g k),
      ∀ N : aBD (g k) Dk C, phi k x ∈ N.carrier →
        Qj (univ : Set X) := by
  have hH := half_pos bIW
  obtain ⟨j, hj⟩ := ahJ (C * (D.aF x / 2) ^ (-1 / 2 : ℝ))
    (mul_pos hC (Real.rpow_pos_of_pos hH _))
  have hscalar := gHl
    (fun k => ac3 (g k) (Q k) (hQ k)) h D
    U hU hmono bjv phi hsource c aJM nQ x hH
  filter_upwards [hj, hscalar, eventually_ge_atTop j] with k ddt b2h hjk Dk N hx
  have hlo : D.aF x / 2 ≤
      (asA (g k) Dk (Q k) (hQ k)).aF (phi k x) := by
    have he := (abs_lt.mp (b2h (asA (g k) Dk (Q k) (hQ k)))).1
    linarith
  have bJy := xoI N (hQ k) hH hx hlo
  have hc : N.carrier ⊆ (phi k).target := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := ddt (bJy hy)
    apply (phi k).map_source
    rw [hsource k]
    exact hmono hjk hz
  exact pFa (phi k)
    N.arX N.compact hc
theorem pFh
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qd E (M k)]
    [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
    [∀ k, Qi (M k)] [∀ k, Qm (M k)]
    {X : Type v} [Qb X] [Qd E X]
    [Qf (𝓡 3) ∞ X] [T2Space X] [T3Space X] [Qg X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (h : RiemannianMetric 3 X) (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (bjv : (⋃ k, U k) = univ)
    (phi : ∀ k, Qh (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qh (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qj K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j ((ac3 (g k) (Q k) (hQ k)).c7
        (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X) (bIW : 0 < D.aF x)
    (ahJ : ∀ R : ℝ, 0 < R → ∃ j, ∀ᶠ k in atTop,
      (ac3 (g k) (Q k) (hQ k)).ball (phi k x) R ⊆ phi k '' U j)
    {epsilon : ℝ} (cQ : epsilon ≤ 1 / 200) :
    ∀ᶠ k in atTop, ∀ _Dk : aO (g k),
      ∀ N : amn (g k) epsilon, phi k x ∈ N.carrier →
        Qj (univ : Set X) := by
  have hH := half_pos bIW
  obtain ⟨j, hj⟩ := ahJ
    (Real.sqrt (144 / (D.aF x / 2)) * Real.sqrt 15 + 1) (by positivity)
  have hscalar := gHl
    (fun k => ac3 (g k) (Q k) (hQ k)) h D
    U hU hmono bjv phi hsource c aJM nQ x hH
  filter_upwards [hj, hscalar, eventually_ge_atTop j] with k ddt b2h hjk Dk N hx
  have hlo : D.aF x / 2 ≤
      (asA (g k) Dk (Q k) (hQ k)).aF (phi k x) := by
    have he := (abs_lt.mp (b2h (asA (g k) Dk (Q k) (hQ k)))).1
    linarith
  have bJy := xoJ Dk N cQ (hQ k) hH hx hlo
  have hc : N.carrier ⊆ (phi k).target := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := ddt (bJy hy)
    apply (phi k).map_source
    rw [hsource k]
    exact hmono hjk hz
  exact pFa (phi k)
    N.arX N.compact hc
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped ENNReal
universe u
namespace PoincareMT.M51
open auj
namespace bq9
variable {S : afB.{u}}
  {N : aKm S} {C : a0R S N}
  {n : ℕ} {F : kW.{u}} (X : bq9 S N C n F)
theorem wDT (H13 : avd.{u} 3) :
    m7 (X.extension.extended.metric 0) univ =
      m7 (F.metric 0) univ := by
  simpa only [preimage_univ] using
    ((X.extension.ctA H13 0 F.zero_mem).gDc univ).symm
theorem wDU (H13 : avd.{u} 3) :
    ea4 X.extension.extended X.observation where
  amQ := fun t ht => X.amQ t (X.observation.adn ht)
  eTe := fun T hT _ => X.b15.admissible.eTe T hT
  eTf := fun T hT _ => X.b15.admissible.eTf T hT
  fT3 := fun T hT _ => X.b15.admissible.fT3 T hT
  jNx := X.extension.extended.dpI
  lKq := X.extension.extended.fUg
  gEx := X.extension.extended.jM2 H13
end bq9
theorem wDV
    (S : afB.{u})
    (N : aKm S) (C : a0R S N)
    (n : ℕ) (F : kW.{u})
    (H13 : avd.{u} 3)
    (d : ℝ) (hd : (schedule S N C).Delta 0 ≤ d)
    (count : ∀ (B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
      0 < B → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
      ∃ bound : ℕ, ∀ (G : kW.{u}) (O : adG G),
        G.n5 = S.setup.n5 → G.aj5 = S.constants →
        O.H ≤ B → ea4 G O →
        m7 (G.metric 0) univ ≤ V₀ →
        (∀ t ∈ G.lG ∩ abg O,
          G.parameters.delta t ≤ d ∧ hMin ≤ G.parameters.h t) →
        ∀ A : Finset ℝ,
          (↑A : Set ℝ) ⊆ G.lG ∩ abg O → A.card ≤ bound)
    (delta : ℝ → ℝ)
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t)
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (schedule S N C).Delta j) :
    ∃ bound : ℕ, ∀ X : bq9 S N C n F, ∀ A : Finset ℝ,
      (↑A : Set ℝ) ⊆ X.extension.extended.lG ∩
        abg X.observation → A.card ≤ bound := by
  let B := wO ((aFf S N C n).i + 1)
  have hB : 0 < B := by dsimp [B, wO]; positivity
  obtain ⟨bound, hbound⟩ := count B (m7 (F.metric 0) univ)
    (F.parameters.h B) hB (jNp F) (F.parameters.h_pos B hB.le)
  refine ⟨bound, ?_⟩
  intro X
  apply hbound X.extension.extended X.observation
    (by simpa only [ipG] using X.b15.alW)
    X.b15.aZ0 X.evY (X.wDU H13)
    (X.wDT H13).le
  intro t ht
  have ht0 : 0 ≤ t := ht.2.1
  obtain ⟨j, hj⟩ := lKd ht0
  refine ⟨?_, ?_⟩
  · rw [X.eTk hdelta t ht0]
    exact (j8 j t hj ht0).trans (((schedule S N C).dpB (Nat.zero_le j)).trans hd)
  · have nW := X.extension.extended.parameters.jMW ht0 hB.le
      (ht.2.2.le.trans X.evY)
    simpa only [X.extension.a1T] using nW
end PoincareMT.M51
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.amG
variable {g₀ : k5} {K : agd}
    {P : aEX} {slice a0T : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier}
    {bXH : ∀ t, RiemannianMetric 3 (a0T t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T)
    (φ : ∀ t : Set.Ico E.kQ T,
      Diffeomorph (𝓡 3) (𝓡 3) (slice t.1).carrier (a0T t.1).carrier ∞)
    (ψ : Diffeomorph (𝓡 3) (𝓡 3) (slice T).carrier (a0T T).carrier ∞)
    (hφ : ∀ (t : Set.Ico E.kQ T) (x : (slice t.1).carrier) v w,
      (bXH t.1).inner (φ t x)
        (mfderiv (𝓡 3) (𝓡 3) (φ t) x v)
        (mfderiv (𝓡 3) (𝓡 3) (φ t) x w) =
        (metric t.1).inner x v w)
    (hψ : ∀ (x : (slice T).carrier) v w,
      (bXH T).inner (ψ x)
        (mfderiv (𝓡 3) (𝓡 3) ψ x v)
        (mfderiv (𝓡 3) (𝓡 3) ψ x w) =
        (metric T).inner x v w)
    (D : bTN.ipQ E
      (φ ⟨E.kQ, ⟨le_rfl, E.ag9⟩⟩))
local notation "E'" => E.transport φ ψ hφ hψ D
local notation "p" => φ (Subtype.mk E.kQ (And.intro le_rfl E.ag9))
@[simp] theorem ae79 : (E').kQ = E.kQ := rfl
@[simp] theorem ae8a : (E').terminal = E.terminal := rfl
@[simp] theorem ae8b : (E').ani = E.ani := rfl
@[simp] theorem ae8c :
    (E').aZZ = E.aZZ := rfl
@[simp] theorem ae8d : (E').w6 = E.w6 := rfl
@[simp] theorem ae8e : (E').vP = E.vP := rfl
@[simp] theorem ae8f : (E').ah7 = E.ah7 := rfl
@[simp] theorem ae8g :
    (E').aRp = E.aRp := rfl
@[simp] theorem ae8h :
    (E').aiO = E.aiO.a5z (p).symm := rfl
@[simp] theorem ae8i (t : Set.Ico E.kQ T)
    (x : (a0T E.kQ).carrier) :
    (E').abr t x = φ t (E.abr t ((p).symm x)) := rfl
@[simp] theorem ae8j (x : (a0T E.kQ).carrier) :
    (E').aaA.map x = E.aaA.map ((p).symm x) := rfl
@[simp] theorem ae8k (x : E.terminal.carrier) :
    (E').aaA.inverse x = p (E.aaA.inverse x) := rfl
@[simp] theorem ae8l (x : (a0T E.kQ).carrier) :
    (E').abT.map x = ψ (E.abT.map ((p).symm x)) := rfl
@[simp] theorem ae8m (x : (a0T T).carrier) :
    (E').abT.inverse x = p (E.abT.inverse (ψ.symm x)) := rfl
@[simp] theorem ae8n (i : Fin E.w6)
    (x : (E.ah7 i).output.carrier) :
    (E').atJ i x = ψ (E.atJ i x) := rfl
theorem wEo :
    (E').aaA.map '' (E').acu =
      E.aaA.map '' E.acu :=
  bTN.jNz E p E.acu
theorem wEp : eTn E E' where
  jNd := rfl
  jNe := HEq.rfl
  jNf := HEq.rfl
  jNg := rfl
  jNh := HEq.rfl
  jNi := heq_of_eq (E.wEo φ ψ hφ hψ D)
theorem wC1 (hE : Nonempty (chc E)) :
    Nonempty (chc E') :=
  (E.wEp φ ψ hφ hψ D).fkY rfl hE
end PoincareMT.amG
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped ENNReal
universe u
namespace PoincareMT.M51
open auj
theorem wCc
    {S : afB.{u}}
    {N : aKm S}
    {C : a0R S N}
    {delta : ℝ → ℝ} {F : kW.{u}} {H : ℝ}
    (P : dpE (auj.schedule S N C) delta F H)
    (hdelta : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j)
    (tail : dD4 F) (n : ℕ)
    (hlo : wO (n + 1) ≤ H)
    (hhi : H ≤ wO (n + 2)) :
    ∃ X : bq9 S N C n F,
      X.extension = aC8.refl F ∧ X.observation.H = H := by
  let O : adG F := P.observation
  have hprefix : apF (aFf S N C n) F O := by
    have dTL : (aFf S N C n).setup = S.setup :=
      ipG S N C n
    refine {
      alW := ?_
      aZ0 := P.aZ0
      aaX := ?_
      C_eq := ?_
      admissible := P.admissible
      amQ := ?_
      canonical := ?_
      asd := ?_
      eaY := ?_
      dD5 := ?_
      dD6 := ?_
      eaZ := ?_ }
    · rw [dTL]
      exact P.alW
    · rw [dTL]
      exact P.ae7A_eq
    · rw [dTL]
      exact P.ae7B_eq
    · intro t ht htF
      exact P.amQ t htF
    · intro j hj t ht
      have ht0 : 0 ≤ t := ht.1.1
      have hentry := ht.2
      have aDT := P.cBH j.val t hentry ht0
      have hp := auj.gEg S N C n j
      intro htF x kq
      apply P.canonical t htF x
      rw [aDT.1, hp.1]
      exact kq
    · intro j hj t ht
      have ht0 : 0 ≤ t := ht.1.1
      have hentry := ht.2
      have aDT := P.cBH j.val t hentry ht0
      have hp := auj.gEg S N C n j
      intro htF x mo r hr hre e hzero kq
      have hbound := P.asd t htF x mo r hr hre e hzero kq
      rw [aDT.2.1, hp.2.1] at hbound
      exact hbound
    · intro j hj t ht
      have ht0 : 0 ≤ t := ht.1.1
      have hentry := ht.2
      have aDT := P.cBH j.val t hentry ht0
      have hp := auj.gEg S N C n j
      rw [P.eTk t ht0]
      exact (hdelta j.val t hentry ht0).trans (hp.2.2)
    · intro j hj t ht
      have ht0 : 0 ≤ t := ht.1.1
      have aDT := P.cBH j.val t ht.2 ht0
      exact aDT.1.trans (auj.gEg S N C n j).1
    · intro j hj t ht
      have ht0 : 0 ≤ t := ht.1.1
      have aDT := P.cBH j.val t ht.2 ht0
      exact aDT.2.1.trans (auj.gEg S N C n j).2.1
    · intro j hj t ht
      have ht0 : 0 ≤ t := ht.1.1
      rw [ipG, P.eTk t ht0]
      exact (P.cBH j.val t ht.2 ht0).2.2
  have cW : H < wO ((aFf S N C n).i + 1) →
      F.vO = Ico 0 O.H := by
    intro _
    simpa [O, dpE.observation] using P.azJ
  refine ⟨bq9.lJ1 O hprefix P.amQ P.a6U tail
      (by simpa only [O, dpE.observation, bv6] using hlo)
      (by simpa only [O, dpE.observation, bv6] using hhi)
      cW, rfl, rfl⟩
theorem wCd
    {S : afB.{u}}
    {N : aKm S}
    {C : a0R S N}
    {delta : ℝ → ℝ} {F : kW.{u}} {H : ℝ}
    (P : dpE (auj.schedule S N C) delta F H) :
    ∃ n : ℕ, wO (n + 1) ≤ H ∧ H ≤ wO (n + 2) := by
  have hstart : wO 1 < H := by
    have h := S.lJ2 F H P.cSP P.azJ
    norm_num [wO] at ⊢
    exact h
  have hindex : 2 ≤ bJl H := by
    by_contra h
    have hi : bJl H ≤ 1 := by omega
    exact (lt_irrefl H) ((fkZ H).trans
      ((fk0.monotone hi).trans_lt hstart))
  refine ⟨bJl H - 2, ?_, ?_⟩
  · exact pm6 (by omega)
  · have hi : bJl H - 2 + 2 = bJl H := by omega
    rw [hi]
    exact (fkZ H).le
theorem wCe
    {S : afB.{u}}
    {N : aKm S}
    {C : a0R S N}
    (H13 : avd.{u} 3)
    (V50 : d7H.{u})
    (d : ℝ) (hd : (auj.schedule S N C).Delta 0 ≤ d)
    (chk : ∀ (F : kW.{u}) (V : cBK F),
      F.n5 = S.setup.n5 → F.aj5 = S.constants →
      (∀ t ∈ F.lG, F.parameters.delta t ≤ d) →
      Nonempty (cbQ F V))
    {delta : ℝ → ℝ} {F : kW.{u}} {H : ℝ}
    (P : dpE (auj.schedule S N C) delta F H)
    (hdelta : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    Nonempty (fT8 (auj.schedule S N C) F) ∨
      ∃ n : ℕ, ∃ X : bq9 S N C n F,
        X.extension = aC8.refl F ∧ X.observation.H = H := by
  obtain ⟨_V, _hV, hfinite⟩ := wCf
    (auj.schedule S N C) H13 V50 d hd chk hdelta P
  obtain ⟨a, ha, _hstart, haH, _hI, _hS, halt⟩ :=
    F.wCg H13 P.azJ hfinite
  rcases halt with hempty | ⟨L, _hL⟩
  · let := hempty a ⟨le_rfl, haH⟩
    exact Or.inl ⟨bPT.jM8 H13 P ha hdelta⟩
  · have htail : dD4 F :=
      Or.inr ⟨H, P.cSP, P.azJ, ⟨L⟩⟩
    obtain ⟨n, hlo, hhi⟩ := wCd P
    obtain ⟨X, hX, hH⟩ := wCc P hdelta htail n hlo hhi
    exact Or.inr ⟨n, X, hX, hH⟩
end PoincareMT.M51
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bJE)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (ben)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (eWl)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (dd8)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBh)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (c3n)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBi)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
noncomputable def dFL (e : cvp G) {a b : ℝ}
    (gamma : ℝ → G.Point) (w : M08.axc (Qa ℝ (Fin 3)) a b) : ℝ :=
  (∫ s in a..b, (1 / 2 : ℝ) * edv e.index e.lift e.center (gamma s)
    (w s) (w s)) + ∫ s in a..b, 2 * s ^ 2 * afA G.wC (gamma s)
set_option synthInstance.maxHeartbeats 800000 in
theorem ynU (j5 : aaM.{u} 3)
    {iota : Type*} [Fintype iota] (e : iota → cvp G) (a b : iota → ℝ)
    (hab : ∀ i, a i ≤ b i) (K : iota → Set G.Point) (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ (e i).source)
    (paths : ℕ → ℝ → G.Point) (gamma : ℝ → G.Point)
    (arf : ∀ i k, ContinuousOn (paths k) (Icc (a i) (b i)))
    (kN : ∀ i, ContinuousOn gamma (Icc (a i) (b i)))
    (maa : ∀ i k, MapsTo (paths k) (Icc (a i) (b i)) (K i))
    (ccd : ∀ i, MapsTo gamma (Icc (a i) (b i)) (K i))
    (hlim :
      let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      ∀ i, TendstoUniformlyOn paths gamma atTop (Icc (a i) (b i)))
    (v : ∀ i, ℕ → M08.axc (EuclideanSpace ℝ (Fin 3)) (a i) (b i))
    (w : ∀ i, M08.axc (EuclideanSpace ℝ (Fin 3)) (a i) (b i))
    (C : iota → ℝ) (hC : ∀ i, 0 ≤ C i) (hbound : ∀ i k, ‖v i k‖ ≤ C i)
    (aaj : ∀ i, ∀ l : M08.axc (EuclideanSpace ℝ (Fin 3)) (a i) (b i) →L[ℝ] ℝ,
      Tendsto (fun k => l (v i k)) atTop (𝓝 (l (w i))))
    (action : ℕ → ℝ) (L : ℝ) (afT : Tendsto action atTop (𝓝 L))
    (zQ : ∀ k, (∑ i, dFL (e i) (paths k) (v i k)) ≤ action k) :
    (∑ i, dFL (e i) gamma (w i)) ≤ L := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  let : MetricSpace G.Point := UniformSpace.metricSpace G.Point
  have hlim' : ∀ i, TendstoUniformlyOn paths gamma atTop (Icc (a i) (b i)) := by
    with_reducible_and_instances exact hlim
  let A i q := (1 / 2 : ℝ) • edv (e i).index (e i).lift (e i).center q
  have hA (i : iota) : ContinuousOn (A i) (K i) :=
    (continuousOn_const : ContinuousOn (fun _ : G.Point => (1 / 2 : ℝ)) (K i)).smul
      ((l9S (e i).index (e i).lift (e i).center
        (e i).smooth).mono (hKU i))
  let B i k s := A i (paths k s)
  let D i s := A i (gamma s)
  have bka (i : iota) (k : ℕ) : ContinuousOn (B i k) (Icc (a i) (b i)) :=
    (hA i).comp (arf i k) (fun s hs => maa i k hs)
  have dOL (i : iota) : ContinuousOn (D i) (Icc (a i) (b i)) :=
    (hA i).comp (kN i) (fun s hs => ccd i hs)
  have hB (i : iota) (k : ℕ) : MemLp (B i k) ∞ (volume.restrict (Icc (a i) (b i))) :=
    M08.bJE (f := B i k) (a := a i) (b := b i) (bka i k)
  have hD (i : iota) : MemLp (D i) ∞ (volume.restrict (Icc (a i) (b i))) :=
    M08.bJE (f := D i) (a := a i) (b := b i) (dOL i)
  let Qk i k := M08.ben _ ((hB i k).toLp (B i k))
  let Q i := M08.ben _ ((hD i).toLp (D i))
  have hQ (i : iota) : Tendsto (fun k => ‖Qk i k - Q i‖) atTop (𝓝 (0 : ℝ)) := by
    apply M08.eWl (B i) (D i) (hB i) (hD i)
    exact M08.dd8 (hK i) (fun z : ℝ × G.Point => A i z.2)
      ((hA i).comp continuousOn_snd (fun _ hz => hz.2)) paths gamma
      (Eventually.of_forall (maa i)) (ccd i) (hlim' i)
  have a3W (i : iota) (z : M08.axc (EuclideanSpace ℝ (Fin 3)) (a i) (b i)) :
      0 ≤ Q i z z := by
    apply M08.iBh (hD i) _ z
    apply Eventually.of_forall
    intro s v
    change 0 ≤ (1 / 2 : ℝ) * edv (e i).index (e i).lift (e i).center
      (gamma s) v v
    apply mul_nonneg (by norm_num)
    rw [jYI]
    by_cases hv : v = 0
    · simp only [hv, map_zero, le_refl]
    · exact (((G.jN.metric (e i).index).metric
        ((e i).lift (gamma s)).1.val).pos ((e i).lift (gamma s)).2 v hv).le
  have aoW (i : iota) (z : M08.axc (EuclideanSpace ℝ (Fin 3)) (a i) (b i)) :
      Q i z z = ∫ s in a i..b i, D i s (z s) (z s) := by
    rw [intervalIntegral.integral_of_le (hab i), ← integral_Icc_eq_integral_Ioc]
    rw [M08.c3n]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (f := D i) (hD i)] with s hs
    rw [hs]
  have eWm (i : iota) (k : ℕ) :
      Qk i k (v i k) (v i k) = ∫ s in a i..b i, B i k s (v i k s) (v i k s) := by
    rw [intervalIntegral.integral_of_le (hab i), ← integral_Icc_eq_integral_Ioc]
    rw [M08.c3n]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (f := B i k) (hB i k)] with s hs
    rw [hs]
  let V : ℝ × G.Point → ℝ := fun z =>
    2 * z.1 ^ 2 * afA G.wC z.2
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hV : Continuous V :=
    (continuous_const.mul (continuous_fst.pow 2)).mul
      (H.bdO.continuous.comp continuous_snd)
  have aoS (i : iota) : Tendsto (fun k => ∫ s in a i..b i, V (s, paths k s)) atTop
      (𝓝 (∫ s in a i..b i, V (s, gamma s))) := by
    apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    · apply Eventually.of_forall
      intro k
      rw [uIcc_of_le (hab i)]
      exact hV.continuousOn.comp (continuousOn_id.prodMk (arf i k))
        (fun _ _ => mem_univ _)
    · rw [uIcc_of_le (hab i)]
      exact M08.dd8 (hK i) V hV.continuousOn paths gamma
        (Eventually.of_forall (maa i)) (ccd i) (hlim' i)
  have ajC := M08.iBi v w C hC hbound aaj Q Qk a3W hQ
    (fun k => ∑ i, ∫ s in a i..b i, V (s, paths k s)) action
    (∑ i, ∫ s in a i..b i, V (s, gamma s)) L
    (tendsto_finsetSum Finset.univ (fun i _ => aoS i)) afT
    (fun k => by
      simpa only [eWm, ← Finset.sum_add_distrib, B, A, V, dFL,
        smul_apply, smul_eq_mul] using zQ k)
  simpa only [aoW, ← Finset.sum_add_distrib, D, A, V, dFL,
    smul_apply, smul_eq_mul] using ajC
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M08
export PoincareMT.acL (f0h)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (eue)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ynH {a b s : ℝ} (hs : s ∈ Ioo a b)
    (gamma : ℝ → G.Point) (kN : Continuous gamma) (paths : ℕ → ℝ → G.Point)
    (hlim :
      let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformlyOn paths gamma atTop (Icc a b)) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (e : Fin m → cvp G)
      (l r : Fin m → ℝ) (K : Fin m → Set G.Point) (N : ℕ) (j : Fin m),
      Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      (∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ l i ≤ t i.castSucc ∧ t i.succ ≤ r i ∧
        IsCompact (K i) ∧ gamma '' Icc (l i) (r i) ⊆ interior (K i) ∧
        K i ⊆ (e i).source ∧
        ∀ z ∈ Icc (t i.castSucc) (t i.succ), Icc (l i) (r i) ∈ 𝓝[Icc a b] z) ∧
      (∀ k ≥ N, ∀ i, MapsTo (paths k) (Icc (l i) (r i)) (K i)) ∧
      a < t j.castSucc ∧ t j.castSucc < s ∧ s < t j.succ ∧ t j.succ < b := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  let metric : MetricSpace G.Point := UniformSpace.metricSpace G.Point
  let : EMetricSpace G.Point := metric.toEMetricSpace
  let : LocallyCompactSpace G.Point :=
    Manifold.locallyCompact_of_finiteDimensional (M := G.Point) (gI 3)
  have hlim' : TendstoUniformlyOn paths gamma atTop (Icc a b) := by
    with_reducible_and_instances exact hlim
  obtain ⟨m, t, e, K, j, ht, hta, htb, hK, axB⟩ :=
    M08.f0h (fun e : cvp G => e.source)
      (fun e => e.c3k) pZ6 hs gamma kN
  have hab : a < b := hs.1.trans hs.2
  have hleft (i : Fin m) : a ≤ t i.castSucc := hta ▸ ht (Fin.zero_le _)
  have hright (i : Fin m) : t i.succ ≤ b := htb ▸ ht (Fin.le_last _)
  choose l r hp using fun i : Fin m => M08.eue hab
    (hleft i) (ht (Fin.castSucc_le_succ i)) (hright i)
    (isOpen_interior.preimage kN)
    (fun z hz => (hK i).2.1 (mem_image_of_mem gamma hz))
  have ccd (i : Fin m) : gamma '' Icc (l i) (r i) ⊆ interior (K i) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hp i).2.2.2.2.2.1 hz
  have htail (i : Fin m) : ∀ᶠ k in atTop, MapsTo (paths k) (Icc (l i) (r i)) (K i) := by
    obtain ⟨delta, hdelta, aby⟩ := (isCompact_Icc.image kN).exists_cthickening_subset_open
      isOpen_interior (ccd i)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim' delta hdelta] with k hk
    intro z hz
    have dAg : z ∈ Icc a b := ⟨(hp i).1.trans hz.1, hz.2.trans (hp i).2.2.1⟩
    apply interior_subset (aby ?_)
    exact Metric.mem_cthickening_of_dist_le (paths k z) (gamma z) delta _
      (mem_image_of_mem gamma hz) (by simpa only [dist_comm] using (hk z dAg).le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr htail)
  refine ⟨m, t, e, l, r, K, N, j, ht, hta, htb, ?_, hN, axB⟩
  intro i
  obtain ⟨hal, hlr, hrb, hlt, htr, _, iJ⟩ := hp i
  exact ⟨hal, hlr, hrb, hlt, htr, (hK i).1, ccd i, (hK i).2.2, iJ⟩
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
theorem yn5 (e : cvp G)
    {U : Set ℝ} (hU : IsOpen U) (beta : ℝ → G.Point)
    (aam : Qe (𝓘(ℝ, ℝ)) (gI 3) 1 beta U)
    (hsrc : MapsTo beta U e.source)
    (hzero : ∀ s ∈ U, k6.aEb G beta s = 0)
    {s : ℝ} (hs : s ∈ U) : deriv (fun r => (e.lift (beta r)).2.val) s = 0 := by
  let lift := fun r => e.lift (beta r)
  have hlift : Qe (𝓘(ℝ, ℝ)) (gI 3) 1 lift U :=
    (e.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp aam hsrc
  have lX := ((hlift s hs).fst.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt
    (by simp)
  have oD := ((hlift s hs).snd.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt
    (by simp)
  let alpha := fun r => (G.jN.cylinder e.index).tol9 (lift r)
  have hrec : alpha =ᶠ[𝓝 s] beta := by
    filter_upwards [hU.mem_nhds hs] with r hr
    exact e.right_inv (beta r) (hsrc hr)
  have abx : k6.aEb G alpha s = 0 := by
    have hd := hrec.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI 3)
    unfold k6.aEb
    rw [hd, hrec.eq_of_nhds]
    exact hzero s hs
  have hg := k6.iiU e.index
    (fun r => (lift r).1) (fun r => (lift r).2) lX oD
  change k6.aEb G alpha s = _ at hg
  rw [hg] at abx
  exact (G.jN.metric e.index).abS (lift s).1 (lift s).2 |>.injective
    (by simpa only [map_zero] using abx)
theorem ynN (e : cvp G)
    {U : Set ℝ} (hU : IsOpen U) (hconn : IsPreconnected U) (beta : ℝ → G.Point)
    (aam : Qe (𝓘(ℝ, ℝ)) (gI 3) 1 beta U)
    (hsrc : MapsTo beta U e.source)
    (hzero : ∀ s ∈ U, k6.aEb G beta s = 0)
    {s c : ℝ} (hs : s ∈ U) (hc : c ∈ U) :
    (e.lift (beta s)).2 = (e.lift (beta c)).2 := by
  have hlift := (e.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp aam hsrc
  have hval : ContMDiff (𝓡 3) (𝓡 3) 1
      (Subtype.val : G.jN.wA e.index → Qa ℝ (Fin 3)) :=
    contMDiff_subtype_val
  have ag1 : Qe (𝓘(ℝ, ℝ)) (𝓡 3) 1
      (fun r => (e.lift (beta r)).2) U := fun r hr => (hlift r hr).snd
  have hdiff := (hval.comp_contMDiffOn ag1).contDiffOn.differentiableOn (by simp)
  apply Subtype.ext
  exact hU.is_const_of_deriv_eq_zero hconn hdiff
    (fun r hr => yn5 e hU beta aam hsrc hzero hr) hs hc
theorem ynM (j : G.jN.index)
    (theta : ℝ → (G.oZ.interval (G.jN.interval j)).Point)
    (x0 : G.jN.wA j) {s : ℝ}
    (lX : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡∂ 1) theta s) :
    k6.aEb G
      (fun r => (G.jN.cylinder j).tol9 (theta r, x0)) s = 0 := by
  have hg := k6.iiU j theta (fun _ => x0)
    lX mdifferentiableAt_const
  exact hg.trans ((congrArg ((G.jN.metric j).abS (theta s) x0)
    (deriv_const s x0.val)).trans (map_zero _))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.Proofs.wI
theorem yhZ
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    (nO : ℝ) (_hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (rho : ℝ) (jD : 0 < rho) (_hrho_le : rho ≤ nO)
    (params : dqM S p rho) (cutoff : ℝ)
    (aix : cutoff ≤ bwj p.setup.epsilon params.c (rho / 2)) :
    l9f.{u} p nO cutoff rho params.A params.eta params.theta := by
  intro F O inputs D H hnew aao caps
  have aR9 : D.time ≤ wO (p.i + 1) :=
    D.agF.2.le.trans inputs.b62.2
  have hstart : 0 ≤ wO (p.i - 1) := by
    unfold wO
    positivity
  have aj4 : wO (p.i - 1) < D.time := by
    have aby := (gIk p hnew aR9).1
    linarith
  have ko : Icc 0 D.time ⊆ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    exact fun _ hs => hs
  have zQ : 0 ≤ 2 * ddE p :=
    mul_nonneg (by norm_num) (exv p).le
  apply l0v H.e9.history H.e9.geometry
    hstart aj4 ko (l0w p aR9) zQ
  · intro tau _htau hbound y path afT
    exact yi7 P p inputs.old inputs.b62 H path hbound afT
  · apply yi0 P S p hp akr jD params aix
      inputs D H aao caps
    intro tau _htau hbound y path afT
    exact pYJ P p inputs.old inputs.b62 H path hbound afT
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.M08
export PoincareMT.acL (aGl)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (cyC)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (dbL)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem yij
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (V₀ : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {T a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (s₀ : Icc a c)
    (htime : ∀ s ∈ Icc a c, T - s ^ 2 ∈ (G.jN.interval b).domain) :
    let z₀ := (x₀.val, M08.aGl W.flow T x₀ (s₀.val, x₀.val)
      (((G.jN.metric b).abS t₀ x₀).symm V₀))
    ∃ l r : ℝ, a ≤ l ∧ l < r ∧ r ≤ c ∧ Icc l r ∈ 𝓝[Icc a c] s₀.val ∧
      ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ s in 𝓝[Icc a c] s₀.val,
        s ∈ Icc l r ∧
        ∀ (t : (G.oZ.interval (G.jN.interval b)).Point)
          (x : G.jN.wA b)
          (V : G.Horizontal ((G.jN.cylinder b).tol9 (t, x))),
        T - s ^ 2 = t.val →
        (x.val, M08.aGl W.flow T x₀ (s, x.val)
          (((G.jN.metric b).abS t x).symm V)) ∈ ball z₀ rho →
        ∃ q₀ q₁ : G.Point, ∃ p : zH G T (l ^ 2) (r ^ 2) q₀ q₁,
          ∃ R : agU G p,
          ∃ E : ahK G R.curve
            (nU (l ^ 2) (r ^ 2)) R.zP,
            (∀ w ∈ nU (l ^ 2) (r ^ 2), ∀ Z,
              aCy G R E w Z = 0) ∧
            R.curve s = (G.jN.cylinder b).tol9 (t, x) ∧
              HEq (R.zP s) V := by
  dsimp only
  let z₀ := (x₀.val, M08.aGl W.flow T x₀ (s₀.val, x₀.val)
    (((G.jN.metric b).abS t₀ x₀).symm V₀))
  have htarget (x : G.jN.wA b) :
      x.val ∈ (extChartAt (𝓡 n) x₀).target := by
    have hval : extChartAt (𝓡 n) x₀ x = x.val := by rw [extChartAt_coe]; rfl
    rw [← hval]
    apply (extChartAt (𝓡 n) x₀).map_source
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  obtain ⟨l, r, hlr, hal, hrc, iJ, rho, jD, bql⟩ :=
    yh7 W.flow jo T x₀
      hac htime s₀ (z₀ := z₀) (htarget x₀)
  have hl : 0 ≤ l := ha.trans hal
  have hr : 0 ≤ r := hl.trans hlr.le
  have hC : nU (l ^ 2) (r ^ 2) = Icc l r := by
    rw [nU, Real.sqrt_sq hl, Real.sqrt_sq hr]
  refine ⟨l, r, hal, hlr, hrc, iJ, rho, jD, ?_⟩
  filter_upwards [bql] with s hs
  refine ⟨hs.1, ?_⟩
  intro t x V lB hg5
  let j := (G.jN.metric b).abS t x
  let z := (x.val, M08.aGl W.flow T x₀ (s, x.val) (j.symm V))
  obtain ⟨gamma, kN, hsmooth, z4⟩ := hs.2 z hg5
  have aI4 : ∀ w ∈ nU (l ^ 2) (r ^ 2),
      T - w ^ 2 ∈ (G.jN.interval b).domain := by
    rw [hC]
    exact fun w hw => htime w ((Icc_subset_Icc hal hrc) hw)
  obtain ⟨beta, _, yiu, yiv, p, R, E, _, hrec, aCz, abx⟩ :=
    k6.iiD jo j5 b W t₀ x₀ (sq_nonneg l)
      ((sq_lt_sq₀ hl hr).mpr hlr) aI4
      (q := fun w => (gamma w).1) (P := fun w => (gamma w).2)
      (by simpa only [hC] using hsmooth.fst)
      (by rw [hC]; exact fun w hw => (z4 w hw).1)
      (by simpa only [hC, Prod.eta] using fun w hw => (z4 w hw).2)
  have hsC : s ∈ nU (l ^ 2) (r ^ 2) := hC ▸ hs.1
  have aam : beta s = (t, x) := by
    apply Prod.ext
    · exact Subtype.ext ((yiu s hsC).trans lB)
    · exact Subtype.ext ((yiv s hsC).trans (congrArg Prod.fst kN))
  have hvd : derivWithin (fun w => (gamma w).1) (Icc l r) s = j.symm V := by
    have hd₀ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivWithinAt s (z4 s hs.1).2
    have hd := hd₀.derivWithin (uniqueDiffOn_Icc hlr s hs.1)
    change derivWithin (fun w => (gamma w).1) (Icc l r) s =
      Ring.inverse (M08.aGl W.flow T x₀ (s, (gamma s).1))
        (gamma s).2 at hd
    rw [kN] at hd
    exact hd.trans (M08.cyC _
      (M08.dbL W.flow T x₀ (htarget x)) _)
  have hV := abx s hsC
  rw [hC, aam, hvd, ContinuousLinearEquiv.apply_symm_apply] at hV
  exact ⟨_, _, p, R, E, aCz,
    (hrec s hsC).trans (congrArg (G.jN.cylinder b).tol9 aam), hV⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T b c : ℝ} {gamma : ℝ → G.Point} {j : G.jN.index}
  {lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j} {U : Set G.Point}
noncomputable def eyn.cost
    (D : eyn gamma T b c j lift U)
    (z : Qa ℝ (Fin n) × ℝ) : ℝ :=
  ∫ s in 0..z.2, k6.a4q G (fun r => D.family (r, z.1)) (Icc 0 b) s
theorem eyn.yke
    (j5 : aaM.{u} n)
    (D : eyn gamma T b c j lift U) (hb : 0 < b) :
    Ql ℝ ∞ D.cost (D.parameters ×ˢ Icc 0 b) := by
  exact k6.jE2 hb D.cgK _
    (k6.ijg j5 (uniqueDiffOn_Icc hb)
      D.cgK D.smooth)
theorem eyn.pY3
    (j5 : aaM.{u} n)
    (D : eyn gamma T b c j lift U)
    {tau : ℝ} (kB : 0 < tau) (hs : Real.sqrt tau ≤ b)
    {v : Qa ℝ (Fin n)} (hv : v ∈ D.parameters)
    {x y : G.Point} (hx : gamma 0 = x) (hy : D.family (Real.sqrt tau, v) = y) :
    ∃ p : zH G T 0 tau x y,
      (∀ t ∈ Icc 0 tau, p.curve t = D.family (Real.sqrt t, v)) ∧
      ag5 G p = D.cost (v, Real.sqrt tau) := by
  let alpha := fun s => D.family (s, v)
  have aal : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ alpha (Icc 0 b) :=
    D.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ hr => ⟨hr, hv⟩)
  have hsub : nU 0 tau ⊆ Icc 0 b := by
    intro r hr
    exact ⟨by simpa only [Real.sqrt_zero] using hr.1, hr.2.trans hs⟩
  have lB (r : ℝ) (hr : r ∈ nU 0 tau) :
      G.e9.rW (alpha r) = T - r ^ 2 := D.clock r (hsub hr) v hv
  have hstart : alpha (Real.sqrt 0) = x := by
    rw [Real.sqrt_zero]
    exact (D.initial v hv).trans hx
  let p := k6.eQG j5 (by norm_num : (0 : ℝ) ≤ 0)
    kB alpha (aal.mono hsub) lB hstart hy
  refine ⟨p, fun _ _ => rfl, ?_⟩
  have h := k6.fP7 j5
    (by norm_num : (0 : ℝ) ≤ 0) kB alpha aal hsub lB hstart hy
  simpa only [p, eyn.cost, alpha, Real.sqrt_zero] using h.symm
theorem eyn.ykf
    (j5 : aaM.{u} n)
    (D : eyn gamma T b c j lift U)
    {tau : ℝ} {x y : G.Point} (p : zH G T 0 tau x y)
    (hs : Real.sqrt tau ≤ b) (hx : gamma 0 = x)
    (htrace : EqOn p.curve (fun t => gamma (Real.sqrt t)) (Icc 0 tau)) :
    D.cost (0, Real.sqrt tau) = ag5 G p := by
  have hy : D.family (Real.sqrt tau, 0) = y :=
    (D.recovery _ ⟨Real.sqrt_nonneg _, hs⟩).trans
      ((htrace ⟨p.ad4.le, le_rfl⟩).symm.trans p.aQy)
  obtain ⟨r, hr, afT⟩ := D.pY3 j5 p.ad4 hs D.zero_mem hx hy
  apply afT.symm.trans
  apply k6.et7 r p
  intro t ht
  rw [hr t (Ioo_subset_Icc_self ht)]
  exact (D.recovery _ ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt ht.2.le).trans hs⟩).trans
    (htrace (Ioo_subset_Icc_self ht)).symm
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem ymW
    (j5 : aaM.{u} n)
    (E : acB G T x)
    {q : (G.slices (T - tau)).Point}
    (p : zH G T 0 tau x q.val)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt tau) ∈ E.domain)
    (aak : EqOn p.curve (fun r => E.gamma Z (Real.sqrt r)) (Icc 0 tau))
    (htime : T - tau ∈ interior I.domain) :
    ∃ V : Set (G.slices (T - tau)).Point, IsOpen V ∧ q ∈ V ∧
      ∃ cost : (G.slices (T - tau)).Point → ℝ,
        Qe (𝓡 n) (𝓘(ℝ, ℝ)) ∞ cost V ∧
        cost q = ag5 G p ∧
        ∀ z ∈ V, ∃ r : zH G T 0 tau x z.val,
          ag5 G r = cost z := by
  classical
  have kB : 0 < tau := p.ad4
  have hs : 0 < Real.sqrt tau := Real.sqrt_pos.mpr kB
  have ym4 : q.val = E.gamma Z (Real.sqrt tau) :=
    p.aQy.symm.trans (aak ⟨kB.le, le_rfl⟩)
  obtain ⟨b, hsb, hZb⟩ := l9n E hs hZ
    (by simpa only [Real.sq_sqrt kB.le] using htime)
  have hb : 0 < b := hs.trans hsb
  have hsC : Real.sqrt tau ∈ Icc 0 b := ⟨hs.le, hsb.le⟩
  have hsub : nU 0 tau ⊆ Icc 0 b := by
    intro r hr
    exact ⟨by simpa only [Real.sqrt_zero] using hr.1, hr.2.trans hsb.le⟩
  let metric := G.e9.q8.toRiemannianMetric
  let : Qn (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : Qd (Qa ℝ (Fin n)) (G.slices (T - tau)).Point :=
    (G.slices (T - tau)).chartedSpace
  let f : ℝ × ℝ → G.Point := fun z => E.gamma Z z.1
  have hf : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ f
      (Icc 0 b ×ˢ (univ : Set ℝ)) :=
    E.dCi.comp (contMDiff_const.prodMk contMDiff_fst).contMDiffOn
      (fun z hz => (E.bIZ Z).out (E.bkW Z) hZb hz.1)
  have ym5 (r : ℝ) (hr : r ∈ Icc 0 b) (a : ℝ) (_ha : a ∈ (univ : Set ℝ)) :
      G.e9.rW (f (r, a)) = T - r ^ 2 :=
    E.clock Z r ((E.bIZ Z).out (E.bkW Z) hZb hr)
  obtain ⟨j, U, lift, hU, hqU, hlift, hright, lB⟩ :=
    k6.cbj G q.val
  have ewJ : f (Real.sqrt tau, 0) = q.val := ym4.symm
  obtain ⟨D⟩ := k6.oZv f isOpen_univ (mem_univ (0 : ℝ))
    ⟨hs, hsb⟩ hf ym5 j lift hU hlift hright (ewJ.symm ▸ hqU)
  let S0 := (Subtype.val : (G.slices (T - tau)).Point → G.Point) ⁻¹' U
  have hS0 : IsOpen S0 := hU.preimage continuous_subtype_val
  have ym6 : Qe (𝓡 n) (gI n) ∞
      (fun z : (G.slices (T - tau)).Point => lift z.val) S0 :=
    hlift.comp (G.slices (T - tau)).aBh.contMDiffOn (fun _ hz => hz)
  let par (z : (G.slices (T - tau)).Point) : ℝ × Qa ℝ (Fin n) :=
    (0, (lift z.val).2.val)
  have hpar : Qe (𝓡 n) (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) ∞ par S0 := by
    have hzero : Qe (𝓡 n) (𝓘(ℝ, ℝ)) ∞
        (fun _ : (G.slices (T - tau)).Point => (0 : ℝ)) S0 := contMDiffOn_const
    have ag1 : Qe (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun z : (G.slices (T - tau)).Point => (lift z.val).2.val) S0 :=
      contMDiff_subtype_val.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn ym6)
    exact hzero.prodMk_space ag1
  let V := S0 ∩ par ⁻¹' D.parameters
  have hV : IsOpen V := hpar.continuousOn.isOpen_inter_preimage hS0 D.cgK
  have pZX : par q = (0, (lift (f (Real.sqrt tau, 0))).2.val) := by
    rw [ewJ]
  have hqV : q ∈ V := ⟨hqU, by change par q ∈ D.parameters; rw [pZX]; exact D.aCc⟩
  let cost (z : (G.slices (T - tau)).Point) :=
    k6.doC G D.family (Icc 0 b) 0 (Real.sqrt tau) (par z)
  have aUe : Qe (𝓡 n) (𝓘(ℝ, ℝ)) ∞ cost V :=
    (k6.jF3 j5 hb D.cgK D.smooth hsC).contMDiffOn.comp
      (hpar.mono inter_subset_left) (fun _ hz => hz.2)
  have arf (z : (G.slices (T - tau)).Point) (hz : z ∈ V) :
      ∃ r : zH G T 0 tau x z.val,
        (∀ t ∈ Icc 0 tau, r.curve t = D.family (Real.sqrt t, par z)) ∧
        ag5 G r = cost z := by
    let alpha := fun s => D.family (s, par z)
    have aal : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ alpha (Icc 0 b) :=
      D.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun _ hr => ⟨hr, hz.2⟩)
    have pZY (r : ℝ) (hr : r ∈ nU 0 tau) :
        G.e9.rW (alpha r) = T - r ^ 2 := D.clock r (hsub hr) (par z) hz.2
    have hstart : alpha (Real.sqrt 0) = x := by
      rw [Real.sqrt_zero]
      exact (D.initial (par z) hz.2).trans (E.bfQ Z)
    have j6 : alpha (Real.sqrt tau) = z.val := by
      obtain ⟨hy, hmarked⟩ := D.marked (par z) hz.2
      have ht : (lift (f (Real.sqrt tau, 0))).1 = (lift z.val).1 := by
        apply Subtype.ext
        rw [ewJ, lB q.val hqU, lB z.val hz.1, q.property, z.property]
      have ag1 : (⟨(par z).2, hy⟩ : G.jN.wA j) = (lift z.val).2 :=
        Subtype.ext rfl
      rw [ht, ag1] at hmarked
      exact hmarked.trans (hright z.val hz.1)
    let r := k6.eQG j5 (by norm_num : (0 : ℝ) ≤ 0)
      kB alpha (aal.mono hsub) pZY hstart j6
    refine ⟨r, fun _ _ => rfl, ?_⟩
    have h := k6.fP7 j5
      (by norm_num : (0 : ℝ) ≤ 0) kB alpha aal hsub pZY hstart j6
    simpa only [r, cost, alpha, Real.sqrt_zero, k6.doC] using h.symm
  obtain ⟨r, hr, ym7⟩ := arf q hqV
  have ym8 : cost q = ag5 G p := by
    apply ym7.symm.trans
    apply k6.et7 r p
    intro t ht
    rw [hr t (Ioo_subset_Icc_self ht)]
    have aMW := D.recovery (par q) hqV.2 (Real.sqrt t)
      ⟨Real.sqrt_nonneg t, (Real.sqrt_le_sqrt ht.2.le).trans hsb.le⟩
    have ym9 : (par q).1 = 0 := rfl
    rw [ym9, ← pZX] at aMW
    exact aMW.trans (aak (Ioo_subset_Icc_self ht)).symm
  exact ⟨V, hV, hqV, cost, aUe, ym8, fun z hz =>
    (arf z hz).imp (fun _ h => h.2)⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
private theorem w6X {X : Type*} [Qb X]
    {K : Set X} (hK : Qj K) {R : ℕ → X → Prop}
    (hlocal : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ U, R k y) :
    ∀ᶠ k in atTop, ∀ y ∈ K, R k y := by
  apply hK.induction_on (p := fun S : Set X => ∀ᶠ k in atTop, ∀ y ∈ S, R k y)
  · exact Eventually.of_forall (fun _ _ hy => hy.elim)
  · intro S T hST hT
    exact hT.mono (fun _ hk y hy => hk y (hST hy))
  · intro S T hS hT
    filter_upwards [hS, hT] with k hkS hkT y hy
    exact hy.elim (hkS y) (hkT y)
  · intro x hx
    obtain ⟨U, hUx, hU⟩ := hlocal x hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hUx, hU⟩
theorem fWl (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (j : ℕ) (K : Set L.limit.rS.carrier) (hK : IsCompact K)
    (hKU : K ⊆ L.exhaustion.space j) (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ y ∈ K, ∀ v : TangentSpace (𝓡 3) y,
      let f : L.limit.rS.carrier → cZ :=
        fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      |(afJ P E t x ht hR).scale (L.subsequence k) *
        (E.flow.metric (t (L.subsequence k))).inner (f y)
          (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y v) -
        (L.limit.flow.metric 0).inner y v v| ≤ eta * (L.limit.flow.metric 0).inner y v v := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  let f (k : ℕ) : L.limit.rS.carrier → cZ :=
    fun z => ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let Good (k : ℕ) (y : L.limit.rS.carrier) :=
    ∀ v : TangentSpace (𝓡 3) y,
      |(afJ P E t x ht hR).scale (L.subsequence k) *
        (E.flow.metric (t (L.subsequence k))).inner (f k y)
          (mfderiv (𝓡 3) (𝓡 3) (f k) y v) (mfderiv (𝓡 3) (𝓡 3) (f k) y v) -
        (L.limit.flow.metric 0).inner y v v| ≤ eta * (L.limit.flow.metric 0).inner y v v
  have ae3 : ∀ᶠ k in atTop, ∀ y ∈ K, Good k y := by
    apply w6X hK
    intro q hq
    let c := extChartAt (𝓡 3) q
    let V := c.target ∩ c.symm ⁻¹' L.exhaustion.space j
    have hV : IsOpen V := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) (L.exhaustion.ak0 j)
    have hqV : c q ∈ V := ⟨mem_extChartAt_target q,
      (congrArg (fun z : L.limit.rS.carrier => z ∈ L.exhaustion.space j)
        (c.left_inv (mem_extChartAt_source q))).mpr (hKU hq)⟩
    obtain ⟨C, hC, hqC, hCV⟩ := exists_compact_between isCompact_singleton hV
      (singleton_subset_iff.mpr hqV)
    let W := c.source ∩ c ⁻¹' interior C
    have itV : c.source = (chartAt (EuclideanSpace ℝ (Fin 3)) q).source :=
      extChartAt_source (𝓡 3) q
    have bH6 : ContinuousOn c c.source := itV.symm ▸
      (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := q)).continuousOn
    have hW : IsOpen W := bH6.isOpen_inter_preimage
      (isOpen_extChartAt_source q) isOpen_interior
    have hqW : q ∈ W := ⟨mem_extChartAt_source q, hqC (mem_singleton _)⟩
    obtain ⟨N, hjN, hN⟩ := w6U P E t x ht hR L q j C hC
      (fun z hz => hCV hz) eta jh
    refine ⟨W, hW.mem_nhds hqW, ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk y hy
    intro v
    have hcy : c y ∈ C := interior_subset hy.2
    have hyj : y ∈ L.exhaustion.space j := (c.left_inv hy.1) ▸ (hCV hcy).2
    have hyk := L.exhaustion.avu (hjN.trans hk) hyj
    have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
    have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
    have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f k) y :=
      ((ase htime).contMDiff.comp_contMDiffOn
        ((L.embedding k).aa6 0 hzero)).contMDiffAt
          ((L.exhaustion.ak0 k).mem_nhds hyk)
    have hsource := (E.flow.metric (t (L.subsequence k))).jRn
      (f k) q hy.1 hf v v
    have abE := (L.limit.flow.metric 0).pzb q hy.1 v v
    have acM := hN k hk (c y) hcy (mfderiv (𝓡 3) (𝓡 3) c y v)
    exact (congrArg₂ (fun a b : ℝ =>
      |(afJ P E t x ht hR).scale (L.subsequence k) * a - b| ≤ eta * b)
      hsource abE).mp acM
  obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
  exact ⟨max j N, le_max_left _ _, fun k hk => hN k ((le_max_right _ _).trans hk)⟩
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ah5
theorem lSu {length : ℝ} {center : cZ}
    (N : ah5 length center) {a : ℝ} (ha : 0 < a) (hal : a < length)
    (gamma : ℝ → cZ) (kN : ContinuousOn gamma (Icc 0 1))
    (hstart : gamma 0 = center) (j6 : gamma 1 ∉ N.carrier) :
    ∃ t ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Icc 0 t, gamma s ∈ N.coordinate '' (univ ×ˢ Icc (-a) a)) ∧
      |(N.inverse (gamma t)).2| = a := by
  let U := N.coordinate '' (univ ×ˢ Ioo (-a) a)
  let K := N.coordinate '' (univ ×ˢ Icc (-a) a)
  have hU : IsOpen U := N.gGE hal.le
  have hK : IsClosed K := (N.lSv hal).isClosed
  have hUK : U ⊆ K := image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hKC : K ⊆ N.carrier := N.fWq hal
  have hzero : gamma 0 ∈ U := by
    obtain ⟨q, hq⟩ := N.brd
    rw [hstart]
    exact ⟨(q, 0), ⟨mem_univ _, ⟨neg_neg_of_pos ha, ha⟩⟩, hq⟩
  let T := Icc (0 : ℝ) 1 ∩ gamma ⁻¹' Uᶜ
  have hT : Qj T := isCompact_Icc.of_isClosed_subset
    (kN.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl) inter_subset_left
  have hone : (1 : ℝ) ∈ T := ⟨⟨by norm_num, le_rfl⟩,
    fun h => j6 (hKC (hUK h))⟩
  obtain ⟨t, ht, hmin⟩ := hT.exists_isMinOn ⟨1, hone⟩ continuousOn_id
  have htpos : 0 < t := by
    by_contra h
    have heq : t = 0 := le_antisymm (le_of_not_gt h) ht.1.1
    exact ht.2 (heq ▸ hzero)
  have aeP : ∀ s ∈ Ico 0 t, gamma s ∈ U := by
    intro s hs
    by_contra h
    have cQ : t ≤ s := hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, h⟩
    exact (not_lt_of_ge cQ) hs.2
  have ebX : gamma t ∈ K := by
    have hc : ContinuousWithinAt gamma (Ico 0 t) t :=
      (kN t ht.1).mono (fun s hs => ⟨hs.1, hs.2.le.trans ht.1.2⟩)
    have hcl : t ∈ closure (Ico 0 t) := by
      rw [closure_Ico htpos.ne]
      exact ⟨htpos.le, le_rfl⟩
    exact hK.closure_eq ▸ hc.mem_closure hcl (fun s hs => hUK (aeP s hs))
  refine ⟨t, ⟨htpos, ht.1.2⟩, ?_, N.lSw hal ebX ht.2⟩
  intro s hs
  rcases hs.2.eq_or_lt with rfl | hst
  · exact ebX
  · exact hUK (aeP s ⟨hs.1, hst⟩)
end PoincareMT.ah5
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.lN.aiF
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem w7X (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (coordinate : e8 → L.limit.rS.carrier)
      (U : Set e8) (_hU : IsOpen U)
      (_hc : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate U)
      (q : ℕ → aZ) (q₀ : aZ) (frame : E2 →L[ℝ] E3)
      (_hq : Tendsto q atTop (𝓝 q₀))
      (_hframe : Tendsto (fun k => ddd (q k)) atTop (𝓝 frame))
      (s : ℕ → ℝ) (s₀ : ℝ) (_hs : Tendsto s atTop (𝓝 s₀))
      (_hp₀ : (q₀, s₀) ∈ U) (_hp : ∀ k, (q k, s k) ∈ U)
      (c : L.limit.rS.carrier)
      (_hc₀ : coordinate (q₀, s₀) ∈ (extChartAt (𝓡 3) c).source)
      (_hcseq : ∀ k, coordinate (q k, s k) ∈ (extChartAt (𝓡 3) c).source)
      (j : ℕ) (K : Set (ℝ × E3)) (_hK : IsCompact K)
      (_hKU : K ⊆ {p | p ∈ aXr L.limit c ∧
        (extChartAt (𝓡 3) c).symm p.2 ∈ L.exhaustion.space j})
      (sigma : ℕ → ℕ) (_hsigma : Tendsto sigma atTop atTop) (u : ℕ → ℝ)
      (_hpoints : ∀ k, (u k, extChartAt (𝓡 3) c (coordinate (q k, s k))) ∈ K)
      (r : ℕ) (a b : Fin 3),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding (sigma k)).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y : n6 =>
        vh (fun z v w => Q k *
          oP (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k))
            (F k ∘ coordinate) z v w) (chartAt E2 (q k)) y a b -
        vh
          (oP (L.limit.flow.metric (u k)) coordinate)
          (chartAt E2 (q k)) y a b) (0, s k)) atTop (𝓝 0) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate U hU jU q q₀ frame hq hframe s s₀ hs hp₀ hp c hc₀ dUn
    j K hK hKU sigma oO u aAW r a b
  let F (k : ℕ) (z : L.limit.rS.carrier) :=
    ((L.embedding (sigma k)).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
  let H : e8 → E3 := extChartAt (𝓡 3) c ∘ coordinate
  let psi (k : ℕ) (y : n6) := H ((chartAt E2 (q k)).symm y.1, y.2)
  let inv₀ (y : n6) := (stereoInvFunAux (-q₀ : E3) (frame y.1), y.2)
  let lSy (y : n6) := H ((aOF q₀ (inv₀ y).1).1, (inv₀ y).2)
  let A (k : ℕ) (y : E3) (i j : Fin 3) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence (sigma k))) (Q k) (F k) c i j (u k, y) -
    d5.ahT L.limit.carrier c
      (fun s z v w => (L.limit.flow.metric s).inner z v w) i j (u k, y)
  have hH (z : e8) (hz : z ∈ U)
      (hzc : coordinate z ∈ (extChartAt (𝓡 3) c).source) :
      ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ H z := by
    have lC : coordinate z ∈ (chartAt E3 c).source := by
      rwa [← extChartAt_source (I := 𝓡 3)]
    exact (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) lC).comp z
      (jU.contMDiffAt (hU.mem_nhds hz))
  have hcenter (k : ℕ) : (chartAt E2 (q k)).symm 0 = q k := by
    have h := (chartAt E2 (q k)).left_inv (mem_chart_source E2 (q k))
    rwa [aLa] at h
  have it1 (k : ℕ) : psi k (0, s k) = H (q k, s k) := by
    simp only [psi, hcenter]
  have aad (k : ℕ) : ContDiffAt ℝ ∞ (psi k) (0, s k) := by
    have hh : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ H
        ((chartAt E2 (q k)).symm 0, s k) := by
      rw [hcenter]
      exact hH _ (hp k) (dUn k)
    exact (hh.comp (0, s k) (fWf (q k) (0, s k))).contDiffAt
  have lSz : ContDiff ℝ ∞ inv₀ :=
    (contDiff_stereoInvFunAux.comp (frame.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hzero : inv₀ (0, s₀) = (q₀.val, s₀) := by
    simp [inv₀, stereoInvFunAux, smul_smul]
  have w74 : ContDiffAt ℝ ∞ lSy (0, s₀) := by
    have hext := lR2 q₀ q₀ s₀ H (hH _ hp₀ hc₀)
    rw [← hzero] at hext
    exact hext.comp (0, s₀) lSz.contDiffAt
  have w75 (m : ℕ) : Tendsto (fun k => iteratedFDeriv ℝ m (psi k) (0, s k)) atTop
      (𝓝 (iteratedFDeriv ℝ m lSy (0, s₀))) :=
    w5D q q₀ frame hq hframe s s₀ hs H
      (hH _ hp₀ hc₀) (Eventually.of_forall fun k => hH _ (hp k) (dUn k)) m
  have adh (i j' : Fin 3) :
      (∀ᶠ k in atTop, ContDiffAt ℝ ∞ (fun y => A k y i j') (H (q k, s k))) ∧
      ∀ m : ℕ, Tendsto (fun k => iteratedFDeriv ℝ m (fun y => A k y i j') (H (q k, s k)))
        atTop (𝓝 0) :=
    lSg P E t x ht hR L c j i j' K hK hKU sigma oO
      (fun k => (u k, H (q k, s k))) aAW
  have hlim := w76 psi lSy
    (fun k => (0, s k)) (0, s₀) (oK a) (oK b)
    A r w74 (Eventually.of_forall aad)
    (fun i j' => by simpa only [it1] using (adh i j').1)
    (fun m _ => w75 m)
    (fun m _ i j' => by simpa only [it1] using (adh i j').2 m)
  apply hlim.congr'
  filter_upwards [oO.eventually (eventually_ge_atTop j)] with k hk
  have fWr : (0 : ℝ) ∈ Icc (-L.exhaustion.time (sigma k)) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
  have htime : t (L.subsequence (sigma k)) + 0 / Q k ∈ Ico 0 E.flow.base.lifetime :=
    ((L.embedding (sigma k)).forward 0 fWr L.limit.base).property
  have hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F k) (L.exhaustion.space (sigma k)) :=
    (ase htime).contMDiff.comp_contMDiffOn
      ((L.embedding (sigma k)).aa6 0 fWr)
  let pref (y : n6) := ((chartAt E2 (q k)).symm y.1, y.2)
  let phi : n6 → L.limit.rS.carrier := coordinate ∘ pref
  have hpref : pref (0, s k) = (q k, s k) := by simp only [pref, hcenter]
  have it2 : phi (0, s k) = coordinate (q k, s k) := congrArg coordinate hpref
  have lSA : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate (pref (0, s k)) :=
    hpref.symm ▸ jU.contMDiffAt (hU.mem_nhds (hp k))
  have jw : ContMDiffAt 𝓘(ℝ, n6) (𝓡 3) ∞ phi (0, s k) :=
    lSA.comp (0, s k) (fWf (q k) (0, s k))
  have hyj : coordinate (q k, s k) ∈ L.exhaustion.space j := by
    have hy := (hKU (aAW k)).2
    rwa [(extChartAt (𝓡 3) c).left_inv (dUn k)] at hy
  have b0m := (fWf (q k) (0, s k)).continuousAt.preimage_mem_nhds
    (hU.mem_nhds (by
      change pref (0, s k) ∈ U
      rw [hpref]
      exact hp k))
  have it3 := jw.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds (it2.symm ▸ dUn k))
  have fWs := jw.continuousAt.preimage_mem_nhds
    ((L.exhaustion.ak0 (sigma k)).mem_nhds
      (it2.symm ▸ L.exhaustion.avu hk hyj))
  have acP : (fun y : n6 =>
      vh (fun z v w => Q k *
        oP (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k))
          (F k ∘ coordinate) z v w) (chartAt E2 (q k)) y a b -
      vh (oP (L.limit.flow.metric (u k)) coordinate)
        (chartAt E2 (q k)) y a b) =ᶠ[𝓝 (0, s k)]
      (fun y => ∑ i : Fin 3, ∑ j' : Fin 3, A k (psi k y) i j' *
        (fderiv ℝ (psi k) y (oK a)) i *
        (fderiv ℝ (psi k) y (oK b)) j') := by
    filter_upwards [b0m, it3, fWs] with y hyU hyC hyF
    have hco := jU.contMDiffAt (hU.mem_nhds hyU)
    have hfo := hF.contMDiffAt ((L.exhaustion.ak0 (sigma k)).mem_nhds hyF)
    have fO := jRs
      (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k)) (F k) coordinate
      (q k) c y a b hyC hfo hco
    have kJ := jRs
      (L.limit.flow.metric (u k)) id coordinate (q k) c y a b hyC contMDiffAt_id hco
    have hcoef (i j' : Fin 3) : A k (psi k y) i j' =
        Q k * (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k)).c7
          (F k ∘ (extChartAt (𝓡 3) c).symm) (psi k y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j') -
        (L.limit.flow.metric (u k)).c7 (extChartAt (𝓡 3) c).symm (psi k y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j') := by
      have hinv : (extChartAt (𝓡 3) c).symm (psi k y) = phi y :=
        (extChartAt (𝓡 3) c).left_inv hyC
      have nT := ewH
        E.flow.base.flow L.limit.rS
        (t (L.subsequence (sigma k))) (Q k) (F k) c i j' (u k, psi k y)
        ((extChartAt (𝓡 3) c).map_source hyC) (hinv.symm ▸ hfo)
      exact congrArg (fun z : ℝ => z -
        (L.limit.flow.metric (u k)).c7 (extChartAt (𝓡 3) c).symm (psi k y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j')) nT
    change Q k * vh
      (oP (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k))
        (F k ∘ coordinate)) (chartAt E2 (q k)) y a b -
        vh
          (oP (L.limit.flow.metric (u k)) coordinate)
          (chartAt E2 (q k)) y a b = _
    refine (congrArg₂ (fun v w : ℝ => Q k * v - w) fO kJ).trans ?_
    simp_rw [hcoef]
    simp only [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      psi, H, Function.comp_def, id_eq]
    rfl
  exact ((acP.iteratedFDeriv ℝ r).eq_of_nhds).symm
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem gGw
    {X : Type*} [Qb X] [FirstCountableTopology X]
    {K : Set X} (hK : Qj K) {F : ℕ → X → ℝ} {G : X → ℝ}
    (hG : ContinuousOn G K)
    (hseq : ∀ sigma : ℕ → ℕ, Tendsto sigma atTop atTop →
      ∀ adQ : ℕ → X, (∀ k, adQ k ∈ K) → ∀ p ∈ K,
        Tendsto adQ atTop (𝓝 p) →
          Tendsto (fun k => F (sigma k) (adQ k)) atTop (𝓝 (G p)))
    {eta : ℝ} (jh : 0 < eta) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K, |F k p - G p| < eta := by
  by_contra hnot
  push Not at hnot
  choose k hk p hp hbad using hnot
  obtain ⟨z, hz, rho, jD, hlim⟩ := hK.tendsto_subseq hp
  have hindex : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hF := hseq (k ∘ rho) (hindex.comp jD.tendsto_atTop)
    (p ∘ rho) (fun n => hp (rho n)) z hz hlim
  have ars : Tendsto (p ∘ rho) atTop (𝓝[K] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun n => hp (rho n))⟩
  have hGl := (hG z hz).tendsto.comp ars
  have zL : Tendsto (fun n => |F (k (rho n)) (p (rho n)) - G (p (rho n))|)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, abs_zero] using (hF.sub hGl).abs
  exact (not_le.mpr jh) (ge_of_tendsto zL (Eventually.of_forall (fun n => hbad (rho n))))
theorem w6j (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p ∈ L.exhaustion.space j})
    (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ p ∈ K,
      |(E.flow.connection (t (L.subsequence k))).aF
          (((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
              ((extChartAt (𝓡 3) q).symm p)).val) /
                (afJ P E t x ht hR).scale (L.subsequence k) -
        (L.limit.flow.connection 0).aF ((extChartAt (𝓡 3) q).symm p)| < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have hscalar : Continuous (L.limit.flow.connection 0).aF :=
    (Proofs.M09.b1D P.curvature (L.limit.flow.connection 0)).continuous
  have lC : ContinuousOn (fun z => (L.limit.flow.connection 0).aF
      ((extChartAt (𝓡 3) q).symm z)) K :=
    hscalar.comp_continuousOn ((continuousOn_extChartAt_symm
      (show L.limit.carrier.carrier from q)).mono (fun _ hp => (hKU hp).1))
  obtain ⟨N, hN⟩ := gGw
    (F := fun k p => (E.flow.connection (t (L.subsequence k))).aF
      (((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
          ((extChartAt (𝓡 3) q).symm p)).val) /
            (afJ P E t x ht hR).scale (L.subsequence k)) hK lC
    (fun sigma oO adQ cfy p hp dlV =>
      w6k P E t x ht hR L q j K hK hKU
        sigma oO adQ cfy p hp dlV) jh
  exact ⟨max j N, le_max_left _ _, fun k hk => hN k ((le_max_right _ _).trans hk)⟩
theorem itU (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (j : ℕ) (K : Set L.limit.rS.carrier) (hK : IsCompact K)
    (hKU : K ⊆ L.exhaustion.space j) (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ y ∈ K,
      |(E.flow.connection (t (L.subsequence k))).aF
          (((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val) /
              (afJ P E t x ht hR).scale (L.subsequence k) -
        (L.limit.flow.connection 0).aF y| < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  let Good (k : ℕ) (y : L.limit.rS.carrier) :=
    |(E.flow.connection (t (L.subsequence k))).aF
        (((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val) /
            (afJ P E t x ht hR).scale (L.subsequence k) -
      (L.limit.flow.connection 0).aF y| < eta
  have hlocal : ∀ q ∈ K, ∃ W ∈ 𝓝 q, ∀ᶠ k in atTop, ∀ y ∈ W, Good k y := by
    intro q hq
    let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
    let V := c.target ∩ c.symm ⁻¹' L.exhaustion.space j
    have hV : IsOpen V := (continuousOn_extChartAt_symm
      (show L.limit.carrier.carrier from q)).isOpen_inter_preimage
        (isOpen_extChartAt_target (show L.limit.carrier.carrier from q))
        (L.exhaustion.ak0 j)
    have hqV : c q ∈ V := ⟨mem_extChartAt_target (show L.limit.carrier.carrier from q),
      (congrArg (fun z : L.limit.rS.carrier => z ∈ L.exhaustion.space j)
        (c.left_inv (mem_extChartAt_source (show L.limit.carrier.carrier from q)))).mpr
          (hKU hq)⟩
    obtain ⟨C, hC, hqC, hCV⟩ := exists_compact_between isCompact_singleton hV
      (singleton_subset_iff.mpr hqV)
    let W := c.source ∩ c ⁻¹' interior C
    have itV : c.source =
        (chartAt (EuclideanSpace ℝ (Fin 3)) (show L.limit.carrier.carrier from q)).source :=
      extChartAt_source (𝓡 3) (show L.limit.carrier.carrier from q)
    have bH6 : ContinuousOn c c.source := itV.symm ▸
      (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞)
        (x := (show L.limit.carrier.carrier from q))).continuousOn
    have hW : IsOpen W := bH6.isOpen_inter_preimage
      (isOpen_extChartAt_source (show L.limit.carrier.carrier from q)) isOpen_interior
    have hqW : q ∈ W :=
      ⟨mem_extChartAt_source (show L.limit.carrier.carrier from q), hqC (mem_singleton _)⟩
    obtain ⟨N, _, hN⟩ := w6j P E t x ht hR L q j C hC
      (fun z hz => hCV hz) eta jh
    refine ⟨W, hW.mem_nhds hqW, ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk y hy
    have acM := hN k hk (c y) (interior_subset hy.2)
    exact (congrArg (Good k) (c.left_inv hy.1)).mp acM
  have ae3 : ∀ᶠ k in atTop, ∀ y ∈ K, Good k y := by
    apply hK.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ y ∈ S, Good k y)
    · exact Eventually.of_forall (fun _ _ hy => hy.elim)
    · intro S T hST hT
      exact hT.mono (fun _ hk y hy => hk y (hST hy))
    · intro S T hS hT
      filter_upwards [hS, hT] with k hkS hkT y hy
      exact hy.elim (hkS y) (hkT y)
    · intro y hy
      obtain ⟨W, hWy, hW⟩ := hlocal y hy
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hWy, hW⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
  exact ⟨max j N, le_max_left _ _, fun k hk => hN k ((le_max_right _ _).trans hk)⟩
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem py5 (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j : ℕ)
    (K : Set V) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p ∈ L.exhaustion.space j})
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (adQ : ℕ → V) (cfy : ∀ k, adQ k ∈ K)
    (p : V) (hp : p ∈ K) (dlV : Tendsto adQ atTop (𝓝 p)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    let Q k := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
    let y k := ((L.embedding (sigma k)).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
        ((extChartAt (𝓡 3) q).symm (adQ k))).val
    let z := (extChartAt (𝓡 3) q).symm p
    Tendsto (fun k => aje (E.flow.metric (t (L.subsequence (sigma k))))
      (E.flow.connection (t (L.subsequence (sigma k)))) (y k) / (Q k * Real.sqrt (Q k)))
      atTop (𝓝 (aje (L.limit.flow.metric 0) (L.limit.flow.connection 0) z)) ∧
    Tendsto (fun k => ((E.flow.connection (t (L.subsequence (sigma k)))).laplacian
      (E.flow.connection (t (L.subsequence (sigma k)))).aF (y k) +
        2 * (E.flow.connection (t (L.subsequence (sigma k)))).z6 (y k)) / Q k ^ 2)
      atTop (𝓝 ((L.limit.flow.connection 0).laplacian
        (L.limit.flow.connection 0).aF z +
          2 * (L.limit.flow.connection 0).z6 z)) := by
  classical
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
  have hc (z : V) (hz : z ∈ c.target) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞)
      (show L.limit.carrier.carrier from q)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3)
          (show L.limit.carrier.carrier from q)).mem_nhds hz)
  have hci (z : V) (hz : z ∈ c.target) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm
        (I := 𝓡 3) (x := (show L.limit.carrier.carrier from q)) hz
  obtain ⟨g, D, hcoeff, _, awQ, ay2⟩ := py7
    (L.limit.flow.metric 0) (L.limit.flow.connection 0) c.symm
    (isOpen_extChartAt_target (show L.limit.carrier.carrier from q)) (hKU hp).1 hc hci
    (Proofs.M09.b1D P.curvature (L.limit.flow.connection 0) (c.symm p))
  let B (k : ℕ) (a b : Fin 3) (z : V) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
      (fun w => ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ w).val) q a b (0, z)
  let H (a b : Fin 3) (z : V) :=
    (L.limit.flow.metric 0).c7 c.symm z
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  let Q k := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
  let y k := ((L.embedding (sigma k)).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ (c.symm (adQ k))).val
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g' : RiemannianMetric 3 V, aO g',
        (∀ᶠ z in 𝓝 (adQ k), ∀ a b : Fin 3,
          gd.1.jd z (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) = B (sigma k) a b z) ∧
        aje gd.1 gd.2 (adQ k) =
          aje (E.flow.metric (t (L.subsequence (sigma k))))
            (E.flow.connection (t (L.subsequence (sigma k)))) (y k) /
              (Q k * Real.sqrt (Q k)) ∧
        gd.2.laplacian gd.2.aF (adQ k) + 2 * gd.2.z6 (adQ k) =
          ((E.flow.connection (t (L.subsequence (sigma k)))).laplacian
            (E.flow.connection (t (L.subsequence (sigma k)))).aF (y k) +
              2 * (E.flow.connection (t (L.subsequence (sigma k)))).z6 (y k)) /
                Q k ^ 2 := by
    filter_upwards [oO.eventually (eventually_ge_atTop j)] with k hk
    have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time (sigma k)) 0 :=
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
    obtain ⟨gk, Dk, hco, _, hgr, hev⟩ := w5p
      E.flow.base.flow (L.embedding (sigma k)) (L.exhaustion.ak0 (sigma k)) hzero
      ((L.embedding (sigma k)).forward 0 hzero L.limit.base).property q (hKU (cfy k)).1
      (L.exhaustion.avu hk (hKU (cfy k)).2)
    exact ⟨⟨gk, Dk⟩, hco, hgr, hev⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have eUt (a b : Fin 3) :
      (fun z => g.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p] H a b := by
    filter_upwards [hcoeff] with z hz
    exact congrArg (fun A : V →L[ℝ] V →L[ℝ] ℝ =>
      A (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) hz
  have qO (r : ℕ) : Tendsto
      (fun k => iteratedFDeriv ℝ r (gd k).1.jd (adQ k)) atTop
        (𝓝 (iteratedFDeriv ℝ r g.jd p)) := by
    apply jRm
    intro a b
    rw [(eUt a b).iteratedFDeriv ℝ r |>.self_of_nhds]
    have zL : Tendsto (fun k => iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k) -
        iteratedFDeriv ℝ r (H a b) (adQ k)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro eta jh
      obtain ⟨N, _, hN⟩ := gGx P E t x ht hR L q
        j r K hK hKU eta jh
      filter_upwards [oO.eventually (eventually_ge_atTop N)] with k hk
      have hnk := hN (sigma k) hk a b (adQ k) (cfy k)
      change ‖iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k) -
        iteratedFDeriv ℝ r (H a b) (adQ k)‖ < eta at hnk
      simpa only [dist_zero_right] using hnk
    have d7 := ((L.limit.flow.metric 0).apf
      (show L.limit.carrier.carrier from q)).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3)
          (show L.limit.carrier.carrier from q)).mem_nhds (hKU hp).1)
    have kJ : ContDiffAt ℝ ∞ (H a b) p :=
      (d7.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))).clm_apply
        (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    have oq := (kJ.continuousAt_iteratedFDeriv hr).tendsto.comp dlV
    have nQ : Tendsto (fun k => iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k)) atTop
        (𝓝 (iteratedFDeriv ℝ r (H a b) p)) := by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using zL.add oq
    apply nQ.congr'
    filter_upwards [hgd] with k hk
    have heq : (fun z => (gd k).1.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 (adQ k)] B (sigma k) a b :=
      hk.1.mono (fun z hz => hz a b)
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm
  have hgr := w6i (fun k => (gd k).2) D adQ p
    (fun r _ => qO r)
  have hev := w6u (fun k => (gd k).2) D adQ p
    (fun r _ => qO r)
  rw [awQ] at hgr
  rw [ay2] at hev
  exact ⟨hgr.congr' (hgd.mono (fun _ hk => hk.2.1)),
    hev.congr' (hgd.mono (fun _ hk => hk.2.2))⟩
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w8w
    (f : ℕ → n6 → V) (p : ℕ → n6)
    (v w : n6) (A : ℕ → V → Fin 3 → Fin 3 → ℝ) (r : ℕ)
    (hf : ∀ k, ContDiffAt ℝ ∞ (f k) (p k))
    (aO6 : akd (r + 1) f p)
    (hA : ∀ a b : Fin 3, ∀ᶠ k in atTop,
      ContDiffAt ℝ ∞ (fun y => A k y a b) (f k (p k)))
    (dEK : ∀ m ≤ r, ∀ a b : Fin 3,
      Tendsto (fun k => iteratedFDeriv ℝ m (fun y => A k y a b) (f k (p k))) atTop (𝓝 0)) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y : n6 =>
      ∑ a : Fin 3, ∑ b : Fin 3,
        A k (f k y) a b * (fderiv ℝ (f k) y v) a * (fderiv ℝ (f k) y w) b) (p k))
      atTop (𝓝 0) := by
  let C (v : n6) (a : Fin 3) (k : ℕ)
      (y : n6) := (fderiv ℝ (f k) y v) a
  have hC (v : n6) (a : Fin 3) (k : ℕ) :
      ContDiffAt ℝ ∞ (C v a k) (p k) :=
    (EuclideanSpace.proj a).contDiff.contDiffAt.comp (p k)
      (((hf k).fderiv_right (by simp)).clm_apply contDiffAt_const)
  have dUs (v : n6) (a : Fin 3) :
      akd r (C v a) p :=
    aO6.fderiv.clm (fun k => (hf k).fderiv_right (by simp))
      ((EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℝ V v))
  let H (k : ℕ) (a b : Fin 3) (y : n6) :=
    A k (f k y) a b * C v a k y * C w b k y
  have hH (a b : Fin 3) : ∀ᶠ k in atTop, ContDiffAt ℝ ∞ (H k a b) (p k) :=
    (hA a b).mono fun k hk =>
      ((hk.comp (p k) (hf k)).mul (hC v a k)).mul (hC w b k)
  have hlim (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r (H k a b) (p k)) atTop (𝓝 0) := by
    have hcomp (m : ℕ) (hm : m ≤ r) :
        Tendsto (fun k => iteratedFDeriv ℝ m (fun y => A k (f k y) a b) (p k))
          atTop (𝓝 0) :=
      lSO (aO6.b4F (by omega))
        (Eventually.of_forall hf) (hA a b) (fun j hj => dEK j (hj.trans hm) a b)
    have fO (m : ℕ) (hm : m ≤ r) :
        Tendsto (fun k => iteratedFDeriv ℝ m
          (fun y => A k (f k y) a b * C v a k y) (p k)) atTop (𝓝 0) :=
      it7 (ContinuousLinearMap.mul ℝ ℝ)
        (fun j hj => hcomp j (hj.trans hm)) ((dUs v a).b4F hm)
        ((hA a b).mono fun k hk => hk.comp (p k) (hf k))
        (Eventually.of_forall (hC v a))
    exact it7 (ContinuousLinearMap.mul ℝ ℝ)
      fO (dUs w b)
      ((hA a b).mono fun k hk => (hk.comp (p k) (hf k)).mul (hC v a k))
      (Eventually.of_forall (hC w b))
  have hsum := tendsto_finsetSum Finset.univ (fun a _ =>
    tendsto_finsetSum Finset.univ (fun b _ => hlim a b))
  simp only [Finset.sum_const_zero] at hsum
  apply hsum.congr'
  have bFk : ∀ᶠ k in atTop, ∀ a b : Fin 3, ContDiffAt ℝ ∞ (H k a b) (p k) :=
    eventually_all.mpr (fun a => eventually_all.mpr (fun b => hH a b))
  filter_upwards [bFk] with k hk
  symm
  change iteratedFDeriv ℝ r (fun y => ∑ a : Fin 3, ∑ b : Fin 3, H k a b y) (p k) = _
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  rw [iteratedFDeriv_fun_sum_apply (fun a _ =>
    (ContDiffAt.sum (fun b _ => hk a b)).of_le hr)]
  exact Finset.sum_congr rfl (fun a _ =>
    iteratedFDeriv_fun_sum_apply (fun b _ => (hk a b).of_le hr))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem xba (N : d9 g)
    (he : N.epsilon ≤ 1 / 24) {ι : Type*}
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (c : M) (lC : ∀ i, N.cO (q i, s i) ∈ (extChartAt (𝓡 3) c).source)
    (K : Set V) (hK : Qj K)
    (aAW : ∀ i, extChartAt (𝓡 3) c (N.cO (q i, s i)) ∈ K)
    (gB : RiemannianMetric 3 V)
    (jRJ : ∀ i, ∀ᶠ y in 𝓝 (extChartAt (𝓡 3) c (N.cO (q i, s i))),
      gB.jd y = N.scale⁻¹ ^ 2 •
        g.c7 (extChartAt (𝓡 3) c).symm y) :
    lN.akd (⌊N.epsilon⁻¹⌋₊ + 1)
      (fun i => extChartAt (𝓡 3) c ∘ N.cO ∘ lN.ak1 (q i))
      (fun i => lN.wP.symm (0, s i)) := by
  classical
  let p (i : ι) := lN.wP.symm (0, s i)
  let f (i : ι) := N.cO ∘ lN.ak1 (q i)
  let psi (i : ι) := extChartAt (𝓡 3) c ∘ f i
  have hcenter (i : ι) : lN.ak1 (q i) (p i) = (q i, s i) := by
    have hq := (chartAt (Qa ℝ (Fin 2)) (q i)).left_inv
      (mem_chart_source (Qa ℝ (Fin 2)) (q i))
    rw [lN.aLa] at hq
    simp only [lN.ak1, p, ContinuousLinearEquiv.apply_symm_apply, hq]
  have jRK (i : ι) : psi i (p i) =
      extChartAt (𝓡 3) c (N.cO (q i, s i)) := by
    change extChartAt (𝓡 3) c (N.cO (lN.ak1 (q i) (p i))) = _
    rw [hcenter]
  have hp (i : ι) : (lN.wP (p i)).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply] using hs i
  choose gA _D xbb using fun i =>
    N.w7P (q i) (hp i)
  have lTa : ∀ i, ∀ᶠ y in 𝓝 (p i),
      (gA i).jd y = N.scale⁻¹ ^ 2 • g.c7 (f i) y :=
    xbb
  have hfj (i : ι) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f i) (p i) :=
    (N.gGD (q i) (hp i)).1
  have pAm (i : ι) (y : V)
      (hy : (lN.wP y).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
      (hc : f i y ∈ (extChartAt (𝓡 3) c).source) : ContDiffAt ℝ ∞ (psi i) y := by
    have hc' : f i y ∈ (chartAt V c).source := by
      rwa [← extChartAt_source (I := 𝓡 3)]
    exact ((contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) hc').comp y
      (N.gGD (q i) hy).1).contDiffAt
  have pAn (i : ι) : f i (p i) ∈ (extChartAt (𝓡 3) c).source := by
    change N.cO (lN.ak1 (q i) (p i)) ∈ _
    rw [hcenter]
    exact lC i
  have lTb (i : ι) : ContDiffAt ℝ ∞ (psi i) (p i) :=
    pAm i (p i) (hp i) (pAn i)
  have iJ (i : ι) : ∀ᶠ y in 𝓝 (p i),
      (lN.wP y).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
        f i y ∈ (extChartAt (𝓡 3) c).source := by
    have ahM : ∀ᶠ y in 𝓝 (p i),
        (lN.wP y).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      (isOpen_Ioo.preimage
        (continuous_snd.comp lN.wP.continuous)).mem_nhds (hp i)
    exact ahM.and
      ((hfj i).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds (pAn i)))
  have hAj := N.w78 q s hs gA lTa
  have bka : Continuous gB.jd :=
    continuous_iff_continuousAt.mpr (fun y => (gB.afL y).continuousAt)
  obtain ⟨b, hb, daA⟩ := bVW hK bka.continuousOn
    (fun y _ v hv => gB.pos y v hv)
  let a := min (1 / 2 : ℝ) b
  have ha : 0 < a := lt_min (by norm_num) hb
  have bK8 (i : ι) (v : V) : a * ‖v‖ ^ 2 ≤ (gA i).jd (p i) v v := by
    rw [(lTa i).self_of_nhds]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (N.w7Q he (q i) (s i) (hs i) v)
  have bp7 (i : ι) (v : V) : a * ‖v‖ ^ 2 ≤ gB.jd (psi i (p i)) v v :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (daA _ ((jRK i).symm ▸ aAW i) v)
  have hBj : lN.akd ⌊N.epsilon⁻¹⌋₊
      (fun _ : ι => gB.jd) (fun i => psi i (p i)) := by
    intro r _
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (fun y _ =>
      ((gB.afL y).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top (a := (r : ℕ∞)))).continuousWithinAt)
    refine ⟨C, fun i => hC _ ?_⟩
    change psi i (p i) ∈ K
    rw [jRK]
    exact aAW i
  have hzero : ∃ C : ℝ, ∀ i, ‖psi i (p i)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
    refine ⟨C, fun i => hC _ ?_⟩
    change psi i (p i) ∈ K
    rw [jRK]
    exact aAW i
  have d7 (i : ι) : ∀ᶠ y in 𝓝 (p i), ∀ v w : V,
      gB.jd (psi i y) (fderiv ℝ (psi i) y v)
        (fderiv ℝ (psi i) y w) = (gA i).jd y v w := by
    have hB := (lTb i).continuousAt.tendsto.eventually
      ((jRK i).symm ▸ jRJ i)
    filter_upwards [iJ i, lTa i, hB] with y hy hAy hBy
    intro v w
    have hcy : f i y ∈ (chartAt V c).source := by
      rw [← extChartAt_source (I := 𝓡 3)]
      exact hy.2
    have hd := mfderiv_comp y
      ((contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) hcy).mdifferentiableAt (by simp))
      ((N.gGD (q i) hy.1).1.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    rw [hBy, hAy]
    change N.scale⁻¹ ^ 2 * g.c7 (extChartAt (𝓡 3) c).symm
      (extChartAt (𝓡 3) c (f i y)) (fderiv ℝ (psi i) y v) (fderiv ℝ (psi i) y w) =
      N.scale⁻¹ ^ 2 * g.inner (f i y) (mfderiv (𝓡 3) (𝓡 3) (f i) y v)
        (mfderiv (𝓡 3) (𝓡 3) (f i) y w)
    rw [show fderiv ℝ (psi i) y =
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c) (f i y)).comp
        (mfderiv (𝓡 3) (𝓡 3) (f i) y) from hd]
    exact congrArg (fun z : ℝ => N.scale⁻¹ ^ 2 * z)
      (g.pzb c hy.2 _ _)
  have hfloor : 1 ≤ ⌊N.epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    norm_num only [Nat.cast_one]
    rw [one_le_inv₀ N.epsilon_pos]
    linarith
  have horder : ⌊N.epsilon⁻¹⌋₊ - 1 + 1 = ⌊N.epsilon⁻¹⌋₊ := by omega
  have hbound := lN.w8d
    (n := ⌊N.epsilon⁻¹⌋₊ - 1)
    (fun i y => (gA i).afL y)
    (fun (_ : ι) y => gB.afL y)
    (fun i y => (gA i).akx y)
    (fun (_ : ι) y => gB.akx y)
    (fun (_ : ι) y v w => gB.symm y v w)
    (fun i => (iJ i).mono (fun y hy => pAm i y hy.1 hy.2))
    ha bK8 bp7 (horder.symm ▸ hAj) (horder.symm ▸ hBj) hzero d7
  have horder' : ⌊N.epsilon⁻¹⌋₊ - 1 + 2 = ⌊N.epsilon⁻¹⌋₊ + 1 := by omega
  exact horder' ▸ hbound
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem xb7 {theta epsilon : ℝ}
    (lX : theta < 1) (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ d : ℝ, 0 < d → d ≤ delta →
      ∀ t ∈ Icc (0 : ℝ) theta,
        ∀ (g : RiemannianMetric 3 cZ) (D : aO g)
          (x : cZ) (N : ah5 d⁻¹ x),
          acF d t (oP g N.coordinate) →
            let Q := D.aF x
            let c := (Real.sqrt Q)⁻¹
            1 / 2 < Q ∧ Q < 3 / (2 * (1 - theta)) ∧
              0 < c ∧ c < 2 ∧ c * epsilon⁻¹ ≤ d⁻¹ ∧ ⌊epsilon⁻¹⌋₊ ≤ ⌊d⁻¹⌋₊ := by
  obtain ⟨xb8, xb9, adh⟩ := lSW
    lX (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨min xb8 (epsilon / 4), lt_min xb9 (by positivity), ?_⟩
  intro d hd hdd t ht g D x N lZ
  obtain ⟨q, hq⟩ := N.brd
  have h := adh d hd (hdd.trans (min_le_left _ _)) t ht g D x N q lZ
  rw [hq] at h
  let Q := D.aF x
  let c := (Real.sqrt Q)⁻¹
  have hlo : -(1 / 2 : ℝ) < (1 - t) * Q - 1 := (abs_lt.mp h).1
  have hhi : (1 - t) * Q - 1 < 1 / 2 := (abs_lt.mp h).2
  have htone : t < 1 := ht.2.trans_lt lX
  have hQ : 0 < Q := by
    have hp : 0 < (1 - t) * Q := by linarith only [hlo]
    exact pos_of_mul_pos_right hp (sub_pos.mpr htone).le
  have dCO : 1 / 2 < Q := by
    have hmul : (1 - t) * Q ≤ Q := by nlinarith only [ht.1, hQ]
    linarith only [hmul, hlo]
  have gAP : Q < 3 / (2 * (1 - theta)) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr lX))).mpr
    have hmon := mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 1) hQ.le
    nlinarith only [hhi, hmon]
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hQ)
  have hunit : Q * c ^ 2 = 1 := by
    change Q * ((Real.sqrt Q)⁻¹) ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hQ.le, mul_inv_cancel₀ hQ.ne']
  have bAO : c < 2 := by
    have hmul := mul_lt_mul_of_pos_right dCO (sq_pos_of_pos hc)
    rw [hunit] at hmul
    nlinarith only [hmul, hc]
  have aZL : d ≤ epsilon / 4 := hdd.trans (min_le_right _ _)
  have uj : 4 * epsilon⁻¹ ≤ d⁻¹ := by
    have hh := inv_anti₀ hd aZL
    rw [inv_div] at hh
    simpa only [div_eq_mul_inv] using hh
  have bdi : 0 < epsilon⁻¹ := inv_pos.mpr he
  have aSS : c * epsilon⁻¹ ≤ d⁻¹ := by
    have hh := mul_lt_mul_of_pos_right bAO bdi
    linarith only [hh, uj, bdi]
  have horder : epsilon⁻¹ ≤ d⁻¹ := by linarith only [uj, bdi]
  exact ⟨dCO, gAP, hc, bAO, aSS, Nat.floor_mono horder⟩
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem pz1
    {theta : ℝ} (lX : theta < 1) (delta t : ℕ → ℝ)
    (g : ℕ → RiemannianMetric 3 cZ) (D : ∀ k, aO (g k))
    (x : ℕ → cZ) (N : ∀ k, ah5 (delta k)⁻¹ (x k))
    (hd : ∀ k, 0 < delta k) (ht : ∀ k, t k ∈ Icc 0 theta)
    (lZ : ∀ k, acF (delta k) (t k)
      (oP (g k) (N k).coordinate))
    (a6o : Tendsto delta atTop (𝓝 0)) :
    Tendsto (fun k => (1 - t k) * (D k).aF (x k)) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro eta jh
  obtain ⟨d, akF, adh⟩ := lSW lX jh
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (a6o.eventually (eventually_le_nhds akF))
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨q, hq⟩ := (N k).brd
  have h := adh (delta k) (hd k) (hn k hk) (t k) (ht k)
    (g k) (D k) (x k) (N k) q (lZ k)
  simpa only [Real.dist_eq, hq] using h
theorem w9t
    {theta : ℝ} (lX : theta < 1) (delta t : ℕ → ℝ)
    (g : ℕ → RiemannianMetric 3 cZ) (D : ∀ k, aO (g k))
    (x : ℕ → cZ) (N : ∀ k, ah5 (delta k)⁻¹ (x k))
    (hd : ∀ k, 0 < delta k) (ht : ∀ k, t k ∈ Icc 0 theta)
    (lZ : ∀ k, acF (delta k) (t k)
      (oP (g k) (N k).coordinate))
    (a6o : Tendsto delta atTop (𝓝 0)) {t₀ : ℝ} (ht₀ : t₀ < 1)
    (bOp : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun k => (D k).aF (x k)) atTop (𝓝 (1 / (1 - t₀))) := by
  have hnormal := pz1 lX delta t g D x N
    hd ht lZ a6o
  have hdiv := hnormal.div ((tendsto_const_nhds (x := (1 : ℝ))).sub bOp)
    (sub_pos.mpr ht₀).ne'
  apply hdiv.congr'
  apply Eventually.of_forall
  intro k
  exact mul_div_cancel_left₀ ((D k).aF (x k))
    (sub_pos.mpr ((ht k).2.trans_lt lX)).ne'
theorem jRD {theta t Q u : ℝ} (ht : t ∈ Icc 0 theta) (hQ : 0 < Q)
    (hu : u ∈ Icc (-t * Q) 0) :
    t + u / Q ∈ Icc 0 theta ∧
      Q * (1 - (t + u / Q)) - (1 - u) = (1 - t) * Q - 1 := by
  have hlo : -t ≤ u / Q := (le_div_iff₀ hQ).mpr (by nlinarith only [hu.1])
  have hhi : u / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2 hQ.le
  refine ⟨⟨by linarith only [hlo], by linarith only [hhi, ht.2]⟩, ?_⟩
  field_simp [hQ.ne']
  ring
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem xaU {g₀ : k5}
    (E : agj g₀) {theta eta : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime) (jh : 0 < eta) :
    ∃ K : Set cZ, Qj K ∧
      ∀ x ∉ K, ∀ t ∈ Icc 0 theta,
        |(1 - t) * (E.flow.connection t).aF x - 1| < eta := by
  have lS5 : theta < 1 := E.aNY ▸ lX.2
  obtain ⟨delta, hdelta, adh⟩ := lSW lS5 jh
  obtain ⟨A⟩ := E.asymptotic theta lX delta hdelta
  refine ⟨A.fk6, A.compact, ?_⟩
  intro x hx t ht
  obtain ⟨N, hN⟩ := A.patches x hx
  obtain ⟨q, hq⟩ := N.brd
  have acg : aiP delta (Icc 0 theta)
      (fun u => oP (E.flow.metric u) N.coordinate) := by
    simpa only [ev1, div_one, zero_add, one_mul] using hN
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := acg
  have hscalar := adh delta hdelta le_rfl t ht (E.flow.metric t)
    (E.flow.connection t) x N q ⟨hsmooth t ht, bound, hbound, nQ t ht⟩
  simpa only [hq] using hscalar
end PoincareMT.lN
end
