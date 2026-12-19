/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import PoincareCore.Part297
import PoincareCore.Part298
import PoincareCore.Part299
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContDiffAt
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => TangentSpace
local notation:max "Qh" => DifferentiableAt
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => IsCompact
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => ContMDiffOn
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => IntervalIntegrable
local notation:max "Qp" => HasDerivWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.nF
open PoincareMT.aaI PoincareMT.Proofs.nF.aUz iG
private abbrev CE := Qa ℝ (Fin 3)
private abbrev cb := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev cAO := aaT 3
local instance : Qd cAO := ContinuousLinearMap.toNormedAddCommGroup
local instance : Ql ℝ cAO := ContinuousLinearMap.toNormedSpace
private abbrev cAP := CE →L[ℝ] cAO
local instance : Qd cAP := ContinuousLinearMap.toNormedAddCommGroup
local instance : Ql ℝ cAP := ContinuousLinearMap.toNormedSpace
private abbrev dnL := CE →L[ℝ] cAP
local instance : Qd dnL := ContinuousLinearMap.toNormedAddCommGroup
local instance : Ql ℝ dnL := ContinuousLinearMap.toNormedSpace
private theorem vgd
    {F : CE → aaT 3} (hF : Qc ℝ ∞ F 0) (u v w z : CE) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => F x w z) y v) 0 u =
      fderiv ℝ (fderiv ℝ F) 0 u v w z := by
  have hF1 : ContDiffAt ℝ 1 F 0 := hF.of_le (by simp)
  have heq : (fun y => fderiv ℝ (fun x => F x w z) y v) =ᶠ[𝓝 0]
      (fun y => fderiv ℝ F y v w z) := by
    filter_upwards [hF1.eventually (by norm_num)] with y hy
    exact eto (hy.differentiableAt (by norm_num)) v w z
  have hDF : Qh ℝ (fderiv ℝ F) 0 :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [heq.fderiv_eq, eto
    (hDF.clm_apply (differentiableAt_const (c := v)))]
  rw [fderiv_clm_apply hDF (differentiableAt_const (c := v))]
  simp
private theorem oSJ
    (s : ℝ) {f : n6 → ℝ}
    (hf : Qh ℝ f (0, s)) (i : Fin 3) :
    fderiv ℝ (fun x => f (awU s x)) 0 (cb i) =
      fderiv ℝ f (0, s) (oK i) := by
  have hf' : Qh ℝ f (awU s 0) := by
    simpa only [cAM] using hf
  change fderiv ℝ (f ∘ awU s) 0 (cb i) = _
  rw [fderiv_comp 0 hf' (ePI s 0).differentiableAt,
    (ePI s 0).fderiv]
  simp only [ContinuousLinearMap.comp_apply, cAM,
    ContinuousLinearEquiv.coe_coe, c03]
private theorem vgf
    (s : ℝ) {f : n6 → ℝ}
    (hf : Qc ℝ ∞ f (0, s)) (i j : Fin 3) :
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
  have hdf : Qc ℝ ∞
      (fun p => fderiv ℝ f p (oK i)) (0, s) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact oSJ s (hdf.differentiableAt (by simp)) j
theorem vgg :
    ∃ L : ℝ, 0 < L ∧ ∀ (epsilon u : ℝ), 0 < epsilon →
      u ∈ Icc (-(1 / 2 : ℝ)) 0 →
      ∀ B : abl, acF epsilon u B →
      ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      2 ≤ ⌊epsilon⁻¹⌋₊ → ∀ F : CE → aaT 3,
      Qc ℝ ∞ F 0 →
      (∀ a b : Fin 3, (fun x => F x (cb a) (cb b)) =ᶠ[𝓝 (0 : CE)]
        (fun x => vh B
          (chartAt (Qa ℝ (Fin 2)) z.1)
          (awU z.2 x) a b)) →
      dist (aax F 0) (ePH u) ≤ L * epsilon := by
  obtain ⟨K, hK, hnorm⟩ := oSK
  obtain ⟨C, hC, kJ⟩ := vf0
  refine ⟨K * (9 + C), mul_pos hK (by positivity), ?_⟩
  intro epsilon u hepsilon hu B hB z hz horder F hF fOB
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let T := abt u c B 0
  let E := fun x => F x - etn u x
  have hE : Qc ℝ ∞ E 0 :=
    hF.sub (oSD u).contDiffAt
  have acP (a b : Fin 3) : (fun x => E x (cb a) (cb b)) =ᶠ[𝓝 (0 : CE)]
      (fun x => T (awU z.2 x) ![a, b]) := by
    filter_upwards [fOB a b] with x hx
    change F x (cb a) (cb b) - etn u x (cb a) (cb b) = _
    rw [hx, vf6 u z.1 z.2 x a b]
    rfl
  have hp : (0, z.2) ∈ c.target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    rw [← aLa z.1]
    exact c.map_source (mem_chart_source _ z.1)
  have hT (a : Fin 2 → Fin 3) : Qc ℝ ∞ (fun p => T p a) (0, z.2) :=
    (fhe
      (lt_of_le_of_lt hu.2 (by norm_num)) hB.1 z.1 0 a).contDiffAt
        ((c.open_target.prod isOpen_Ioo).mem_nhds hp)
  have oSL : 9 * epsilon ≤ (9 + C) * epsilon := by nlinarith
  have bpU : C * epsilon ≤ (9 + C) * epsilon := by nlinarith
  have hzero (a b : Fin 3) : |E 0 (cb a) (cb b)| ≤ (9 + C) * epsilon := by
    have heq : E 0 (cb a) (cb b) = T (awU z.2 0) ![a, b] :=
      (acP a b).self_of_nhds
    rw [heq, cAM]
    exact (jCJ (k := 0) hepsilon hu hB hz
      (by omega) (by omega) ![a, b]).trans oSL
  have fO (i a b : Fin 3) :
      |fderiv ℝ E 0 (cb i) (cb a) (cb b)| ≤ (9 + C) * epsilon := by
    rw [← eto (hE.differentiableAt (by simp)),
      (acP a b).fderiv_eq,
      oSJ z.2 ((hT ![a, b]).differentiableAt (by simp))]
    exact (vfZ hepsilon hu hB hz
      (by omega) ![a, b] i).trans oSL
  have bVN (j i a b : Fin 3) :
      |fderiv ℝ (fderiv ℝ E) 0 (cb j) (cb i) (cb a) (cb b)| ≤
        (9 + C) * epsilon := by
    have hder : (fun y => fderiv ℝ (fun x => E x (cb a) (cb b)) y (cb i))
        =ᶠ[𝓝 (0 : CE)] (fun y => fderiv ℝ
          (fun x => T (awU z.2 x) ![a, b]) y (cb i)) := by
      filter_upwards [(acP a b).fderiv (𝕜 := ℝ)] with y hy
      exact congrArg (fun L : CE →L[ℝ] ℝ => L (cb i)) hy
    rw [← vgd hE,
      hder.fderiv_eq, vgf z.2 (hT ![a, b]) i j]
    exact (kJ epsilon u hepsilon hu B hB z hz horder ![a, b] i j).trans bpU
  have hn := hnorm (aax E 0) ((9 + C) * epsilon)
    (mul_nonneg (by positivity) hepsilon.le) hzero fO bVN
  have hdiff : aax E 0 = aax F 0 - ePH u :=
    lou hF (oSD u).contDiffAt
  rw [dist_eq_norm, ← hdiff]
  simpa only [mul_assoc] using hn
theorem vgb :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (epsilon u : ℝ), 0 < epsilon → epsilon ≤ l8 →
        u ∈ Icc (-(1 / 2 : ℝ)) 0 →
        ∀ B : abl, acF epsilon u B →
        ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ∀ F : CE → aaT 3, Qc ℝ ∞ F 0 →
        (∀ a b : Fin 3, (fun x => F x (cb a) (cb b)) =ᶠ[𝓝 (0 : CE)]
          (fun x => vh B
            (chartAt (Qa ℝ (Fin 2)) z.1)
            (awU z.2 x) a b)) →
        ca7 (aax F 0) ≤ K := by
  obtain ⟨L, hL, nQ⟩ := vgg
  obtain ⟨eta, jh, K, hK, hbound⟩ := vga
  refine ⟨min (1 / 200) (eta / (2 * L)),
    lt_min (by norm_num) (by positivity), min_le_left _ _, K, hK, ?_⟩
  intro epsilon u hepsilon cQ hu B hB z hz F hF fOB
  have oQ : epsilon ≤ (1 / 200 : ℝ) := cQ.trans (min_le_left _ _)
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div, le_div_iff₀ hepsilon]
    norm_num
    linarith
  have hdist : L * epsilon < eta := by
    have h := cQ.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hL)).mp h
    nlinarith
  exact hbound u hu _ ((nQ epsilon u hepsilon hu B hB z hz horder F hF fOB).trans_lt
    hdist)
end PoincareMT.nF
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKh
open nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem lo5 (T : aKh g) {S : Set M}
    (hS : at2 T.iG.carrier S T.iG.cylinder.asu)
    (bqY : Disjoint T.cap.carrier S) :
    ∃ C : Set M, Qk C ∧ IsPreconnected C ∧ C ⊆ T.carrier ∧
      T.cap.carrier ⊆ interior C ∧ S ⊆ C ∧ frontier C ⊆ S := by
  classical
  let U : TopologicalSpace.Opens M := ⟨T.iG.carrier, T.iG.rO⟩
  let E := T.aJb.b1q
  let O : Set M := T.cap.carrier ∩ T.iG.carrier
  obtain ⟨φ, lo, hi, hlo, ifH, ifI, hhi, aaW, hfix⟩ :=
    T.iG.cylinder.etw (U := U) hS
  let h : M → ℝ := fun x => if T.aJb_side then
    -bkP φ x else bkP φ x
  have afe : Qi h T.iG.carrier := by
    cases hs : T.aJb_side
    · change ContinuousOn (fun x => if T.aJb_side then
        -bkP φ x else bkP φ x) T.iG.carrier
      rw [hs]
      change ContinuousOn (bkP φ) (U : Set M)
      exact etx φ
    · change ContinuousOn (fun x => if T.aJb_side then
        -bkP φ x else bkP φ x) T.iG.carrier
      rw [hs]
      change ContinuousOn (fun x => -bkP φ x) (U : Set M)
      exact (etx φ).neg
  have hzero (x : M) (hx : x ∈ T.iG.carrier) : h x = 0 ↔ x ∈ S := by
    simp only [h, cgw φ hx, amS]
    split_ifs <;> simpa only [neg_eq_zero, sub_eq_zero] using aaW ⟨x, hx⟩
  have nW (x : M) (hx : x ∈ T.iG.carrier)
      (ju : (T.iG.cylinder.inverse x).2 < lo) :
      if T.aJb_side then 0 < h x else h x < 0 := by
    have yA := hfix ⟨x, hx⟩ (Or.inl ju)
    have hh : (T.iG.cylinder.inverse x).2 < 1 / 2 := ju.trans ifH
    cases hs : T.aJb_side <;>
      simp [h, hs,
        cgw φ hx, amS, yA] <;> linarith
  have tW (x : M) (hx : x ∈ T.iG.carrier)
      (ju : hi < (T.iG.cylinder.inverse x).2) :
      if T.aJb_side then h x < 0 else 0 < h x := by
    have yA := hfix ⟨x, hx⟩ (Or.inr ju)
    have hh : 1 / 2 < (T.iG.cylinder.inverse x).2 := ifI.trans ju
    cases hs : T.aJb_side <;>
      simp [h, hs,
        cgw φ hx, amS, yA] <;> linarith
  have hST : S ⊆ T.iG.carrier := by
    obtain ⟨H, _, hH, hzero, _⟩ := hS
    rw [← hzero]
    exact (hH 0 (by simp)).2
  obtain ⟨a, ha, ha', vh3, lpa⟩ :=
    T.aJb.vh4 hS bqY
  have hconn : IsPreconnected O := by
    have hs : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
      isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
    let : Qn aZ := Subtype.connectedSpace hs
    let : Qn (Ioo (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Ioo zero_lt_one)
    let : Qn O := E.homeomorph.surjective.connectedSpace E.homeomorph.continuous
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hne : ∀ x ∈ O, h x ≠ 0 := by
    intro x hx heq
    exact disjoint_left.mp bqY hx.1 ((hzero x hx.2).mp heq)
  have aqD : ∃ x ∈ O, h x < 0 := by
    cases hs : T.aJb_side
    · obtain ⟨x, hx⟩ := T.iG.cylinder.c07 false (lt_min ha hlo)
        ((min_le_left a lo).trans_lt ha')
      have hx' := (T.iG.cylinder.aIl false (lt_min ha hlo)
        ((min_le_left a lo).trans_lt ha')).mp hx
      have hxa := (T.iG.cylinder.aIl false ha ha').mpr
        ⟨hx'.1, hx'.2.trans_le (min_le_left _ _)⟩
      have aLX : x ∈ T.cap.carrier := by
        apply lpa
        exact subset_closure (by simpa only [hs] using hxa)
      exact ⟨x, ⟨aLX, hx'.1⟩, by
        simpa [hs] using
          nW x hx'.1 (hx'.2.trans_le (min_le_right _ _))⟩
    · obtain ⟨x, hx⟩ := T.iG.cylinder.c07 true
        (ha.trans_le (le_max_left a hi)) (max_lt ha' hhi)
      have hx' := (T.iG.cylinder.aIl true
        (ha.trans_le (le_max_left a hi)) (max_lt ha' hhi)).mp hx
      have hxa := (T.iG.cylinder.aIl true ha ha').mpr
        ⟨hx'.1, (le_max_left _ _).trans_lt hx'.2⟩
      have aLX : x ∈ T.cap.carrier := by
        apply lpa
        exact subset_closure (by simpa only [hs] using hxa)
      exact ⟨x, ⟨aLX, hx'.1⟩, by
        simpa [hs] using
          tW x hx'.1 ((le_max_right _ _).trans_lt hx'.2)⟩
  have abH (x : M) (hx : x ∈ O) : h x < 0 :=
    hconn.gt_of_ne (afe.mono inter_subset_right) hne aqD hx
  let P := T.iG.carrier ∩ h ⁻¹' Ioi (0 : ℝ)
  have hP : IsOpen P := afe.isOpen_inter_preimage T.iG.rO isOpen_Ioi
  let C := T.carrier \ P
  have daI : T.cap.carrier ⊆ C := by
    intro x hx
    refine ⟨T.dbn hx, ?_⟩
    intro hxP
    exact (not_lt_of_ge (abH x ⟨hx, hxP.1⟩).le) hxP.2
  have hSC : S ⊆ C := by
    intro x hx
    refine ⟨T.iG_subset (hST hx), ?_⟩
    intro hxP
    have hz := (hzero x (hST hx)).mpr hx
    exact (ne_of_gt hxP.2) hz
  obtain ⟨q₀, hq₀, lpb, abY⟩ := T.vh2
  obtain ⟨q₁, _, vh5, vh6⟩ :=
    T.cap.oSa vh3 lpa
  let q := max q₀ q₁
  have hq : 0 < q := hq₀.trans_le (le_max_left _ _)
  have hqL : q < T.cap.epsilon⁻¹ := max_lt lpb vh5
  let W := closure (T.cap.vQ ∪ T.cap.j9.region (-T.cap.epsilon⁻¹) q)
  obtain ⟨_, biE, dma⟩ := T.cap.gyl
    ((neg_neg_of_pos (inv_pos.mpr T.cap.epsilon_pos)).trans hq) hqL
  have vh7 : T.cap.vQ ∪ T.cap.j9.region (-T.cap.epsilon⁻¹) q₀ ⊆ W := by
    rintro x (hx | hx)
    · exact subset_closure (Or.inl hx)
    · exact subset_closure (Or.inr ⟨hx.1, hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩)
  have oTv : T.iG.cylinder.tail T.aJb_side a ⊆ W := by
    intro x hx
    rcases vh6 (subset_closure hx) with aj8 | arW
    · exact subset_closure (Or.inl aj8)
    · exact subset_closure (Or.inr
        ⟨arW.1, arW.2.1, arW.2.2.trans_le (le_max_right _ _)⟩)
  have oTw {x : M} (hx : x ∈ T.carrier) (hxW : x ∉ W) : x ∈ T.iG.carrier :=
    abY ⟨hx, fun hh => hxW (vh7 hh)⟩
  have hcompact : Qk C := by
    have hbounded : ∃ l r : ℝ, 0 < l ∧ r < 1 ∧
        C ⊆ W ∪ T.iG.cylinder.bTj l r := by
      cases hs : T.aJb_side
      · refine ⟨a, hi, ha, hhi, ?_⟩
        intro x hx
        by_cases hxW : x ∈ W
        · exact Or.inl hxW
        · have hxT := oTw hx.1 hxW
          have hax : a ≤ (T.iG.cylinder.inverse x).2 := by
            by_contra hh
            apply hxW
            apply oTv
            simpa only [hs] using (T.iG.cylinder.aIl false ha ha').mpr
              ⟨hxT, lt_of_not_ge hh⟩
          have bn4 : (T.iG.cylinder.inverse x).2 ≤ hi := by
            by_contra hh
            apply hx.2
            refine ⟨hxT, ?_⟩
            simpa [hs] using tW x hxT (lt_of_not_ge hh)
          exact Or.inr ((T.iG.cylinder.b1o ha hhi).mpr ⟨hxT, hax, bn4⟩)
      · refine ⟨lo, a, hlo, ha', ?_⟩
        intro x hx
        by_cases hxW : x ∈ W
        · exact Or.inl hxW
        · have hxT := oTw hx.1 hxW
          have hxa : (T.iG.cylinder.inverse x).2 ≤ a := by
            by_contra hh
            apply hxW
            apply oTv
            simpa only [hs] using (T.iG.cylinder.aIl true ha ha').mpr
              ⟨hxT, lt_of_not_ge hh⟩
          have vh8 : lo ≤ (T.iG.cylinder.inverse x).2 := by
            by_contra hh
            apply hx.2
            refine ⟨hxT, ?_⟩
            simpa [hs] using nW x hxT (lt_of_not_ge hh)
          exact Or.inr ((T.iG.cylinder.b1o hlo ha').mpr ⟨hxT, vh8, hxa⟩)
    obtain ⟨l, r, hl, hr, w7⟩ := hbounded
    have adr : W ∪ T.iG.cylinder.bTj l r ⊆ T.carrier :=
      union_subset (dma.trans T.dbn)
        ((T.iG.cylinder.gyy hl hr).trans T.iG_subset)
    have heq : C = (W ∪ T.iG.cylinder.bTj l r) \ P := by
      apply Subset.antisymm
      · intro x hx
        exact ⟨w7 hx, hx.2⟩
      · intro x hx
        exact ⟨adr hx.1, hx.2⟩
    rw [heq]
    exact (biE.union (T.iG.cylinder.etu hl hr)).diff hP
  have oTx : T.cap.carrier ⊆ interior C :=
    interior_maximal daI T.cap.rO
  let Half := T.iG.carrier ∩ h ⁻¹' Iic (0 : ℝ)
  have dBV : IsPreconnected Half := by
    cases hs : T.aJb_side
    · have hpc : IsPreconnected {x : U | amS φ x ≤ 0} := by
        rw [← lpc φ]
        exact (lpd φ).closure
      have himage := hpc.image (Subtype.val : U → M) continuous_subtype_val.continuousOn
      convert himage using 1
      ext x
      constructor
      · intro hx
        refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
        have a7N : h x ≤ 0 := hx.2
        simpa [h, hs, cgw φ hx.1] using a7N
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.property, ?_⟩
        change h (x : M) ≤ 0
        simpa [h, hs, cgw φ x.property] using hx
    · have hpc : IsPreconnected {x : U | 0 ≤ amS φ x} := by
        rw [← lpe φ]
        exact (lpf φ).closure
      have himage := hpc.image (Subtype.val : U → M) continuous_subtype_val.continuousOn
      convert himage using 1
      ext x
      constructor
      · intro hx
        refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
        have a7N : h x ≤ 0 := hx.2
        simpa [h, hs, cgw φ hx.1] using a7N
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.property, ?_⟩
        change h (x : M) ≤ 0
        simpa [h, hs, cgw φ x.property] using hx
  have aLJ : C = T.cap.carrier ∪ Half := by
    ext x
    constructor
    · intro hx
      by_cases aLX : x ∈ T.cap.carrier
      · exact Or.inl aLX
      · have hxT : x ∈ T.iG.carrier := by
          have hxU := hx.1
          rw [T.aCZ_union] at hxU
          exact hxU.resolve_left aLX
        have hn : h x ≤ 0 := le_of_not_gt (fun hh => hx.2 ⟨hxT, hh⟩)
        exact Or.inr ⟨hxT, hn⟩
    · rintro (aLX | oTy)
      · exact daI aLX
      · refine ⟨T.iG_subset oTy.1, ?_⟩
        intro hxP
        have hn : h x ≤ 0 := oTy.2
        have hp : 0 < h x := hxP.2
        exact (not_lt_of_ge hn) hp
  have fgw : IsPreconnected C := by
    rw [aLJ]
    obtain ⟨x, xQ, hxneg⟩ := aqD
    exact IsPreconnected.union' ⟨x, xQ.1, xQ.2, hxneg.le⟩
      T.cap.c06 dBV
  refine ⟨C, hcompact, fgw, sdiff_subset, oTx, hSC, ?_⟩
  intro x ag8
  have hxC : x ∈ C := hcompact.isClosed.frontier_subset ag8
  have hxU := hxC.1
  have hxnot : x ∉ interior C := ag8.2
  by_cases aLX : x ∈ T.cap.carrier
  · exact False.elim (hxnot (oTx aLX))
  · have hxT : x ∈ T.iG.carrier := by
      rw [T.aCZ_union] at hxU
      exact hxU.resolve_left aLX
    have atw : h x ≤ 0 := le_of_not_gt (fun hh => hxC.2 ⟨hxT, hh⟩)
    by_cases hz : h x = 0
    · exact (hzero x hxT).mp hz
    · have hlt : h x < 0 := lt_of_le_of_ne atw hz
      let V := T.iG.carrier ∩ h ⁻¹' Iio (0 : ℝ)
      have hV : IsOpen V := afe.isOpen_inter_preimage T.iG.rO isOpen_Iio
      have hVC : V ⊆ C := by
        intro y hy
        refine ⟨T.iG_subset hy.1, ?_⟩
        intro hyP
        have hn : h y < 0 := hy.2
        have hp : 0 < h y := hyP.2
        exact (not_lt_of_ge hn.le) hp
      exact False.elim (hxnot (interior_maximal hVC hV ⟨hxT, hlt⟩))
theorem vh9 (T : aKh g) {S : Set M}
    (hS : at2 T.iG.carrier S T.iG.cylinder.asu)
    (bqY : Disjoint T.cap.carrier S) :
    ∃ C : Set M, Qk C ∧ C ⊆ T.carrier ∧
      T.cap.carrier ⊆ interior C ∧ S ⊆ C ∧ frontier C ⊆ S := by
  obtain ⟨C, hC, _, hCU, hcap, hS', cW⟩ :=
    T.lo5 hS bqY
  exact ⟨C, hC, hCU, hcap, hS', cW⟩
end PoincareMT.aKh
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ae2
open nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] {U : TopologicalSpace.Opens M}
private theorem lsF (T : ae2 (U : Set M)) (x : U) :
    ((T.homeomorph.symm x).2 : ℝ) = (T.inverse x).2 := by
  have jU : T.coordinate
      ((T.homeomorph.symm x).1, ((T.homeomorph.symm x).2 : ℝ)) = x := by
    rw [← T.aLn]
    exact congrArg Subtype.val (T.homeomorph.apply_symm_apply x)
  have hh := T.tA
    (show ((T.homeomorph.symm x).1, ((T.homeomorph.symm x).2 : ℝ)) ∈
      univ ×ˢ Ioo (0 : ℝ) 1 from ⟨mem_univ _, (T.homeomorph.symm x).2.property⟩)
  rw [jU] at hh
  exact (congrArg Prod.snd hh).symm
theorem vtl
    (T : ae2 (U : Set M)) {S P : Set M}
    (hS : at2 (U : Set M) S T.asu)
    (hP : IsConnected P) (hPU : P ⊆ (U : Set M) \ S)
    (xO : ∀ x ∈ P, connectedComponentIn Sᶜ x = P) :
    ∃ T' : ae2 (U : Set M),
      T'.asu = S ∧ P = T'.tail true (1 / 2) := by
  obtain ⟨A, hA⟩ := T.vtm hS
  have hzero (x : U) : amS A.homeomorph.symm x = 0 ↔ x.val ∈ S := by
    rw [amS, lsF, sub_eq_zero]
    exact (A.ihc x.property).symm.trans (by rw [hA])
  have bkK (x : M) (hx : x ∈ P) :
      connectedComponentIn ((U : Set M) \ S) x = P := by
    apply Subset.antisymm
    · exact (connectedComponentIn_mono x (fun _ hy => hy.2)).trans_eq (xO x hx)
    · exact hP.isPreconnected.subset_connectedComponentIn hx hPU
  rcases lsG A.homeomorph.symm hzero hP hPU bkK
    with hn | hp
  · obtain ⟨R, _hc, hv, hm⟩ := A.vtn
    refine ⟨R, hm.trans hA, ?_⟩
    have kF (x : U) : (1 / 2 : ℝ) < (R.inverse x).2 ↔ x.val ∈ P := by
      have hh : (A.inverse x).2 < 1 / 2 ↔ x.val ∈ P := by
        have hh := hn x
        change ((A.homeomorph.symm x).2 : ℝ) - 1 / 2 < 0 ↔ x.val ∈ P at hh
        rwa [lsF A x, sub_neg] at hh
      rw [hv]
      change 1 / 2 < 1 - (A.inverse x).2 ↔ x.val ∈ P
      exact (by constructor <;> intro h <;> linarith :
        (1 / 2 : ℝ) < 1 - (A.inverse x).2 ↔ (A.inverse x).2 < 1 / 2).trans hh
    ext x
    rw [R.aIl true (by norm_num) (by norm_num)]
    exact ⟨fun hx => ⟨(hPU hx).1, (kF ⟨x, (hPU hx).1⟩).mpr hx⟩,
      fun hx => (kF ⟨x, hx.1⟩).mp hx.2⟩
  · refine ⟨A, hA, ?_⟩
    have kF (x : U) : (1 / 2 : ℝ) < (A.inverse x).2 ↔ x.val ∈ P := by
      have hh := hp x
      change 0 < ((A.homeomorph.symm x).2 : ℝ) - 1 / 2 ↔ x.val ∈ P at hh
      rwa [lsF A x, sub_pos] at hh
    ext x
    rw [A.aIl true (by norm_num) (by norm_num)]
    exact ⟨fun hx => ⟨(hPU hx).1, (kF ⟨x, (hPU hx).1⟩).mpr hx⟩,
      fun hx => (kF ⟨x, hx.1⟩).mp hx.2⟩
end PoincareMT.ae2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology InnerProductSpace
namespace PoincareMT.nF.iG
open PoincareMT.aaI PoincareMT.Proofs.nF.aUz
private abbrev CE := Qa ℝ (Fin 3)
private abbrev cb := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev cAO := aaT 3
local instance : Qd cAO := ContinuousLinearMap.toNormedAddCommGroup
local instance : Ql ℝ cAO := ContinuousLinearMap.toNormedSpace
private abbrev cAP := CE →L[ℝ] cAO
local instance : Qd cAP := ContinuousLinearMap.toNormedAddCommGroup
local instance : Ql ℝ cAP := ContinuousLinearMap.toNormedSpace
private abbrev dnL := CE →L[ℝ] cAP
local instance : Qd dnL := ContinuousLinearMap.toNormedAddCommGroup
local instance : Ql ℝ dnL := ContinuousLinearMap.toNormedSpace
private theorem vtQ (x v w : CE) :
    cgs x v w =
      2 * bkL (a6M x) *
        inner ℝ (a6M v) (a6M w) +
      etm v * etm w := by
  rw [ifu]
  rfl
theorem oWQ (x u v w : CE) :
    fderiv ℝ cgs x u v w =
      2 * (-64 / (‖a6M x‖ ^ 2 + 4) ^ 3) *
        inner ℝ (a6M x) (a6M u) *
        inner ℝ (a6M v) (a6M w) := by
  rw [← eto
    (fOA.differentiable (by simp) x)]
  simp_rw [vtQ]
  have hc := (oSt
    (a6M x)).comp x a6M.hasFDerivAt
  have h := (((hc.const_mul 2).mul_const
    (inner ℝ (a6M v) (a6M w))).add_const
    (etm v * etm w))
  have heq := congrArg (fun L : CE →L[ℝ] ℝ => L u) h.fderiv
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul] at heq
  exact heq.trans (by ring)
theorem oWR : cIA.2.1 = 0 := by
  ext u v w
  change fderiv ℝ cgs 0 u v w = 0
  rw [oWQ]
  simp
theorem vtR (u v w z : CE) :
    cIA.2.2 u v w z =
      -2 * inner ℝ (a6M u) (a6M v) *
        inner ℝ (a6M w) (a6M z) := by
  have hB := fOA.contDiffAt (x := (0 : CE))
  have hD : Qh ℝ (fderiv ℝ cgs) 0 :=
    (hB.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have heval :
      fderiv ℝ (fun y => fderiv ℝ cgs y v w z) 0 u =
        cIA.2.2 u v w z := by
    rw [fderiv_clm_apply
      ((hD.clm_apply (differentiableAt_const (c := v))).clm_apply
        (differentiableAt_const (c := w))) (differentiableAt_const (c := z)),
      fderiv_clm_apply (hD.clm_apply (differentiableAt_const (c := v)))
        (differentiableAt_const (c := w)),
      fderiv_clm_apply hD (differentiableAt_const (c := v))]
    simp [cIA, aax]
  rw [← heval]
  simp_rw [oWQ]
  let f : CE → ℝ := fun x =>
    2 * (-64 / (‖a6M x‖ ^ 2 + 4) ^ 3)
  have vtS : ContDiff ℝ ∞
      (fun x : CE => (‖a6M x‖ ^ 2 + 4) ^ 3) :=
    (((contDiff_norm_sq ℝ).comp a6M.contDiff).add
      contDiff_const).pow 3
  have hden := vtS.differentiable (by simp) (0 : CE)
  have hden0 : (‖a6M (0 : CE)‖ ^ 2 + 4) ^ 3 ≠ 0 := by
    norm_num
  have vtT : Qh ℝ
      (fun x : CE => ((‖a6M x‖ ^ 2 + 4) ^ 3)⁻¹) 0 :=
    hden.fun_inv hden0
  have hf : Qh ℝ f 0 := by
    have h := (vtT.const_mul (-64)).const_mul 2
    simpa only [f, div_eq_mul_inv] using h
  have hi := a6M.hasFDerivAt.inner ℝ
    (hasFDerivAt_const (a6M v) (0 : CE))
  have hh := ((hf.hasFDerivAt.mul hi).mul_const
    (inner ℝ (a6M w) (a6M z))).fderiv
  have heq := congrArg (fun L : CE →L[ℝ] ℝ => L u) hh
  norm_num [f] at heq
  convert heq using 1
  ring
private theorem vtU (v w : CE) :
    cgs 0 v w =
      2 * (v 0 * w 0 + v 1 * w 1) + v 2 * w 2 := by
  rw [ifu,
    fhh v, fhh w]
  norm_num [bkL, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, mul_comm]
theorem vtV (i j : Fin 3) :
    EuclideanSpace.proj j (cIA.1.inverse (EuclideanSpace.proj i)) =
      if i = j then (a6L 0 i)⁻¹ else 0 := by
  have h := congrArg (fun L : CE →L[ℝ] ℝ => L (cb j))
    (lsT.self_apply_inverse
      (EuclideanSpace.proj i))
  let v : CE := (cgs 0).inverse (EuclideanSpace.proj i)
  change cgs 0 v (cb j) = (cb j) i at h
  rw [vtU] at h
  change v j = _
  fin_cases i <;> fin_cases j <;>
    norm_num [cb, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      a6L, Fin.ext_iff] at h ⊢
  · change v 0 = (1 / 2 : ℝ)
    linarith only [h]
  · change v 1 = 0
    linarith only [h]
  · change v 2 = 0
    linarith only [h]
  · change v 0 = 0
    linarith only [h]
  · change v 1 = (1 / 2 : ℝ)
    linarith only [h]
  · change v 2 = 0
    linarith only [h]
  · change v 0 = 0
    linarith only [h]
  · change v 1 = 0
    linarith only [h]
  · change v 2 = 1
    exact h
private theorem vtW (u v : CE) :
    aKk cIA u v = 0 := by
  simp [aKk, oWR, asL]
theorem vtX (u w v z : CE) :
    aY3 cIA u w v z =
      2 * (inner ℝ (a6M u) (a6M v) *
        inner ℝ (a6M w) (a6M z) -
      inner ℝ (a6M u) (a6M z) *
        inner ℝ (a6M w) (a6M v)) := by
  simp only [aY3, oWR,
    vtW, vtR,
    zero_apply, map_zero, neg_zero, add_zero, sub_zero]
  ring
theorem vtY (u v : CE) :
    byo cIA u v =
      inner ℝ (a6M u) (a6M v) := by
  have hcb (i : Fin 3) : a6M (cb i) =
      (oK i).1 := by
    change (avt (cb i)).1 = _
    rw [c03]
  simp only [byo, vtV,
    vtX, hcb]
  norm_num [Fin.sum_univ_three, a6L, oK,
    Matrix.cons_val_two, Fin.isValue,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring
end PoincareMT.nF.iG
end
end
section
open Set
open scoped Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
theorem gyF
    {U S : Set M} {h : M → ℝ} (hh : Qi h U)
    (hzero : ∀ x ∈ U, h x = 0 ↔ x ∈ S)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qi γ (Icc a b)) (hγU : MapsTo γ (Icc a b) U)
    (ha : h (γ a) < 0) (hb : 0 < h (γ b)) :
    ∃ t ∈ Ioo a b, γ t ∈ S := by
  have ju : Qi (fun t => h (γ t)) (Icc a b) := hh.comp hγ hγU
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab ju ⟨ha.le, hb.le⟩
  have hat : a < t := lt_of_le_of_ne ht.1 (by
    intro he
    subst t
    exact (ne_of_lt ha) heq)
  have htb : t < b := lt_of_le_of_ne ht.2 (by
    intro he
    subst t
    exact (ne_of_gt hb) heq)
  exact ⟨t, ⟨hat, htb⟩, (hzero (γ t) (hγU ht)).mp heq⟩
theorem lo2
    {U S : Set M} {h : M → ℝ} (hh : Qi h U)
    (hzero : ∀ x ∈ U, h x = 0 ↔ x ∈ S)
    {γ : ℝ → M} {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hγ : Qi γ (Icc a b)) (hγU : MapsTo γ (Icc a b) U)
    (ht : h (γ t) < 0) (hb : 0 < h (γ b)) :
    ∃ d ∈ Ioo t b, γ d ∈ S := by
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc hat le_rfl
  exact gyF hh hzero htb
    (hγ.mono hsub) (fun _ hs => hγU (hsub hs)) ht hb
theorem lo3
    {U S : Set M} {h : M → ℝ} (hh : Qi h U)
    (hzero : ∀ x ∈ U, h x = 0 ↔ x ∈ S)
    {γ : ℝ → M} {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hγ : Qi γ (Icc a b)) (hγU : MapsTo γ (Icc a b) U)
    (ha : h (γ a) < 0) (ht : 0 < h (γ t)) :
    ∃ c ∈ Ioo a t, γ c ∈ S := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl htb
  exact gyF hh hzero hat
    (hγ.mono hsub) (fun _ hs => hγU (hsub hs)) ha ht
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI
theorem c0X
    {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) (D : aO g) :
    N.scale ^ 2 * D.aF N.center = 1 := by
  have jg : N.scale ^ 2 = (N.connection.aF N.center)⁻¹ := by
    rw [N.aye,
      ← Real.rpow_mul_natCast N.aiy.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  rw [← N.connection.d8o D N.center, jg]
  exact inv_mul_cancel₀ N.aiy.ne'
private theorem vto {delta : ℝ} (hdelta : 0 < delta) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g) (N : d9 g),
        N.epsilon ≤ l8 → ∀ x ∈ N.carrier,
          |N.scale ^ 2 * D.aF x - aFc cIA| <
            delta := by
  obtain ⟨L, hL, nQ⟩ := oWF.{u}
  obtain ⟨eta, jh, hmod⟩ := vtp hdelta
  let l8 := min (1 / 200 : ℝ) (eta / (2 * L))
  have aIk : 0 < l8 := lt_min (by norm_num)
    (div_pos jh (mul_pos (by norm_num) hL))
  refine ⟨l8, aIk, min_le_left _ _, ?_⟩
  intro M _ _ _ _ g D N cQ x hx
  have horder : 2 ≤ ⌊N.epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div, le_div_iff₀ N.epsilon_pos]
    norm_num
    linarith [N.aiJ]
  have hdist : L * N.epsilon < eta := by
    have h := cQ.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hL)).mp h
    nlinarith
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  have h := hmod _ ((nQ M g N horder z hz).trans_lt hdist)
  rw [vtq N D z.1 hz,
    N.aif hx] at h
  exact h
theorem fhs {delta : ℝ} (hdelta : 0 < delta) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g) (N : d9 g),
        N.epsilon ≤ l8 → ∀ x ∈ N.carrier,
          |N.scale ^ 2 * D.aF x - 1| < delta := by
  obtain ⟨l8, hpos, cQ, lZ⟩ :=
    vto.{u} (delta := delta / 2) (by positivity)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ g D N hepsilon x hx
  have hc := lZ M g D N hepsilon N.center
    (N.abQ N.aay)
  rw [c0X N D] at hc
  calc
    |N.scale ^ 2 * D.aF x - 1| ≤
        |N.scale ^ 2 * D.aF x - aFc cIA| +
          |aFc cIA - 1| := abs_sub_le _ _ _
    _ < delta / 2 + delta / 2 :=
      add_lt_add (lZ M g D N hepsilon x hx) (by simpa only [abs_sub_comm] using hc)
    _ = delta := by ring
theorem cIg :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g) (N : d9 g),
        N.epsilon ≤ l8 → ∀ x ∈ N.carrier, ∀ y ∈ N.carrier,
          D.aF x ≤ 2 * D.aF y := by
  obtain ⟨l8, hpos, cQ, lZ⟩ :=
    fhs.{u} (delta := 1 / 4) (by norm_num)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ g D N hepsilon x hx y hy
  have hx' := abs_lt.mp (lZ M g D N hepsilon x hx)
  have hy' := abs_lt.mp (lZ M g D N hepsilon y hy)
  apply (mul_le_mul_iff_right₀ (pow_pos N.iO 2)).mp
  nlinarith only [hx'.2, hy'.1]
end PoincareMT.nF.iG
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [Qn M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vwa
    (N : d9 g) (hsep : N.IsSeparating) {X : Set M}
    (hNX : N.carrier ⊆ X) (hX : IsPreconnected Xᶜ) :
    ∃ P : Set M, IsOpen P ∧ IsConnected P ∧ P ⊆ X \ N.lK ∧
      frontier P = N.lK ∧ closure P = P ∪ N.lK ∧
      (∀ x ∈ P, connectedComponentIn N.lKᶜ x = P) ∧
      (N.avK (fun _ => 0) ⊆ P ∨ N.aOA (fun _ => 0) ⊆ P) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have hzero : ∀ q : aZ, (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    fun _ => ⟨neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  obtain ⟨a, ha⟩ := (N.eP2 _ continuous_const hzero).nonempty
  obtain ⟨b, hb⟩ := (N.fO0 _ continuous_const hzero).nonempty
  obtain ⟨ho0, ho1, hc0, hc1, hd, hu, hf0, hf1, eNa, eNb, hbelow, habove⟩ :=
    N.jDp hsep ha hb
  have hsub : Xᶜ ⊆ connectedComponentIn N.lKᶜ a ∪
      connectedComponentIn N.lKᶜ b := by
    rw [hu]
    intro x hx hS
    exact hx (hNX (N.abQ hS))
  rcases hX.subset_or_subset ho0 ho1 hd hsub with kH | kH
  · refine ⟨connectedComponentIn N.lKᶜ b, ho1, hc1, ?_, hf1, eNb,
      fun _ hx => (connectedComponentIn_eq hx).symm, Or.inr habove⟩
    intro x hx
    refine ⟨?_, connectedComponentIn_subset _ _ hx⟩
    by_contra hnot
    exact Set.disjoint_left.mp hd (kH hnot) hx
  · refine ⟨connectedComponentIn N.lKᶜ a, ho0, hc0, ?_, hf0, eNa,
      fun _ hx => (connectedComponentIn_eq hx).symm, Or.inl hbelow⟩
    intro x hx
    refine ⟨?_, connectedComponentIn_subset _ _ hx⟩
    by_contra hnot
    exact Set.disjoint_left.mp hd hx (kH hnot)
theorem vlx
    (N : d9 g) (hsep : N.IsSeparating) {X : Set M}
    (hNX : N.carrier ⊆ X) (hX : IsPreconnected Xᶜ)
    (U : TopologicalSpace.Opens M) (T : ae2 (U : Set M))
    (hXU : X ⊆ U) (bvO : at2 (U : Set M)
      N.lK T.asu) :
    ∃ (P : Set M) (phi : U ≃ₜ (aZ × Ioo (0 : ℝ) 1)),
      IsOpen P ∧ IsConnected P ∧ P ⊆ X \ N.lK ∧
      frontier P = N.lK ∧ closure P = P ∪ N.lK ∧
      (∀ x ∈ P, connectedComponentIn N.lKᶜ x = P) ∧
      (N.avK (fun _ => 0) ⊆ P ∨ N.aOA (fun _ => 0) ⊆ P) ∧
      (∀ x : U, amS phi x = 0 ↔ x.val ∈ N.lK) ∧
      ((∀ x : U, amS phi x < 0 ↔ x.val ∈ P) ∨
        (∀ x : U, 0 < amS phi x ↔ x.val ∈ P)) := by
  obtain ⟨P, hPo, hPc, hPX, hPf, c1b, xO, ad6⟩ :=
    vwa N hsep hNX hX
  obtain ⟨phi, a, b, _ha, _ha', _hb, _hb', hzero, _htail⟩ :=
    T.etw bvO
  have hzero' (x : U) : amS phi x = 0 ↔ x.val ∈ N.lK := by
    rw [amS, sub_eq_zero]
    exact hzero x
  have hPU : P ⊆ (U : Set M) \ N.lK :=
    fun _ hx => ⟨hXU (hPX hx).1, (hPX hx).2⟩
  have lrg (x : M) (hx : x ∈ P) :
      connectedComponentIn ((U : Set M) \ N.lK) x = P := by
    apply Subset.antisymm
    · exact (connectedComponentIn_mono x (fun _ hy => hy.2)).trans_eq (xO x hx)
    · exact hPc.isPreconnected.subset_connectedComponentIn hx hPU
  exact ⟨P, phi, hPo, hPc, hPX, hPf, c1b, xO, ad6, hzero',
    lsG phi hzero' hPc hPU lrg⟩
end PoincareMT.nF
end
section
open Set
open scoped Topology
namespace PoincareMT.nF
variable {X : Type*} [Qb X]
theorem vjz
    (bhr a4p bhs : X ≃ₜ (aZ × Ioo (0 : ℝ) 1))
    (hCpos : ∀ x, amS a4p x = 0 → 0 < amS bhr x)
    (a8C : ∀ x, amS bhs x = 0 → 0 < amS bhr x)
    (hCH : ∀ x, amS a4p x = 0 → amS bhs x ≠ 0)
    (nW : ∃ x, amS bhr x < 0 ∧
      amS a4p x < 0 ∧ amS bhs x < 0)
    (tW : ∃ x, 0 < amS bhr x ∧
      0 < amS a4p x ∧ 0 < amS bhs x)
    {b q z p : X} (hb : amS bhr b = 0)
    (hq : amS a4p q = 0) (hz : amS bhs z = 0)
    {K P : Set X} (hK : IsPreconnected K) (hbK : b ∈ K) (hqK : q ∈ K)
    (cQK : ∀ x ∈ K, amS bhs x ≠ 0)
    (hP : IsPreconnected P) (hzP : z ∈ P) (hpP : p ∈ P)
    (ifN : ∀ x ∈ P, amS a4p x ≠ 0) :
    amS a4p b < 0 ∧ 0 < amS a4p p := by
  obtain ⟨l, hlS, hlC, hlH⟩ := nW
  obtain ⟨r, hrS, hrC, hrH⟩ := tW
  have hSC : ∀ x, amS bhr x = 0 →
      amS a4p x ≠ 0 := by
    intro x hxS hxC
    have h := hCpos x hxC
    rw [hxS] at h
    exact lt_irrefl _ h
  have hSH : ∀ x, amS bhr x = 0 →
      amS bhs x ≠ 0 := by
    intro x hxS hxH
    have h := a8C x hxH
    rw [hxS] at h
    exact lt_irrefl _ h
  have hbC : amS a4p b < 0 := by
    rcases gyA bhr a4p hSC
      ⟨l, hlS, hlC⟩ ⟨r, hrS, hrC⟩ with h | h
    · exact h.2 b hb
    · exact False.elim ((not_lt_of_ge (hCpos q hq).le) (h.1 q hq))
  have hbH : amS bhs b < 0 := by
    rcases gyA bhr bhs hSH
      ⟨l, hlS, hlH⟩ ⟨r, hrS, hrH⟩ with h | h
    · exact h.2 b hb
    · exact False.elim ((not_lt_of_ge (a8C z hz).le) (h.1 z hz))
  have hqH : amS bhs q < 0 :=
    hK.gt_of_ne (cRG bhs).continuousOn
      cQK ⟨b, hbK, hbH⟩ hqK
  have hHC : ∀ x, amS bhs x = 0 →
      0 < amS a4p x := by
    rcases gyA a4p bhs hCH
      ⟨l, hlC, hlH⟩ ⟨r, hrC, hrH⟩ with h | h
    · exact h.1
    · exact False.elim ((not_lt_of_ge (h.2 q hq).le) hqH)
  exact ⟨hbC, hP.lt_of_ne (cRG a4p).continuousOn
    ifN ⟨z, hzP, hHC z hz⟩ hpP⟩
end PoincareMT.nF
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {E : Type*} [Qd E] [Ql ℝ E] [FiniteDimensional ℝ E]
theorem vEM {a b : ℝ} (hab : a < b) (t₀ : Icc a b)
    {U : Set E} (hU : IsOpen U) (f : ℝ × E → E)
    (hf : Qj ℝ ∞ f (Icc a b ×ˢ U)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ c d : ℝ, ∃ t₁ : Icc c d,
      c < d ∧ a ≤ c ∧ d ≤ b ∧ t₁.val = t₀.val ∧ Icc c d ∈ 𝓝[Icc a b] t₀.val ∧
      ∃ γ : ℝ → E, γ t₀.val = x₀ ∧ Qj ℝ ∞ γ (Icc c d) ∧
        (∀ s ∈ Icc c d, γ s ∈ U ∧
          Qp γ (f (s, γ s)) (Icc c d) s) ∧
        ∀ᶠ r in 𝓝[Icc c d] t₀.val,
          ∃ V : Set E, IsOpen V ∧ γ r ∈ V ∧ ∃ β : E × ℝ → E,
            Qj ℝ ∞ β (V ×ˢ Icc c d) ∧ ∀ y ∈ V,
              β (y, r) = y ∧ ∀ s ∈ Icc c d,
                β (y, s) ∈ U ∧ Qp (fun t => β (y, t))
                  (f (s, β (y, s))) (Icc c d) s := by
  obtain ⟨c, d, t₁, hcd, hac, hdb, hi, iJ, ρ, hρ, α, hα, z4⟩ :=
    lwc hab t₀ hU f hf hx₀
  have hx : x₀ ∈ ball x₀ ρ := mem_ball_self hρ
  have ht : t₀.val ∈ Icc c d := hi ▸ t₁.property
  have oC (x : E) (hx' : x ∈ ball x₀ ρ) : α (x, t₀.val) = x :=
    hi ▸ (z4 x hx').1
  have hbij := vEB
    (uniqueDiffOn_Icc hcd) isOpen_ball α hα hx ht oC
  refine ⟨c, d, t₁, hcd, hac, hdb, hi, iJ, fun s => α (x₀, s), oC x₀ hx,
    hα.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hs => ⟨hx, hs⟩),
    (z4 x₀ hx).2, ?_⟩
  filter_upwards [hbij, self_mem_nhdsWithin] with r hr hrC
  obtain ⟨V, hV, hcenter, β, hβ, vEN⟩ :=
    vEC isOpen_ball α hα hx hrC hr
  refine ⟨V, hV, hcenter, β, hβ, ?_⟩
  intro y hy
  obtain ⟨hstart, x, hx', heq⟩ := vEN y hy
  refine ⟨hstart, ?_⟩
  intro s hs
  have lwe : (fun t => β (y, t)) = fun t => α (x, t) := funext heq
  rw [lwe, heq s]
  exact (z4 x hx').2 s hs
theorem vEO {a b : ℝ} (hab : a < b) (t₀ : Icc a b)
    {U : Set E} (hU : IsOpen U) (f : ℝ × E → E)
    (hf : Qj ℝ ∞ f (Icc a b ×ˢ U)) (γ : ℝ → E)
    (hγ : ∀ s ∈ Icc a b, Qp γ (f (s, γ s)) (Icc a b) s)
    (hx₀ : γ t₀.val ∈ U) :
    ∃ c d : ℝ, ∃ t₁ : Icc c d,
      c < d ∧ a ≤ c ∧ d ≤ b ∧ t₁.val = t₀.val ∧ Icc c d ∈ 𝓝[Icc a b] t₀.val ∧
        ∀ᶠ r in 𝓝[Icc c d] t₀.val,
          ∃ V : Set E, IsOpen V ∧ γ r ∈ V ∧ ∃ β : E × ℝ → E,
            Qj ℝ ∞ β (V ×ˢ Icc c d) ∧ ∀ y ∈ V,
              β (y, r) = y ∧ ∀ s ∈ Icc c d,
                β (y, s) ∈ U ∧ Qp (fun t => β (y, t))
                  (f (s, β (y, s))) (Icc c d) s := by
  obtain ⟨c, d, t₁, hcd, hac, hdb, hi, iJ, η, oC, _, hη, hrest⟩ :=
    vEM hab t₀ hU f hf hx₀
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have heq : EqOn η γ (Icc c d) :=
    lwf hcd hU f (hf.mono (prod_mono hsub Subset.rfl))
      (fun _ hs => (hη _ hs).1) (fun _ hs => (hη _ hs).2)
      (fun s hs => (hγ s (hsub hs)).mono hsub) (hi ▸ t₁.property) oC
  refine ⟨c, d, t₁, hcd, hac, hdb, hi, iJ, ?_⟩
  filter_upwards [hrest, self_mem_nhdsWithin] with r hr hrC
  rwa [heq hrC] at hr
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (jo : kD.{0}) (j5 : aaM.{u} n)
  {T τ s : ℝ} {x y : G.Point} {Z : G.Horizontal x}
include jo j5
theorem o0T (hs : 0 < s)
    (P : aIj G T (s ^ 2) x y Z) :
    aNV G T x Z s = y := by
  have akt : eQX G T x Z s := ⟨hs, y, ⟨P⟩⟩
  exact o0y jo j5 (gAn akt) P
theorem doD (P : aIj G T τ x y Z) :
    EqOn (aNV G T x Z) P.adZ.curve (nU 0 τ) := by
  intro r hr
  have hr0 : 0 ≤ r := by simpa only [Real.sqrt_zero] using hr.1
  rcases eq_or_lt_of_le hr0 with hr0 | hr0
  · subst r
    exact (fiz Z).trans P.bSZ.choose.symm
  · have hrτ : r ^ 2 ≤ τ := by
      have hsq := (sq_le_sq₀ hr0.le (Real.sqrt_nonneg τ)).mpr hr.2
      simpa only [Real.sq_sqrt P.path.ad4.le] using hsq
    exact (o0T jo j5 hr0
      (ijj P (sq_pos_of_pos hr0) hrτ)).trans (P.adZ.agrees r hr).symm
theorem o0U (P : aIj G T τ x y Z) :
    EqOn P.path.curve (fun t => aNV G T x Z (Real.sqrt t)) (Icc 0 τ) := by
  intro t ht
  have hs : Real.sqrt t ∈ nU 0 τ :=
    ⟨by simpa only [Real.sqrt_zero] using Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2⟩
  have heq := (doD jo j5 P hs).trans
    (P.adZ.agrees (Real.sqrt t) hs)
  simpa only [Real.sq_sqrt ht.1] using heq.symm
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem oYW {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x₀ : M)
    {a b : ℝ} (hab : a < b) (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (s₀ : Icc a b)
    {z₀ : Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hz₀ : z₀.1 ∈ (extChartAt (𝓡 n) x₀).target) :
    ∃ c d : ℝ, ∃ s₁ : Icc c d,
      c < d ∧ a ≤ c ∧ d ≤ b ∧ s₁.val = s₀.val ∧ Icc c d ∈ 𝓝[Icc a b] s₀.val ∧
      ∃ ρ > (0 : ℝ),
      ∃ α : (Qa ℝ (Fin n) × Qa ℝ (Fin n)) × ℝ →
          Qa ℝ (Fin n) × Qa ℝ (Fin n),
        Qj ℝ ∞ α (ball z₀ ρ ×ˢ Icc c d) ∧ ∀ z ∈ ball z₀ ρ,
          α (z, s₁.val) = z ∧ ∀ s ∈ Icc c d,
            (α (z, s)).1 ∈ (extChartAt (𝓡 n) x₀).target ∧
            Qp (fun r => α (z, r))
              (M08.aSd F T x₀ (Icc c d) s (α (z, s))) (Icc c d) s := by
  obtain ⟨c, d, s₁, hcd, hac, hdb, hi, iJ, ρ, hρ, α, hα, z4⟩ :=
    lwc hab s₀
      ((isOpen_extChartAt_target (I := 𝓡 n) x₀).prod isOpen_univ)
      (Function.uncurry (M08.aSd F T x₀ (Icc a b)))
      (M08.eQW F jo T x₀ (uniqueDiffOn_Icc hab) htime)
      ⟨hz₀, mem_univ _⟩
  refine ⟨c, d, s₁, hcd, hac, hdb, hi, iJ, ρ, hρ, α, hα, ?_⟩
  intro z hz
  refine ⟨(z4 z hz).1, ?_⟩
  intro s hs
  obtain ⟨hmap, hd⟩ := (z4 z hz).2 s hs
  refine ⟨hmap.1, ?_⟩
  rw [gAl F jo T x₀ htime (Icc_subset_Icc hac hdb) hs hmap.1]
  exact hd
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
include p in
theorem c1y {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    s ^ 2 ∈ Icc τ₁ τ₂ := by
  have bz1 := (Real.sqrt_nonneg τ₁).trans hs.1
  constructor
  · simpa only [Real.sq_sqrt p.akW] using
      (sq_le_sq₀ (Real.sqrt_nonneg τ₁) bz1).mpr hs.1
  · simpa only [Real.sq_sqrt (p.akW.trans p.ad4.le)] using
      (sq_le_sq₀ bz1 (Real.sqrt_nonneg τ₂)).mpr hs.2
theorem cug : Qi (fun s => p.curve (s ^ 2))
    (nU τ₁ τ₂) :=
  p.bqM.comp (continuous_id.pow 2).continuousOn
    (fun _ hs => c1y p hs)
theorem gAD : Qm (𝓘(ℝ, ℝ)) (gI n) 1
    (fun s => p.curve (s ^ 2)) (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :=
  p.a2Y.comp ((contDiff_id.pow 2).contMDiff.contMDiffOn)
    (fun _ hs => ⟨Real.lt_sq_of_sqrt_lt hs.1,
      (Real.lt_sqrt ((Real.sqrt_nonneg τ₁).trans_lt hs.1).le).mp hs.2⟩)
theorem fQJ {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    aEb G (fun r => p.curve (r ^ 2)) s =
      (2 * s) • p.zP (s ^ 2) := by
  have hτ : s ^ 2 ∈ Ioo τ₁ τ₂ := ⟨Real.lt_sq_of_sqrt_lt hs.1,
    (Real.lt_sqrt ((Real.sqrt_nonneg τ₁).trans_lt hs.1).le).mp hs.2⟩
  have hγ := ((p.a2Y _ hτ).contMDiffAt (isOpen_Ioo.mem_nhds hτ)).mdifferentiableAt
    (by simp)
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have fP8 : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2) s (1 : ℝ) =
      (2 * s) • (1 : Qg (𝓘(ℝ, ℝ)) (s ^ 2)) := by
    have hv := congrArg (fun L : Qg (𝓘(ℝ, ℝ)) s →L[ℝ]
      Qg (𝓘(ℝ, ℝ)) (s ^ 2) => L 1) hsq.hasFDerivAt.hasMFDerivAt.mfderiv
    change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2) s (1 : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * s)) (1 : ℝ) at hv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul,
      mul_one, one_mul] using hv
  have hchain := mfderiv_comp_apply s (f := fun r : ℝ => r ^ 2) (g := p.curve)
    hγ hsq.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [fP8, map_smul] at hchain
  change G.e9.aou (p.curve (s ^ 2))
    (mfderiv (𝓘(ℝ, ℝ)) (gI n) (p.curve ∘ fun r => r ^ 2) s (1 : ℝ)) = _
  rw [hchain, map_smul]
  exact congrArg (fun v => (2 * s) • v) (eQK p hτ).symm
theorem oZr
    (j5 : aaM.{u} n) :
    Qo (fun t => Real.sqrt t * G.e9.q8.inner (p.curve t)
      (p.zP t) (p.zP t)) MeasureTheory.volume τ₁ τ₂ := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar : Qi (fun t => Real.sqrt t *
      afA G.wC (p.curve t)) (Icc τ₁ τ₂) :=
    Real.continuous_sqrt.continuousOn.mul
      (H.bdO.continuous.comp_continuousOn p.bqM)
  apply (p.a7U.sub (hscalar.intervalIntegrable_of_Icc p.ad4.le)).congr
  intro t _
  simp only [aD5]
  ring
theorem d9k
    (j5 : aaM.{u} n) :
    Qo (fun s => G.e9.q8.inner (p.curve (s ^ 2))
      ((2 * s) • p.zP (s ^ 2)) ((2 * s) • p.zP (s ^ 2)))
      MeasureTheory.volume (Real.sqrt τ₁) (Real.sqrt τ₂) := by
  let W := fun t => Real.sqrt t * G.e9.q8.inner (p.curve t)
    (p.zP t) (p.zP t)
  have hle := Real.sqrt_le_sqrt p.ad4.le
  have adx : Qo (fun s => W (s ^ 2) * (2 * s))
      MeasureTheory.volume (Real.sqrt τ₁) (Real.sqrt τ₂) := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s) (g := W)
      (continuous_id.pow 2).continuousOn
      (fun s _ => by simpa using hasDerivAt_pow 2 s) ?_).mpr
    · simpa only [Real.sq_sqrt p.akW,
        Real.sq_sqrt (p.akW.trans p.ad4.le)] using
        oZr p j5
    · intro s hs
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg τ₁).trans hs.1.le)
  apply (adx.const_mul 2).congr_uIoo
  intro s hs
  rw [uIoo_of_le hle] at hs
  have bz1 := (Real.sqrt_nonneg τ₁).trans hs.1.le
  simp only [W, Real.sqrt_sq bz1, map_smul, smul_apply, smul_eq_mul]
  ring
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
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem dR0
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hmin : ajV p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (W : G.Horizontal (R.curve s)) : aCy G R E s W = 0 := by
  obtain ⟨Z, hZ, hZs⟩ := FiberBundle.gzI
    (I := gI n) (F := Qa ℝ (Fin n)) W
  have hcont := oYU j5 E Z hZ
  have hzero : EqOn (fun r => aCy G R E r (Z (R.curve r)))
      (fun _ => 0) (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
    intro r hr
    exact vI2 v8 j5 hmin E hr _
  have hclosed := hzero.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
    (show nU τ₁ τ₂ ⊆ closure (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) by
      rw [closure_Ioo (Real.sqrt_lt_sqrt p.akW p.ad4).ne]
      exact Subset.rfl)
  simpa only [hZs] using hclosed hs
theorem vzk (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) : oYf G := by
  intro T τ₁ τ₂ x y p R hmin
  obtain ⟨E⟩ := dCl R
  exact ⟨E, fun _ hs W =>
    dR0 v8 j5 hmin E hs W⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vIZ (R : agU G p) :
    Qm (𝓘(ℝ, ℝ)) (gI n) ∞ p.curve (Ioo a b) := by
  apply (jGo p.akW (R.smooth.mono R.adn)).congr
  intro t ht
  have ht₀ : 0 ≤ t := p.akW.trans ht.1.le
  have hs : Real.sqrt t ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt ht.1.le, Real.sqrt_le_sqrt ht.2.le⟩
  simpa only [Real.sq_sqrt ht₀] using (R.agrees (Real.sqrt t) hs).symm
theorem jGd (R : agU G p) :
    Nonempty (ahK G p.curve (Ioo a b) p.zP) := by
  apply gzN isOpen_Ioo
  have hv := lvz isOpen_Ioo.uniqueDiffOn
    (vIZ R)
  apply hv.congr
  intro s hs
  simp only [eQK p hs, bcs,
    aEb, mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)]
private theorem vI0 {x y : G.Point} (h : x = y)
    {A V W : G.Horizontal x} {A' V' W' : G.Horizontal y}
    (hA : HEq A A') (hV : HEq V V') (hW : HEq W W') (s : ℝ) :
    G.e9.q8.inner x A W -
        2 * s ^ 2 * aKR G x W.val +
        4 * s * arB G.wC x V W =
      G.e9.q8.inner y A' W' -
        2 * s ^ 2 * aKR G y W'.val +
        4 * s * arB G.wC y V' W' := by
  cases h
  cases hA
  cases hV
  cases hW
  rfl
theorem vI1
    (j5 : aaM.{u} n) (R : agU G p)
    (E : ahK G R.curve (nU a b) R.zP)
    (F : ahK G p.curve (Ioo a b) p.zP)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b))
    {W : G.Horizontal (R.curve s)} {W' : G.Horizontal (p.curve (s ^ 2))} (hW : HEq W W') :
    aCy G R E s W = (4 * s ^ 2) * cRR G p F (s ^ 2) W' := by
  let J := Ioo (Real.sqrt a) (Real.sqrt b)
  have hsub : J ⊆ nU a b := Ioo_subset_Icc_self
  have heq : EqOn R.curve (fun r => p.curve (r ^ 2)) J :=
    fun r hr => R.agrees r (hsub hr)
  have abx (r : ℝ) (hr : r ∈ J) :
      HEq (R.zP r) ((2 * r) • p.zP (r ^ 2)) :=
    (heq_of_eq (R.doh r hr)).trans (eqRec_heq _ _)
  let E₀ := bXg E hsub
  let E₁ := d89 E₀ heq abx
  have arT := lu9 E hsub (isOpen_Ioo.mem_nhds hs)
  have hcongr := eQO E₀ heq abx hs
  have aak : Qm (𝓘(ℝ, ℝ)) (gI n) ∞
      (fun r => p.curve (r ^ 2)) J :=
    (R.smooth.mono (hsub.trans R.adn)).congr (fun _ hr => (heq hr).symm)
  have hind := eub E₁ (fQj p F)
    hs (isOpen_Ioo.uniqueDiffOn s hs) ((aak s hs).mdifferentiableWithinAt (by simp))
  have hD : HEq (as7 G R.curve
      (nU a b) R.zP E s)
      (as7 G (fun r => p.curve (r ^ 2)) J
        (fun r => (2 * r) • p.zP (r ^ 2)) (fQj p F) s) :=
    (heq_of_eq arT).trans (hcongr.trans (heq_of_eq hind))
  exact (vI0 (G := G) (heq hs) hD (abx s hs) hW s).trans
    (oY7 p j5 F hs W')
theorem lw1
    (j5 : aaM.{u} n) (R : agU G p)
    (E : ahK G R.curve (nU a b) R.zP)
    (atM : ∀ s ∈ nU a b, ∀ W,
      aCy G R E s W = 0)
    (F : ahK G p.curve (Ioo a b) p.zP) :
    b6c G p F := by
  intro t ht
  have ht₀ : 0 < t := p.akW.trans_lt ht.1
  have hs : Real.sqrt t ∈ Ioo (Real.sqrt a) (Real.sqrt b) :=
    ⟨Real.sqrt_lt_sqrt p.akW ht.1, Real.sqrt_lt_sqrt ht₀.le ht.2⟩
  have hzero : ∀ W : G.Horizontal (p.curve ((Real.sqrt t) ^ 2)),
      cRR G p F ((Real.sqrt t) ^ 2) W = 0 := by
    intro W
    let V : G.Horizontal (R.curve (Real.sqrt t)) :=
      (R.agrees (Real.sqrt t) (Ioo_subset_Icc_self hs)).symm ▸ W
    have hid := vI1 j5 R E F hs
      (W := V) (W' := W) (eqRec_heq _ _)
    have hz := hid.symm.trans (atM (Real.sqrt t) (Ioo_subset_Icc_self hs) V)
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (Real.sqrt_pos.mpr ht₀).ne'))
  rw [Real.sq_sqrt ht₀.le] at hzero
  exact hzero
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
  {P : Type} [Qd P] [Ql ℝ P] [FiniteDimensional ℝ P]
theorem vFJ
    (j5 : aaM.{u} n) {a b l r : ℝ} (hab : a < b)
    {U : Set P} (hU : IsOpen U) {γ : ℝ × P → G.Point}
    (hγ : Qm ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) (gI n) ∞ γ (Icc a b ×ˢ U))
    (hl : l ∈ Icc a b) (hr : r ∈ Icc a b) :
    Qj ℝ ∞ (doC G γ (Icc a b) l r) U := by
  have h := (jF3 j5 hab hU hγ hr).sub
    (jF3 j5 hab hU hγ hl)
  apply h.congr
  intro p hp
  have hd : Qi (fun s => a4q G (fun t => γ (t, p)) (Icc a b) s)
      (Icc a b) :=
    (ijg j5 (uniqueDiffOn_Icc hab) hU hγ).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, hp⟩)
  have hIr := (hd.mono (show Icc a r ⊆ Icc a b from
    fun _ hs => ⟨hs.1, hs.2.trans hr.2⟩)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hr.1
  have hIl := (hd.mono (show Icc a l ⊆ Icc a b from
    fun _ hs => ⟨hs.1, hs.2.trans hl.2⟩)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hl.1
  exact (intervalIntegral.integral_interval_sub_left hIr hIl).symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem lum {q r : G.Point} (h : q = r)
    (v : G.Horizontal r) (c : ℝ) :
    aKR G q (h.symm ▸ (c • v)).val =
      c * aKR G r v.val := by
  cases h
  change aKR G q (c • v.val) = _
  rw [map_smul, smul_eq_mul]
private theorem lun (j5 : aaM.{u} n)
    {q r : G.Point} (h : q = r) (v : G.Horizontal r) (c : ℝ) :
    arB G.wC q (h.symm ▸ (c • v)) (h.symm ▸ (c • v)) =
      c ^ 2 * arB G.wC r v v := by
  cases h
  rw [jEZ j5, iik j5]
  ring
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
theorem oX8
    (j5 : aaM.{u} n) (R : agU G p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (aCz : ∀ W, aCy G R E s W = 0) :
    s ^ 2 * s * ct5 G p
        (fun t => aQB G (afA G.wC)
          (p.curve t)) (s ^ 2) =
      -s * afA G.wC (R.curve s) -
        (s ^ 2 / 2) * derivWithin
          (fun r => afA G.wC (R.curve r))
          (nU τ₁ τ₂) s -
        derivWithin (fun r => G.e9.q8.inner (R.curve r)
          (R.zP r) (R.zP r))
          (nU τ₁ τ₂) s / 8 := by
  have hsC : s ∈ nU τ₁ τ₂ := Ioo_subset_Icc_self hs
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hS := (oX9 j5 R hsC).derivWithin (hC s hsC)
  have hE := (oXV R E hsC aCz).derivWithin (hC s hsC)
  have hbase := R.agrees s hsC
  have hscalar : aKR G (R.curve s) (R.zP s).val =
      (2 * s) * aKR G (p.curve (s ^ 2))
        (p.zP (s ^ 2)).val := by
    rw [R.doh s hs]
    exact lum hbase _ _
  have asQ : arB G.wC (R.curve s)
      (R.zP s) (R.zP s) =
        (2 * s) ^ 2 * arB G.wC (p.curve (s ^ 2))
          (p.zP (s ^ 2)) (p.zP (s ^ 2)) := by
    rw [R.doh s hs]
    exact lun j5 hbase _ _
  rw [hS, hE, hscalar, asQ, hbase]
  unfold ct5 aKR
  have hs0 : s ≠ 0 := ((Real.sqrt_nonneg τ₁).trans_lt hs.1).ne'
  field_simp [hs0]
  ring
theorem luf
    (j5 : aaM.{u} n) (R : agU G p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP)
    (aCz : ∀ s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
      ∀ W, aCy G R E s W = 0) :
    Qo (fun t => t * Real.sqrt t * ct5 G p
      (fun r => aQB G (afA G.wC)
        (p.curve r)) t) MeasureTheory.volume τ₁ τ₂ := by
  let C := nU τ₁ τ₂
  let S : ℝ → ℝ := fun s => afA G.wC (R.curve s)
  let K : ℝ → ℝ := fun s => G.e9.q8.inner (R.curve s)
    (R.zP s) (R.zP s)
  let H : ℝ → ℝ := fun s => -s * S s - (s ^ 2 / 2) * derivWithin S C s -
    derivWithin K C s / 8
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hS : Qj ℝ ∞ S C := iib j5 R
  have hK : Qj ℝ ∞ K C := jEU R
  have hH : Qi H C :=
    ((continuousOn_id.neg.mul hS.continuousOn).sub
      (((continuousOn_id.pow 2).div_const 2).mul
        (hS.derivWithin hC (m := ∞) (by simp)).continuousOn)).sub
          ((hK.derivWithin hC (m := ∞) (by simp)).continuousOn.div_const 8)
  have hcomp : Qi (fun t => H (Real.sqrt t)) (Icc τ₁ τ₂) :=
    hH.comp Real.continuous_sqrt.continuousOn
      (fun _ ht => ⟨Real.sqrt_le_sqrt ht.1, Real.sqrt_le_sqrt ht.2⟩)
  apply (hcomp.intervalIntegrable_of_Icc p.ad4.le).congr_uIoo
  intro t ht
  rw [uIoo_of_le p.ad4.le] at ht
  have ht0 : 0 < t := p.akW.trans_lt ht.1
  have hs : Real.sqrt t ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) :=
    ⟨Real.sqrt_lt_sqrt p.akW ht.1, Real.sqrt_lt_sqrt ht0.le ht.2⟩
  have h := oX8 j5 R E hs (aCz _ hs)
  simpa only [H, S, K, C, Real.sq_sqrt ht0.le] using h.symm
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
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  (R : agU G p)
theorem vxv
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {Y Z : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU a b) Y)
    (EZ : ahK G R.curve (nU a b) Z) (c : ℝ) :
    (∫ s in Real.sqrt a..Real.sqrt b,
      aIn R (ih6 EY EZ c)
        (ih6 EY EZ c) s) =
      (∫ s in Real.sqrt a..Real.sqrt b, aIn R EY EY s) +
        2 * c * (∫ s in Real.sqrt a..Real.sqrt b, aIn R EY EZ s) +
        c ^ 2 * (∫ s in Real.sqrt a..Real.sqrt b, aIn R EZ EZ s) := by
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hI {A B : ∀ s, G.Horizontal (R.curve s)}
      (EA : ahK G R.curve (nU a b) A)
      (EB : ahK G R.curve (nU a b) B) :
      Qo (aIn R EA EB) volume
        (Real.sqrt a) (Real.sqrt b) :=
    (fPQ R (dbH v8 EA)
      EB jo j5).continuousOn.intervalIntegrable_of_Icc hab.le
  have hYY := hI EY EY
  have hYZ := hI EY EZ
  have hZZ := hI EZ EZ
  calc
    _ = ∫ s in Real.sqrt a..Real.sqrt b,
        aIn R EY EY s +
          2 * c * aIn R EY EZ s +
          c ^ 2 * aIn R EZ EZ s := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab.le
      intro s hs
      simp only [aIn,
        oXL EY EZ c (Ioo_subset_Icc_self hs)]
      exact oXM R jo j5 (Ioo_subset_Icc_self hs)
        (Y s) (Z s) _ _ c
    _ = _ := by
      rw [intervalIntegral.integral_add (hYY.add (hYZ.const_mul _)) (hZZ.const_mul _),
        intervalIntegral.integral_add hYY (hYZ.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
include hQ in
theorem lxo (τ₁ τ₂ : ℝ) :
    MapsTo (fun s : ℝ => s / Q) (Ioo (Q * τ₁) (Q * τ₂)) (Ioo τ₁ τ₂) := by
  intro s hs
  exact ⟨(lt_div_iff₀ hQ).mpr (by simpa only [mul_comm] using hs.1),
    (div_lt_iff₀ hQ).mpr (by simpa only [mul_comm] using hs.2)⟩
noncomputable def ijB
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP) :
    ahK (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p).curve (Ioo (Q * τ₁) (Q * τ₂))
      (bTs j5 acC G Q hQ a p).zP :=
  jFA (lxf j5 acC G Q hQ a E)
    (fun s => s / Q) (fun _ => Q⁻¹) (contDiff_id.div_const Q) contDiff_const
    (lxo Q hQ τ₁ τ₂)
theorem vIc
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    {s : ℝ} (hs : s ∈ Ioo (Q * τ₁) (Q * τ₂)) :
    as7 (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p).curve (Ioo (Q * τ₁) (Q * τ₂))
      (bTs j5 acC G Q hQ a p).zP
      (ijB j5 acC G Q hQ a p E) s =
      (Q⁻¹ * Q⁻¹) • M13.aB1 G.e9 Q hQ a (p.curve (s / Q))
        (as7 G p.curve (Ioo τ₁ τ₂) p.zP
          E (s / Q)) := by
  have hm := lxo Q hQ τ₁ τ₂
  have hderiv : deriv (fun r : ℝ => r / Q) s = Q⁻¹ := by
    simpa only [id_eq, one_div] using ((hasDerivAt_id s).div_const Q).deriv
  have hγ := (p.a2Y.contMDiffAt (isOpen_Ioo.mem_nhds (hm hs))).mdifferentiableAt
    (by simp)
  have h := oZS
    (lxf j5 acC G Q hQ a E)
    (fun r => r / Q) (fun _ => Q⁻¹) (contDiff_id.div_const Q) contDiff_const hm
    hs (isOpen_Ioo.mem_nhds hs) (isOpen_Ioo.mem_nhds (hm hs)) hγ
  simp only [deriv_const, zero_smul, zero_add, hderiv,
    vHX j5 acC G Q hQ a E (hm hs)] at h
  exact h
theorem o1p
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    {s : ℝ} (hs : s ∈ Ioo (Q * τ₁) (Q * τ₂))
    (W : G.Horizontal (p.curve (s / Q))) :
    cRR (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p)
      (ijB j5 acC G Q hQ a p E) s
      (M13.aB1 G.e9 Q hQ a (p.curve (s / Q)) W) =
      Q⁻¹ * cRR G p E (s / Q) W := by
  unfold cRR
  rw [vIc j5 acC G Q hQ a p E hs]
  change (M13.aLp G.e9 Q hQ a).q8.inner
      (p.curve (s / Q))
      ((Q⁻¹ * Q⁻¹) • M13.aB1 G.e9 Q hQ a
        (p.curve (s / Q))
        (as7 G p.curve (Ioo τ₁ τ₂) p.zP E (s / Q)))
      (M13.aB1 G.e9 Q hQ a (p.curve (s / Q)) W) -
    (1 / 2 : ℝ) * aKR (atR j5 acC G Q hQ a)
      (p.curve (s / Q)) W.val +
    (1 / (2 * s) : ℝ) * (M13.aLp G.e9 Q hQ a).q8.inner
      (p.curve (s / Q))
      (Q⁻¹ • M13.aB1 G.e9 Q hQ a
        (p.curve (s / Q)) (p.zP (s / Q)))
      (M13.aB1 G.e9 Q hQ a (p.curve (s / Q)) W) +
    2 * arB (fQF G Q hQ a) (p.curve (s / Q))
      (Q⁻¹ • M13.aB1 G.e9 Q hQ a
        (p.curve (s / Q)) (p.zP (s / Q)))
      (M13.aB1 G.e9 Q hQ a (p.curve (s / Q)) W) = _
  erw [jEZ (G := atR j5 acC G Q hQ a) j5]
  erw [o1k G.e9 G.slices Q hQ a G.wC
    (fQF G Q hQ a) acC]
  simp only [map_smul, smul_apply, smul_eq_mul, M13.dCC,
    vHY j5 acC G Q hQ a]
  field_simp [hQ.ne']
theorem vHm
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (he : b6c G p E) :
    b6c (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p)
      (ijB j5 acC G Q hQ a p E) := by
  intro s hs W
  obtain ⟨W, rfl⟩ := (M13.aB1 G.e9 Q hQ a
    (p.curve (s / Q))).surjective W
  rw [o1p j5 acC G Q hQ a p E hs W,
    he _ (lxo Q hQ τ₁ τ₂ hs) W, mul_zero]
theorem vIe
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
    (E F : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂) (W : G.Horizontal (p.curve s)) :
    cRR G p E s W = cRR G p F s W := by
  have hd := eub E F hs
    (isOpen_Ioo.uniqueDiffOn s hs) ((p.a2Y s hs).mdifferentiableWithinAt (by simp))
  simp only [cRR, hd]
theorem vHr
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (F : ahK (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p).curve (Ioo (Q * τ₁) (Q * τ₂))
      (bTs j5 acC G Q hQ a p).zP)
    (he : b6c (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p) F) : b6c G p E := by
  intro s hs W
  have hs' : Q * s ∈ Ioo (Q * τ₁) (Q * τ₂) :=
    ⟨mul_lt_mul_of_pos_left hs.1 hQ, mul_lt_mul_of_pos_left hs.2 hQ⟩
  have hz : ∀ V : G.Horizontal (p.curve (Q * s / Q)),
      cRR G p E (Q * s / Q) V = 0 := by
    intro V
    have hzero := he (Q * s) hs'
      (M13.aB1 G.e9 Q hQ a (p.curve (Q * s / Q)) V)
    rw [vIe (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a p) F
      (ijB j5 acC G Q hQ a p E) hs',
      o1p j5 acC G Q hQ a p E hs' V] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hQ.ne')
  rw [mul_div_cancel_left₀ _ hQ.ne'] at hz
  exact hz W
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
  {R : agU G p}
theorem vCU
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    M08.a2O (nU τ₁ τ₂) V.afZ
        (M08.a2O (nU τ₁ τ₂) V.afZ
          (aME V)) (s, 0) =
      derivWithin (bC0 V D) (nU τ₁ τ₂) s +
        dR2 V D s -
        aCy G R D.bXf s (b6f V D s) := by
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  have hsC : s ∈ nU τ₁ τ₂ := Ioo_subset_Icc_self hs
  obtain ⟨b, N, P, β, hN, hsN, hP, hzero, aFO, hβ, hrec, lB⟩ :=
    luz V hsC
  obtain ⟨W⟩ := cmy b v8
  let C := nU τ₁ τ₂
  let S := C ∩ N
  let J := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ∩ N
  let x₀ := (β (s, 0)).2
  let e := extChartAt (𝓡 n) x₀
  let U := e.target
  let O := J ×ˢ U
  let Ω := J ×ˢ P
  let q := fun z : ℝ × ℝ => (β z).2.val
  let m := M08.ac9 W.flow T x₀
  let P₀ := M08.ay9 W.flow T x₀
  let Γ := M08.aEa W.flow T x₀ S
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hS : UniqueDiffOn ℝ S := hC.inter hN
  have hJ : IsOpen J := isOpen_Ioo.inter hN
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) x₀
  have hO : IsOpen O := hJ.prod hU
  have hΩ : IsOpen Ω := hJ.prod hP
  have hp : (s, (0 : ℝ)) ∈ Ω := ⟨⟨hs, hsN⟩, hzero⟩
  have htime (r : ℝ) (hr : r ∈ S) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr 0 hzero]
    exact (β (r, 0)).1.property
  have hsub : O ⊆ S ×ˢ U := fun _ hz => ⟨⟨Ioo_subset_Icc_self hz.1.1, hz.1.2⟩, hz.2⟩
  have hm : Qj ℝ ∞ m O :=
    (M08.btE W.flow T x₀ htime).mono hsub
  have hP₀ : Qj ℝ ∞ P₀ O :=
    (M08.cRW W.flow jo T x₀ htime).mono hsub
  have hΓ : Qj ℝ ∞ Γ O :=
    (M08.d88 W.flow T x₀ hS htime).mono hsub
  have hq : Qj ℝ ∞ q Ω := (gzT b hβ).mono
    (fun _ hz => ⟨⟨Ioo_subset_Icc_self hz.1.1, hz.1.2⟩, hz.2⟩)
  have hmap : MapsTo (fun z => (z.1, q z)) Ω O := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hsrc : (β z).2 ∈ e.source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have heq : e (β z).2 = q z := by
      rw [extChartAt_coe]
      rfl
    change q z ∈ e.target
    rw [← heq]
    exact e.map_source hsrc
  have hsym (z : ℝ × Qa ℝ (Fin n)) (hz : z ∈ O)
      (v w : Qa ℝ (Fin n)) : m z v w = m z w v := by
    obtain ⟨r, a⟩ := z
    have hy : e.symm a ∈ (chartAt (Qa ℝ (Fin n)) x₀).source := by
      simpa only [e, extChartAt_source] using e.map_target hz.2
    have heq : extChartAt (𝓡 n) x₀ (e.symm a) = a := e.right_inv hz.2
    simpa only [heq] using M08.fQk W.flow T hy r v w
  have lV (z : ℝ × Qa ℝ (Fin n)) (hz : z ∈ O)
      (a v w : Qa ℝ (Fin n)) :
      fderiv ℝ (fun y => m (z.1, y)) z.2 a v w =
        m z (Γ z a v) w + m z v (Γ z a w) := by
    obtain ⟨r, y⟩ := z
    have hy : e.symm y ∈ (chartAt (Qa ℝ (Fin n)) x₀).source := by
      simpa only [e, extChartAt_source] using e.map_target hz.2
    have heq : extChartAt (𝓡 n) x₀ (e.symm y) = y := e.right_inv hz.2
    simpa only [heq] using M08.jFH W.flow T htime hy
      ⟨Ioo_subset_Icc_self hz.1.1, hz.1.2⟩ a v w
  have bl7 (z : ℝ × Qa ℝ (Fin n)) (hz : z ∈ O)
      (v w : Qa ℝ (Fin n)) : Γ z v w = Γ z w v := by
    obtain ⟨r, y⟩ := z
    have hy : e.symm y ∈ (chartAt (Qa ℝ (Fin n)) x₀).source := by
      simpa only [e, extChartAt_source] using e.map_target hz.2
    have heq : extChartAt (𝓡 n) x₀ (e.symm y) = y := e.right_inv hz.2
    change M08.aVN W.flow T x₀ S (r, y) v w =
      M08.aVN W.flow T x₀ S (r, y) w v
    simpa only [heq] using M08.fQq W.flow T htime hy
      ⟨Ioo_subset_Icc_self hz.1.1, hz.1.2⟩ v w
  have hid := M08.iiY hΩ hO m P₀ Γ q hm hP₀ hΓ hq hmap
    hsym lV bl7 hp
  dsimp only at hid
  rw [vCH V D b v8 hscalar jo W x₀ hN hP hzero hβ hrec lB hs hsN,
    vCM V D b v8 hscalar jo W x₀ hN hP hzero hβ hrec lB
      aFO hs hsN] at hid
  have iiZ : (fun u => aME V (s, u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u => M08.dCt m P₀ q (s, u)) := by
    filter_upwards [hP.mem_nhds hzero] with u hu
    exact (vCw V b v8 W x₀ hN hP hβ hrec lB hs hsN hu).symm
  have hPV : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have aNU : (0 : ℝ) ∈ V.afZ := aFO hzero
  have hL := b6e j5 V
  have hL' := M08.b0C hC hPV _ hL
  have fO : (fun u => M08.a2O C V.afZ
      (aME V) (s, u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u => deriv (fun v => aME V (s, v)) u) := by
    filter_upwards [hPV.mem_nhds aNU] with u hu
    exact (M08.czC hPV _ hL hsC hu).deriv.symm
  have z8 := (M08.czC hPV _ hL' hsC aNU).deriv.symm
  have dbQ := (z8.trans fO.deriv_eq).trans iiZ.deriv.deriv_eq
  have eJl : (fun r => M08.dSc m Γ q (r, 0)) =ᶠ[𝓝 s]
      bC0 V D := by
    filter_upwards [hJ.mem_nhds ⟨hs, hsN⟩] with r hr
    exact vCx V b v8 W x₀ hN hP hβ hrec lB
      D hzero aFO hr.1 hr.2
  rw [eJl.deriv_eq, ← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at hid
  exact dbQ.trans hid
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
noncomputable def cA1 (a b : ℝ) (P : ∀ s, G.Horizontal (R.curve s)) :
    ∀ s, G.Horizontal (R.curve s) := fun s => ((s - a) / (b - a)) • P s
variable {a b : ℝ} {P Q : ∀ s, G.Horizontal (R.curve s)}
noncomputable def bmN
    (E : ahK G R.curve (Icc a b) P) :
    ahK G R.curve (Icc a b) (cA1 a b P) :=
  luR E (fun s => (s - a) / (b - a))
    ((contDiff_id.sub contDiff_const).div_const (b - a))
theorem gzE (hab : a < b) :
    cA1 a b P a = 0 ∧ cA1 a b P b = P b := by
  simp only [cA1, sub_self, zero_div, zero_smul,
    div_self (sub_ne_zero.mpr hab.ne'), one_smul, and_self]
theorem oXH (hP : bFV R a b P)
    (E : ahK G R.curve (Icc a b) P)
    {s : ℝ} (hs : s ∈ Icc a b) (W : G.Horizontal (R.curve s)) :
    G.e9.q8.inner (R.curve s)
        (as7 G R.curve (Icc a b)
          (cA1 a b P) (bmN E) s) W =
      G.e9.q8.inner (R.curve s) (P s) W / (b - a) -
        2 * s * ((s - a) / (b - a)) * arB G.wC (R.curve s) (P s) W := by
  have hd : deriv (fun r : ℝ => (r - a) / (b - a)) s = 1 / (b - a) := by
    simpa only [id_eq] using ((hasDerivAt_id s).sub_const a).div_const (b - a) |>.deriv
  unfold bmN cA1
  rw [vAv E _ _ hs, hd]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hP.oYG E s hs]
  ring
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
  {T a b T' c d : ℝ} {x y x' y' : G.Point}
  {p : zH G T a b x y} {q : zH G T' c d x' y'}
private theorem vAQ {x y : G.Point} (h : x = y)
    {A V W : G.Horizontal x} {A' V' W' : G.Horizontal y}
    (hA : HEq A A') (hV : HEq V V') (hW : HEq W W') (s : ℝ) :
    G.e9.q8.inner x A W -
        2 * s ^ 2 * aKR G x W.val +
        4 * s * arB G.wC x V W =
      G.e9.q8.inner y A' W' -
        2 * s ^ 2 * aKR G y W'.val +
        4 * s * arB G.wC y V' W' := by
  cases h
  cases hA
  cases hV
  cases hW
  rfl
theorem oYV
    (R : agU G p) (S : agU G q)
    (E : ahK G R.curve (nU a b)
      R.zP)
    (F : ahK G S.curve (nU c d)
      S.zP) {K : Set ℝ}
    (hKR : K ⊆ nU a b) (hKS : K ⊆ nU c d)
    (hK : UniqueDiffOn ℝ K) (heq : EqOn R.curve S.curve K)
    {s : ℝ} (hs : s ∈ K) {W : G.Horizontal (R.curve s)}
    {W' : G.Horizontal (S.curve s)} (hW : HEq W W') :
    aCy G R E s W = aCy G S F s W' := by
  have abx (r : ℝ) (hr : r ∈ K) :=
    jFo R S hKR hKS heq hr (hK r hr)
  let E₀ := bXg E hKR
  let F₀ := bXg F hKS
  let E₁ := d89 E₀ heq abx
  have hR := ((R.smooth.mono R.adn) s (hKR hs)).mdifferentiableWithinAt
    (by simp)
  have hS := ((S.smooth.mono S.adn) s (hKS hs)).mdifferentiableWithinAt
    (by simp)
  have hDR := cRV E hKR (hK s hs) hR
  have hDS := cRV F hKS (hK s hs) hS
  have hDE := eQO E₀ heq abx hs
  have hEF := eub E₁ F₀ hs (hK s hs)
    (hS.mono hKS)
  have hD : HEq (as7 G R.curve
      (nU a b) R.zP E s)
      (as7 G S.curve
        (nU c d) S.zP F s) := by
    rw [hDR, hDS]
    exact hDE.trans (heq_of_eq hEF)
  exact vAQ (G := G) (heq hs) hD (abx s hs) hW s
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vAd (R : agU G p)
    (j5 : aaM.{u} n) :
    ∃ V : aoo G p R,
      (∀ s ∈ nU a b, ∀ v, V.wJ s v = R.curve s) ∧
      ∀ s ∈ nU a b, axO V s = 0 := by
  have hH : Qm ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : ℝ × ℝ => R.curve z.1) (nU a b ×ˢ Ioo (-1) 1) :=
    (R.smooth.mono R.adn).comp contMDiffOn_fst (fun _ hz => hz.1)
  obtain ⟨V, _, hV⟩ := iix j5 R (fun z => R.curve z.1)
    zero_lt_one hH (fun s hs _ _ => R.ay6 s hs) (fun _ _ => rfl)
  refine ⟨V, hV, fun s hs => fif V ?_⟩
  intro v _
  exact (hV s hs v).trans (hV s hs 0).symm
set_option maxHeartbeats 800000 in
theorem vAe (R : agU G p)
    (j5 : aaM.{u} n) (Y : ∀ s, G.Horizontal (R.curve s))
    (hY : Qm (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Y s))
        (nU a b)) :
    ∃ V : aoo G p R,
      (∀ s ∈ nU a b, axO V s = Y s) ∧
      ∀ s ∈ nU a b, Y s = 0 →
        ∀ v, V.wJ s v = R.curve s := by
  classical
  let C := nU a b
  obtain ⟨m, D, hcover⟩ := vz9 R
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ))
    (show IsClosed C from isClosed_Icc) (fun i => (D i).dR6)
      (fun i => (D i).luJ) hcover
  choose η hη dNa hvalue hzero using fun i : Fin m =>
    vAf (D i) Y hY (ρ i) (ρ i).contMDiff.contDiff (hρ i)
  have hsrc (i : Fin m) (s : ℝ) (hs : s ∈ C ∩ tsupport (η i)) :
      R.curve s ∈ (D i).domain := (D i).luK s ⟨hs.1, dNa i hs.2⟩
  have hfinite (L : Finset (Fin m)) :
      ∃ V : aoo G p R,
        (∀ s ∈ C, axO V s = ∑ i ∈ L, ρ i s • Y s) ∧
        ∀ s ∈ C, Y s = 0 → ∀ v, V.wJ s v = R.curve s := by
    induction L using Finset.induction_on with
    | empty =>
      obtain ⟨V, hV, aaL⟩ := vAd R j5
      exact ⟨V, fun s hs => by simpa only [Finset.sum_empty] using aaL s hs,
        fun s hs _ => hV s hs⟩
    | @insert i L hi ih =>
      obtain ⟨V, aaL, nT⟩ := ih
      obtain ⟨W, _, hW⟩ := vz3 V (D i).gauge
        (D i).lift (η i) 1 j5 (D i).aHN (D i).et9
          (D i).z7 (hη i) (hsrc i)
      refine ⟨W, ?_, ?_⟩
      · intro s hs
        have hadd : axO W s = axO V s + ρ i s • Y s := by
          apply Subtype.ext
          rw [Submodule.coe_add, Submodule.coe_smul,
            vzT V W (D i).gauge (D i).lift
              (η i) 1 hW (D i).aHN (D i).et9 (D i).z7
                (hη i) (hsrc i) hs]
          dsimp only
          rw [one_smul, hvalue i s hs]
        rw [hadd, aaL s hs, Finset.sum_insert hi]
        exact add_comm _ _
      · intro s hs hz v
        rw [hW s hs v]
        exact vzU V (D i).gauge (D i).lift (η i) 1
          (hzero i s hs hz) (nT s hs hz)
          (fun ht => (D i).z7 _ (hsrc i s ⟨hs, ht⟩)) v
  obtain ⟨V, aaL, nT⟩ := hfinite Finset.univ
  refine ⟨V, ?_, nT⟩
  intro s hs
  have hsum : ∑ i : Fin m, ρ i s = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hs
  rw [aaL s hs, ← Finset.sum_smul, hsum, one_smul]
theorem oYC {R : agU G p}
    (V : aoo G p R) {t : ℝ} (ht : t ∈ Icc a b)
    (hfix : ∀ v, V.wJ (Real.sqrt t) v = R.curve (Real.sqrt t)) :
    ∀ v ∈ V.afZ, V.family t v = p.curve t := by
  have hs : Real.sqrt t ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt ht.1, Real.sqrt_le_sqrt ht.2⟩
  intro v hv
  have heq := V.azL _ hs v hv
  rw [Real.sq_sqrt (p.akW.trans ht.1)] at heq
  rw [← heq, hfix v, R.agrees _ hs, Real.sq_sqrt (p.akW.trans ht.1)]
theorem jEM
    (R : agU G p) (j5 : aaM.{u} n)
    (Y : ∀ s, G.Horizontal (R.curve s))
    (hY : Qm (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Y s))
        (nU a b)) (hleft : Y (Real.sqrt a) = 0) :
    ∃ V : aoo G p R, V.cms ∧
      (∀ s ∈ nU a b, axO V s = Y s) ∧
      (Y (Real.sqrt b) = 0 → V.iip) := by
  obtain ⟨V, aaL, nT⟩ := vAe R j5 Y hY
  have hab := Real.sqrt_le_sqrt p.ad4.le
  exact ⟨V, V.dbI.mpr
    (oYC V ⟨le_rfl, p.ad4.le⟩
      (nT _ ⟨le_rfl, hab⟩ hleft)), aaL, fun hz => V.fia.mpr
        (oYC V ⟨p.ad4.le, le_rfl⟩
          (nT _ ⟨hab, le_rfl⟩ hz))⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
theorem vBz
    (Q : cbg G R.curve (nU τ₁ τ₂))
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (aX7 : ∀ W : ∀ r, G.Horizontal (R.curve r),
      ∀ EW : ahK G R.curve (nU τ₁ τ₂) W,
        W (Real.sqrt τ₁) = 0 → W (Real.sqrt τ₂) = 0 →
          (∫ r in Real.sqrt τ₁..Real.sqrt τ₂,
            aIn R Q.extension EW r) = 0)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (V : G.Horizontal (R.curve s)) : bAC G R Q s V = 0 := by
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  obtain ⟨A, hA, hAs⟩ := FiberBundle.gzI
    (I := gI n) (F := Qa ℝ (Fin n)) V
  obtain ⟨EA⟩ := dok (G := G) (γ := R.curve)
    (Y := fun r => A (R.curve r)) hab
      (hA.comp_contMDiffOn (R.smooth.mono R.adn))
  have hcont := (gz4 R Q EA jo j5).continuousOn
  have hzero : EqOn (fun r => bAC G R Q r (A (R.curve r)))
      0 (nU τ₁ τ₂) := by
    apply hcont.lvg hab
    intro ψ hψ _ hsupp
    have hleft : ψ (Real.sqrt τ₁) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hsupp h).1))
    have hright : ψ (Real.sqrt τ₂) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl _ (hsupp h).2))
    let Eψ := luR EA ψ hψ
    have hpair := aX7 _ Eψ
      (by simp only [hleft, zero_smul]) (by simp only [hright, zero_smul])
    have alh := fh3 R Q Eψ jo j5
    rw [hpair] at alh
    simp only [cA2, hleft, hright, zero_smul, map_zero,
      sub_self, zero_sub] at alh
    have hres : (∫ r in Real.sqrt τ₁..Real.sqrt τ₂,
        bAC G R Q r (ψ r • A (R.curve r))) = 0 :=
      neg_eq_zero.mp alh.symm
    rw [← hres]
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro r hr
    exact (oZc R jo j5
      (Ioo_subset_Icc_self hr) (Q.field r) (bjg Q r)
      (gzy Q r) (A (R.curve r)) (ψ r)).symm
  simpa only [hAs, Pi.zero_apply] using hzero hs
theorem vxq
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {Y : ∀ r, G.Horizontal (R.curve r)}
    (EY : ahK G R.curve (nU τ₁ τ₂) Y)
    (aX7 : ∀ W : ∀ r, G.Horizontal (R.curve r),
      ∀ EW : ahK G R.curve (nU τ₁ τ₂) W,
        W (Real.sqrt τ₁) = 0 → W (Real.sqrt τ₂) = 0 →
          (∫ r in Real.sqrt τ₁..Real.sqrt τ₂,
            aIn R EY EW r) = 0)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (V : G.Horizontal (R.curve s)) :
    let Q := dbH
      (j5.bjb X time I G.e9 G.slices
        G.oZ G.jN G.wC) EY
    bAC G R Q s V = 0 :=
  vBz R
    (dbH
      (j5.bjb X time I G.e9 G.slices
        G.oZ G.jN G.wC) EY) jo j5 aX7 hs V
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J K : Set ℝ}
def bd4.translate {F : bY n M J} {O : M}
    (S : bd4 F O) (c : ℝ)
    (hKJ : (fun t : ℝ => t + c) '' K ⊆ J) (hK : K.OrdConnected) (hne : K.Nontrivial) :
    bd4 (F.translate c hKJ hK hne) O where
  toFun := S.toFun
  smooth := S.smooth
  bound := S.bound
  bound_nonneg := S.bound_nonneg
  fGT t ht := S.fGT (t + c) (hKJ ⟨t, ht, rfl⟩)
  hG8 t ht := S.hG8 (t + c) (hKJ ⟨t, ht, rfl⟩)
  aND t ht := S.aND (t + c) (hKJ ⟨t, ht, rfl⟩)
  k8_bound t ht := S.k8_bound (t + c) (hKJ ⟨t, ht, rfl⟩)
end PoincareMT.bY
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
lemma phF {a b a' b' : ℝ} (F : bY n M (Ioo a b))
    (c : ℝ) (hKJ : (fun t : ℝ => t + c) '' Ioo a' b' ⊆ Ioo a b)
    (hK : (Ioo a' b').OrdConnected) (hne : (Ioo a' b').Nontrivial)
    (t : ℝ) (x : M) (τ : ℝ) :
    dpm (F.translate c hKJ hK hne) t x τ ↔
      dpm F (t + c) x τ := Iff.rfl
theorem wzq [T2Space M]
    (hC : ai0.{u}) {a b c T : ℝ}
    (F : bY n M (Ioo a b)) (O : M) (S : bY.bd4 F O)
    (V : Set M) (hV : IsOpen V)
    (kZ : ∀ r : ℝ, Qk {x | S.toFun x ≤ r ∧ x ∈ V})
    (hcT : c < T) (hJ : Ioc c T ⊆ Ioo a b) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Ioc c T, ∀ x ∈ V, ∀ j ≤ 2,
      (F.connection t).aah j x ≤ K)
    (kq : ∀ t ∈ Ioc c T, ∀ x ∈ V, (F.connection t).aaO x) :
    ∀ t ∈ Ioc c T, ∀ x ∈ V, dpm F t x (t - c) := by
  have hmap : (fun s : ℝ => s + c) '' Ioo (a - c) (b - c) ⊆ Ioo a b := by
    rintro _ ⟨s, hs, rfl⟩
    constructor <;> linarith [hs.1, hs.2]
  have hne : (Ioo (a - c) (b - c)).Nontrivial := by
    obtain ⟨s, hs, r, hr, hsr⟩ := F.nontrivial
    refine ⟨s - c, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      r - c, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    intro h
    apply hsr
    linarith
  let G := F.translate c hmap ordConnected_Ioo hne
  let S' := S.translate c hmap ordConnected_Ioo hne
  have hshift {s : ℝ} (hs : s ∈ Ioc 0 (T - c)) : s + c ∈ Ioc c T := by
    constructor <;> linarith [hs.1, hs.2]
  have hJ' : Ioc 0 (T - c) ⊆ Ioo (a - c) (b - c) := by
    intro s hs
    have hm := hJ (hshift hs)
    constructor <;> linarith [hm.1, hm.2]
  have hp := wzr hC G O S' V hV kZ
    (sub_pos.mpr hcT) hJ' hK
    (fun s hs => hbound (s + c) (hshift hs))
    (fun s hs => kq (s + c) (hshift hs))
  intro t ht x hx
  have htime : t - c ∈ Ioc 0 (T - c) := ⟨sub_pos.mpr ht.1, sub_le_sub_right ht.2 c⟩
  have h := hp (t - c) htime x hx
  rw [phF] at h
  simpa only [sub_add_cancel] using h
theorem wmG [T2Space M]
    (hC : ai0.{u}) {a b c T : ℝ}
    (F : bY n M (Ioo a b)) (O : M) (S : bY.bd4 F O)
    (kZ : ∀ r : ℝ, Qk {x | S.toFun x ≤ r})
    (hcT : c < T) (hJ : Ioc c T ⊆ Ioo a b) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Ioc c T, ∀ x, ∀ j ≤ 2,
      (F.connection t).aah j x ≤ K)
    (kq : ∀ t ∈ Ioc c T, ∀ x, (F.connection t).aaO x) :
    ∀ t ∈ Ioc c T, ∀ x, dpm F t x (t - c) := by
  intro t ht x
  apply wzq hC F O S
    univ isOpen_univ (by simpa only [mem_univ, and_true] using kZ) hcT hJ hK
    (fun s hs y _ => hbound s hs y) (fun s hs y _ => kq s hs y) t ht x (mem_univ x)
private lemma wzs {ι κ : Type*} [Fintype ι]
    {l : Filter κ} [l.NeBot] {A : κ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hlim : ∀ i j, Tendsto (fun q => A q i j) l (𝓝 (B i j)))
    (hpos : ∀ᶠ q in l, (A q).PosSemidef) : B.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial]
    apply tendsto_nhds_unique_of_eventuallyEq (hlim j i) (hlim i j)
    filter_upwards [hpos] with q hq
    simpa only [star_trivial] using hq.1.apply i j
  · intro v
    have afR : Tendsto (fun q => star v ⬝ᵥ (A q *ᵥ v)) l
        (𝓝 (star v ⬝ᵥ (B *ᵥ v))) := by
      simp only [dotProduct, Matrix.mulVec]
      apply tendsto_finsetSum
      intro i _
      apply tendsto_const_nhds.mul
      apply tendsto_finsetSum
      intro j _
      exact (hlim i j).mul_const (v j)
    exact ge_of_tendsto afR (hpos.mono fun q hq => hq.dotProduct_mulVec_nonneg v)
theorem wzt {a b : ℝ}
    (F : bY n M (Ioo a b)) (t : ℝ) (x : M)
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ} {τ : ℝ}
    (hf : Tendsto f l (𝓝 τ)) (hτ : τ ≠ 0)
    (hpos : ∀ᶠ q in l, dpm F t x (f q)) :
    dpm F t x τ := by
  let e := (F.metric t).orthonormalBasis x
  let Q (r : ℝ) := Matrix.fromBlocks
    (fun ac bd : Fin (Module.finrank ℝ (Qg (𝓡 n) x)) ×
        Fin (Module.finrank ℝ (Qg (𝓡 n) x)) =>
      (F.connection t).jW x (e ac.1) (e ac.2) (e bd.1) (e bd.2))
    (fun ac d => akR (F.connection t) x (e ac.1) (e ac.2) (e d))
    (fun c bd => akR (F.connection t) x (e bd.1) (e bd.2) (e c))
    (fun a b => aLs (F.connection t) r x (e a) (e b))
  change (Q τ).PosSemidef
  apply wzs (A := fun q => Q (f q)) _ hpos
  intro i j
  have hentry : ContinuousAt (fun r => Q r i j) τ := by
    rcases i with ac | a <;> rcases j with bd | b
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · change ContinuousAt (fun r : ℝ => _ + _ / (2 * r)) τ
      exact continuousAt_const.add (continuousAt_const.div
        (continuousAt_const.mul continuousAt_id) (mul_ne_zero two_ne_zero hτ))
  exact hentry.tendsto.comp hf
theorem phE {T₀ T₁ a : ℝ}
    (F : bY n M (Ioo T₀ T₁)) (t : ℝ) (x : M) (hat : a < t)
    (hpos : ∀ c ∈ Ioo a t, dpm F t x (t - c)) :
    dpm F t x (t - a) := by
  apply wzt F t x
    ((continuousAt_const.sub continuousAt_id).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] a ≤ 𝓝 a)) (sub_pos.mpr hat).ne'
  filter_upwards [Ioo_mem_nhdsGT hat] with c hc
  exact hpos c hc
end Poincare.bY.ad8
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qn M] [T3Space M] [SecondCountableTopology M]
set_option backward.isDefEq.respectTransparency false in
theorem y6M {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p)
    (t : ℝ) (ht : 0 < t) (hmax : t < iE) :
    Dense {q : M | ∃ Z : Qg (𝓡 n) p,
      (Z, t) ∈ A.ahS ∧ A.gamma Z t = q} := by
  letI : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qg (𝓡 n) p
  letI : FiniteDimensional ℝ E :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qg (𝓡 n) : M → Type _) p
  apply dense_iff_inter_open.mpr
  intro O hO dA8
  obtain ⟨q, hq⟩ := dA8
  obtain ⟨b, htb, hbmax⟩ := exists_between hmax
  let Q := ({q} : Set M) ×ˢ Set.Icc t b
  have hQ : Qk Q := isCompact_singleton.prod isCompact_Icc
  have hQt : Q ⊆ Set.univ ×ˢ Set.Ioo 0 iE := fun z hz ↦
    ⟨Set.mem_univ _, ht.trans_le hz.2.1, hz.2.2.trans_lt hbmax⟩
  obtain ⟨R, _, hR⟩ := mkS F jo T iE aaJ
    ko acn hL p A Q hQ hQt
  let K := Metric.closedBall (0 : E) R
  have hK : Qk K := isCompact_closedBall _ _
  have iJ : ∀ᶠ s in 𝓝 t, ∀ Z ∈ K, A.gamma Z t ∈ O ∨ A.gamma Z s ≠ q := by
    apply hK.eventually_forall_of_forall_eventually
    intro Z _
    have hγ : ContinuousAt (fun z : E × ℝ ↦ A.gamma z.1 z.2) (Z, t) :=
      (A.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨Set.mem_univ _, ht, hmax⟩)).continuousAt
    have nT : ContinuousAt (fun z : ℝ × E ↦ A.gamma z.2 t) (t, Z) :=
      ContinuousAt.comp (x := (t, Z)) (f := fun z : ℝ × E ↦ (z.2, t)) hγ
        ((continuous_snd.prodMk continuous_const).continuousAt)
    have hI4 : ContinuousAt (fun z : ℝ × E ↦ A.gamma z.2 z.1) (t, Z) :=
      ContinuousAt.comp (x := (t, Z)) (f := fun z : ℝ × E ↦ (z.2, z.1)) hγ
        ((continuous_snd.prodMk continuous_fst).continuousAt)
    by_cases hmem : A.gamma Z t ∈ O
    · filter_upwards [nT.preimage_mem_nhds (hO.mem_nhds hmem)] with z hz
      exact Or.inl hz
    · have hne : A.gamma Z t ≠ q := by
        intro heq
        exact hmem (heq.symm ▸ hq)
      filter_upwards [hI4.eventually_ne hne] with z hz
      exact Or.inr hz
  obtain ⟨s, ⟨cHl, hsb⟩, hts⟩ := nonempty_nhds_inter_Ioi
    (iJ.and (isOpen_Iio.mem_nhds htb)) (not_isMax t)
  have hs : 0 < s := ht.trans hts
  have aJh : s < iE := hsb.trans hbmax
  obtain ⟨Z, j6, hmin⟩ := gMI
    jo hL aaJ ko A s hs aJh q
  have ao4 : (A.gamma Z s, s) ∈ Q := by
    exact ⟨Set.mem_singleton_iff.mpr j6, hts.le, hsb.le⟩
  have hnorm : ‖Z‖ ≤ R := by
    rw [norm_eq_sqrt_real_inner]
    exact hR Z s hs aJh ao4 hmin
  have hZ : Z ∈ K := by
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hnorm
  have hOZ : A.gamma Z t ∈ O := (cHl Z hZ).resolve_right (not_not_intro j6)
  exact ⟨A.gamma Z t, hOZ, Z,
    qff jo hL aaJ ko A Z t s ht hts aJh hmin,
    rfl⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qn M] [T3Space M]
  [SecondCountableTopology M]
set_option backward.isDefEq.respectTransparency false in
theorem y4C {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p) :
    Nonempty (alj F T iE p) := by
  letI : Bundle.RiemannianBundle (Qg (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  obtain ⟨G, hsource, yI, gMJ, mkP, htarget, htime⟩ :=
    y6g F jo T iE aaJ ko acn hL p A
  let j24 : ∀ z : M × ℝ, z ∈ G.target →
      aZQ F T iE p z.1 z.2 :=
    fun z hz => Classical.choose (qfd
      jo aaJ ko hL A G hsource yI mkP htarget htime z hz)
  have mkR : ∀ (z : M × ℝ) (hz : z ∈ G.target),
      (j24 z hz).path.curve = A.gamma (G.symm z).1 ∧
      (j24 z hz).neighborhood = G.target ∧
      (j24 z hz).representative =
        (fun w ↦ A.action (G.symm w).1 w.2 / (2 * Real.sqrt w.2)) := by
    intro z hz
    exact Classical.choose_spec (qfd
      jo aaJ ko hL A G hsource yI mkP htarget htime z hz)
  refine ⟨{
    toapa := A
    cSo := j25 jo aaJ ko A
    iCt := ?_
    d8X := ?_
    y4y := ?_
    fQP := ?_
    qc3 := ?_
    aJi := G
    cuh := hsource
    cgM := yI
    qdI := gMJ
    qdK := mkP
    qd4 := htarget
    fQO := htime
    o13 := y6h F jo T iE
      aaJ ko acn hL p A
    cBc := j24
    y4z := ?_
    y4A := ?_
    p4T := ?_
    fpq := ?_
    qei := ?_ }⟩
  · intro Z τ hτ hmax W
    exact y6i jo hL aaJ ko A Z τ hτ hmax W
  · intro Z τ hτ hmax
    exact qfe jo ko A Z τ hτ hmax
  · intro Z W b hb hmax
    exact y5v jo aaJ ko A Z W b hb hmax
  · intro τ hτ hmax q hq0 hmin
    exact gMK jo hL aaJ ko A τ hτ hmax q hq0 hmin
  · intro Q hQ hQt
    obtain ⟨R, hR, hbound⟩ := mkS F jo T iE
      aaJ ko acn hL p A Q hQ hQt
    refine ⟨R, hR, ?_⟩
    intro Z τ hτ hmax c3d hmin
    exact hbound Z τ hτ hmax c3d hmin
  · intro z hz
    intro s hs
    rw [(mkR z hz).1]
  · intro z hz
    rw [(mkR z hz).2.1]
  · intro z hz
    exact (mkR z hz).2.2
  · intro Z τ₂ hτ₂ τ₁ hτ₁ hle
    exact y6j jo hL aaJ ko A Z τ₂ hτ₂ τ₁ hτ₁ hle
  · intro a ha
    exact y6k F jo T iE aaJ ko acn hL p A a ha
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.je
open M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
local notation "Bilinear" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable def dUN (a b : Fin 3) : Bilinear →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ a))
private theorem pJT (B : abl)
    (theta : aZ) (c : ℝ) (a b : Fin 3) (y : V) :
    vh B (chartAt E₂ theta) y a b =
      dUN a b (amj B theta c
        (aqK.symm (y - (0, c)))) := by
  simp only [dUN, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, amj,
    bMn, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
private theorem xB7 (u : ℝ) (B : abl)
    (theta : aZ) (c : ℝ) (a b : Fin 3) (y : V) :
    vh B (chartAt E₂ theta) y a b -
        ab6 u (chartAt E₂ theta) y a b =
      dUN a b
        (amj B theta c (aqK.symm (y - (0, c))) -
          apG u (aqK.symm (y - (0, c)))) := by
  rw [map_sub, ← pJT,
    ← pqG u theta c]
  simp only [dUN, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, bMn,
    ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
theorem xB8
    (B : abl) (theta : aZ) (c : ℝ)
    (hB : Qc ℝ ∞ (amj B theta c) (0 : E))
    (a b : Fin 3) :
    Qc ℝ ∞ (fun y =>
      vh B (chartAt E₂ theta) y a b) (0, c) := by
  have jU : Qc ℝ ∞
      (fun y : V => aqK.symm (y - (0, c))) (0, c) :=
    aqK.symm.contDiff.contDiffAt.comp _
      (contDiffAt_id.sub contDiffAt_const)
  have hB' : Qc ℝ ∞ (amj B theta c)
      (aqK.symm ((0, c) - (0, c))) := by
    simpa only [sub_self, map_zero] using hB
  have hcomp : Qc ℝ ∞ (fun y : V =>
      amj B theta c (aqK.symm (y - (0, c))))
      (0, c) := hB'.comp (0, c) jU
  have h : Qc ℝ ∞ (fun y : V => dUN a b
      (amj B theta c (aqK.symm (y - (0, c)))))
      (0, c) := (dUN a b).contDiff.contDiffAt.comp (0, c) hcomp
  simpa only [← pJT] using h
theorem xB9 (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ) (B : abl)
      (theta : aZ) (c : ℝ),
      Qc ℝ ∞ (amj B theta c) (0 : E) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (amj B theta c) (0 : E) -
        iteratedFDeriv ℝ j (apG u) (0 : E)‖ ≤ A) →
      ∀ j ≤ m, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        vh B (chartAt E₂ theta) y a b -
          ab6 u (chartAt E₂ theta) y a b) (0, c)‖ ≤ C * A := by
  classical
  let V0 : ℝ := ∑ ab : Fin 3 × Fin 3, ‖dUN ab.1 ab.2‖
  let L : V →L[ℝ] E := aqK.symm.toContinuousLinearMap
  let H : ℝ := max 1 ‖L‖
  have hV0 : 0 ≤ V0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hH : 1 ≤ H := le_max_left _ _
  refine ⟨V0 * H ^ m, mul_nonneg hV0 (pow_nonneg (zero_le_one.trans hH) _), ?_⟩
  intro u B theta c hB A hA qO j hj a b
  let F : E → Bilinear := fun p =>
    amj B theta c p - apG u p
  have hF : Qc ℝ ∞ F (0 : E) :=
    hB.sub (b2f u).contDiffAt
  have cBT : ‖iteratedFDeriv ℝ j F (0 : E)‖ ≤ A := by
    dsimp only [F]
    rw [fun_iteratedFDeriv_sub_apply (hB.of_le (by exact_mod_cast le_top))
      ((b2f u).contDiffAt.of_le
        (by exact_mod_cast le_top))]
    exact qO j hj
  let f : E → ℝ := (dUN a b) ∘ F
  have hf : Qc ℝ ∞ f (0 : E) :=
    (dUN a b).contDiff.contDiffAt.comp _ hF
  have heval : ‖dUN a b‖ ≤ V0 :=
    Finset.single_le_sum
      (fun ab _ => norm_nonneg (dUN ab.1 ab.2)) (Finset.mem_univ (a, b))
  have aO6 : ‖iteratedFDeriv ℝ j f (0 : E)‖ ≤ V0 * A := by
    apply ((dUN a b).norm_iteratedFDeriv_comp_left
      hF (by exact_mod_cast le_top)).trans
    exact mul_le_mul heval cBT (norm_nonneg _) hV0
  have aoK : ‖L‖ ^ j ≤ H ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hH hj)
  have hfL : Qc ℝ (j : ℕ∞ω) f (L (0 : V)) := by
    simpa only [map_zero] using hf.of_le (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have hpre := L.fVg (x := (0 : V)) hfL
  have heq : (fun y => vh B (chartAt E₂ theta) y a b -
      ab6 u (chartAt E₂ theta) y a b) =
        fun y : V => (f ∘ L) (y - (0, c)) := by
    funext y
    exact xB7 u B theta c a b y
  rw [heq, iteratedFDeriv_comp_sub, sub_self]
  simp only [map_zero] at hpre
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f (0 : E)‖ * ‖L‖ ^ j := hpre
    _ ≤ (V0 * A) * H ^ m :=
      mul_le_mul aO6 aoK (pow_nonneg (norm_nonneg _) _) (mul_nonneg hV0 hA)
    _ = (V0 * H ^ m) * A := by ring
theorem xCa (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : ℝ}, u ≤ 0 →
      ∀ (B : abl) (theta : aZ) (c : ℝ),
      Qc ℝ ∞ (amj B theta c) (0 : E) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (amj B theta c) (0 : E) -
        iteratedFDeriv ℝ j (apG u) (0 : E)‖ ≤ A) →
      ah1 u B m (theta, c) ≤ K * A ^ 2 := by
  obtain ⟨C, hC, hcoeff⟩ := xB9 m
  obtain ⟨K, hK, zQ⟩ := xyu m
  refine ⟨K * C ^ 2, mul_nonneg hK (sq_nonneg _), ?_⟩
  intro u hu B theta c hB A hA qO
  have hb := zQ hu B theta c
    (xB8 B theta c hB) (C * A)
    (mul_nonneg hC hA) (hcoeff u B theta c hB A hA qO)
  exact hb.trans_eq (by ring)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.je
open rH
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem xze {u v d : ℝ}
    (hu : u ≤ 0) (hv : v ≤ 0) (hd : 0 ≤ d) (huv : |u - v| ≤ d)
    (i : Fin 3) :
    cnn u i ≤ (1 + d) * cnn v i := by
  have hpu : 0 < 2 * (1 - u) := by linarith
  have hpv : 0 < 2 * (1 - v) := by linarith
  have hdiff : u - v ≤ d := (le_abs_self _).trans huv
  have hprod : 2 * (1 - v) ≤ (1 + d) * (2 * (1 - u)) := by
    nlinarith only [hdiff, mul_nonneg hd (neg_nonneg.mpr hu)]
  have hinv : (2 * (1 - u))⁻¹ ≤ (1 + d) * (2 * (1 - v))⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hpu hpv]
    simpa only [one_mul] using hprod
  fin_cases i
  · exact hinv
  · exact hinv
  · change (1 : ℝ) ≤ (1 + d) * 1
    linarith
theorem xzf {u v d : ℝ}
    (hu : u ≤ 0) (hv : v ≤ 0) (hd : 0 ≤ d) (huv : |u - v| ≤ d)
    {r : ℕ} (q : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt E₂ q) (chartAt E₂ q q, s) T ≤
      (1 + d) ^ r *
        akP v (chartAt E₂ q) (chartAt E₂ q q, s) T := by
  rw [dEi (hu.trans_lt zero_lt_one),
    dEi (hv.trans_lt zero_lt_one), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r)))
    (fun i _ => (lN.eUs (hu.trans_lt zero_lt_one) (a i)).le)
    (fun i _ => xze hu hv hd huv (a i))
  have cOF : (∏ i, cnn u (a i)) ≤
      (1 + d) ^ r * ∏ i, cnn v (a i) := by
    simpa only [cnn, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hprod
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right cOF (sq_nonneg (T a))
noncomputable def eU4 (u v : ℝ) (B : abl) :
    abl :=
  fun z a b => B z a b + ada u z a b -
    ada v z a b
theorem pIN (u v : ℝ) (B : abl)
    (c : OpenPartialHomeomorph aZ E₂) (p : n6)
    (a b : Fin 3) :
    vh (eU4 u v B) c p a b =
      vh B c p a b + ab6 u c p a b -
        ab6 v c p a b := rfl
theorem xzg {epsilon u v : ℝ}
    {B : abl} (hB : akJ epsilon B) :
    akJ epsilon (eU4 u v B) := by
  intro q a b
  simp only [pIN]
  exact ((hB q a b).add (fUV u q a b).contDiffOn).sub
    (fUV v q a b).contDiffOn
theorem xzh {u v : ℝ}
    (hu : u < 1) (hv : v < 1) (B : abl) (q : aZ) (k : ℕ) :
    abt u (chartAt E₂ q) (eU4 u v B) k =
      abt v (chartAt E₂ q) B k := by
  have heq : b2e u (eU4 u v B) =
      b2e v B := by
    funext z a b
    simp only [b2e, eU4]
    ring
  rw [← gE7 hu, heq,
    gE7 hv]
theorem xzi (m : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {u v : ℝ}, u ≤ 0 → v ≤ 0 → |u - v| ≤ d →
      ∀ (B : abl) (z : e8),
        ah1 u (eU4 u v B) m z ≤
          (3 / 2 : ℝ) * ah1 v B m z := by
  have iJ : ∀ᶠ d : ℝ in 𝓝 0, (1 + d) ^ (m + 2) < (3 / 2 : ℝ) :=
    (show ContinuousAt (fun d : ℝ => (1 + d) ^ (m + 2)) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  obtain ⟨d0, hd0, hball⟩ := Metric.mem_nhds_iff.mp iJ
  let d := d0 / 2
  have hd : 0 < d := half_pos hd0
  have aoK : (1 + d) ^ (m + 2) ≤ (3 / 2 : ℝ) := by
    have hmem : d ∈ Metric.ball (0 : ℝ) d0 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd] using
        (half_lt_self hd0)
    exact (hball hmem).le
  refine ⟨d, hd, ?_⟩
  intro u v hu hv huv B z
  unfold ah1
  simp only [xzh
    (hu.trans_lt zero_lt_one) (hv.trans_lt zero_lt_one)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hkm : 2 + k ≤ m + 2 := by omega
  have xg := (pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + d by linarith) hkm).trans aoK
  exact (xzf hu hv hd.le huv z.1 z.2 _).trans
    (mul_le_mul_of_nonneg_right xg
      (lN.cl6 (hv.trans_lt zero_lt_one) z.1 z.2 _))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {G : boH H.generalized}
  {origin T A h c mu theta : ℝ} {center : (F.slice origin).carrier}
  (Q : cvd G (F.slice origin) (F.metric origin) center
    origin T A h c mu theta)
def cvd.gIj : Set G.toacL.Point :=
  {v | ∃ w : (G.realization.oZ.interval
      (ap5 origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval)).Point ×
        Q.source,
    w.2.val ∈ (F.metric origin).ball center (A * h / 2) ∧
    (w.1.val - origin) / h ^ 2 ≤ 1 / 2 ∧ ato G.realization Q.cylinder w = v}
theorem ddF.pMX
    (D : ddF H Q) (hA : 0 < A) (hh : 0 < h)
    (horigin : origin ∈ H.generalized.interval)
    (y : (H.generalized.slice origin).carrier)
    (hy : H.history.forward origin horigin y ∈ (F.metric origin).ball center (A * h / 2)) :
    ∃ width > 0, Q.gIj ∈
      𝓝[G.realization.e9.rW ⁻¹' Ioc origin (origin + width)]
        (⟨origin, y⟩ : H.generalized.point) := by
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  let b := (Q.top - origin) / h ^ 2
  have hb : 0 < b := div_pos (sub_pos.mpr Q.ixn) hsq
  let d := min (1 / 2) (b / 2)
  have hd : 0 < d := lt_min (by norm_num) (half_pos hb)
  have hdb : d < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  have a8Z : d ≤ 1 / 2 := min_le_left _ _
  have hopen : IsOpen ((F.metric origin).ball center (A * h / 2)) := by
    let : Bundle.RiemannianBundle
        (Qg (𝓡 3) : (F.slice origin).carrier → Type _) :=
      ⟨(F.metric origin).toRiemannianMetric⟩
    let : EMetricSpace (F.slice origin).carrier :=
      .ofRiemannianMetric (𝓡 3) (F.slice origin).carrier
    change IsOpen {z | edist center z < ENNReal.ofReal (A * h / 2)}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let V : TopologicalSpace.Opens (F.slice origin).carrier :=
    ⟨(F.metric origin).ball center (A * h / 2), hopen⟩
  have hVU : (V : Set (F.slice origin).carrier) ⊆ Q.source := by
    rw [Q.source_eq]
    intro z hz
    exact hz.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hA hh]))
  have cQ : Icc 0 d ⊆ Ico 0 ((D.originalTop - origin) / h ^ 2) := by
    intro s hs
    refine ⟨hs.1, (hs.2.trans_lt hdb).trans_le ?_⟩
    exact (div_le_div_iff_of_pos_right hsq).mpr (sub_le_sub_right D.jUN origin)
  have mo : Ioc 0 d ⊆ Q.interval.domain := by
    rw [D.aPg]
    intro s hs
    exact ⟨hs.1, hs.2.trans_lt hdb⟩
  have htime : ∀ s ∈ Icc 0 d, origin + s / (h⁻¹ ^ 2) ∈ H.generalized.interval := by
    intro s hs
    by_cases hz : s = 0
    · simpa only [hz, zero_div, add_zero] using horigin
    · exact D.agF s (mo ⟨lt_of_le_of_ne hs.1 (Ne.symm hz), hs.2⟩)
  have iJ := yiM H G.realization D.original Q.cylinder
    hd hVU cQ mo D.adn D.based htime D.agF D.forward horigin y hy
  refine ⟨d / (h⁻¹ ^ 2), div_pos hd Q.cylinder.iO, ?_⟩
  apply mem_of_superset iJ
  rintro v ⟨s, hs, z, hz, rfl⟩
  let w : (G.realization.oZ.interval
      (ap5 origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval)).Point ×
        Q.source :=
    ((bCH origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval).symm
      ⟨s, mo hs⟩, ⟨z, hVU hz⟩)
  refine ⟨w, hz, ?_, dUR G.realization Q.cylinder _ _⟩
  have lB : (w.1.val - origin) / h ^ 2 = s := by
    change (am6 (h⁻¹ ^ 2) origin s - origin) / h ^ 2 = s
    simp only [am6, inv_pow, div_inv_eq_mul, add_sub_cancel_left]
    exact mul_div_cancel_right₀ s hsq.ne'
  rw [lB]
  exact hs.2.trans a8Z
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem foT.cb3 {K : agd}
    {p : afC K} {nO cutoff smaller rho : ℝ}
    (produce : foT.{u} p nO cutoff rho)
    (cQ : smaller ≤ cutoff) :
    foT.{u} p nO smaller rho := by
  intro F O inputs D hnew nW
  exact produce F O (inputs.cb3 cQ) D hnew nW
theorem ylv
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c nO cutoff : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (aix : cutoff ≤ bwj p.setup.epsilon c nO)
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O) (D : bcN F O)
    (hnew : wO p.i ≤ D.time)
    (hcenter : (F.connection D.time).aF D.center < nO⁻¹ ^ 2)
    (ahL : ∀ (t : ℝ) (hT : t ∈ F.lG)
      [Nonempty (F.slice t).carrier], t ∈ abg O →
      wO (p.i - 1) ≤ t →
      ∀ i : Fin (F.event t hT).w6,
      ∀ x ∈ ((F.event t hT).caps i).carrier,
        c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF x) :
    Nonempty (eWh D (cCw B nO)) := by
  have ko := ylr p inputs D hnew hB hr akr
  apply ylw P P44 S D inputs.amQ
    hB baZ hr
    (akr.trans ((p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _))))
    hcenter.le (fun t ht => O.adn (ko ht).1)
    D.yls
  · intro t ht x tW
    have h := inputs.canonical t (ko ht).1
      (O.adn (ko ht).1) x tW
    simpa only [inputs.old.C_eq, hp.ayk] using h
  · intro t ht hT _ i x hx
    have hw := ko (Ioc_subset_Icc_self ht)
    have hdelta : F.parameters.delta t ≤ bwj F.parameters.epsilon c nO := by
      rw [inputs.old.aaX]
      exact (inputs.overlap t hw).trans aix
    exact (ixg F hw.1.1 hc hr hdelta).trans_le
      (ahL t hT hw.1 hw.2.1 i x hx)
theorem ylx
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c nO cutoff : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (aix : cutoff ≤ bwj p.setup.epsilon c nO)
    (ahL : ∀ (F : kW.{u}) (O : adG F),
      a4C p nO cutoff F O →
      ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
      t ∈ abg O → wO (p.i - 1) ≤ t →
      ∀ i : Fin (F.event t hT).w6,
      ∀ x ∈ ((F.event t hT).caps i).carrier,
        c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF x) :
    foT.{u} p nO cutoff (cCw B nO) := by
  intro F O inputs D hnew hcenter
  exact ylv P P44 S p hp hB baZ hc
    hr akr aix inputs D hnew hcenter (ahL F O inputs)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem ymU
    (j5 : aaM.{u} n) :
    Continuous (fun z : TotalSpace (Qa ℝ (Fin n)) G.Horizontal =>
      aKR G z.proj z.2.val) := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hI : ContMDiff ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (gI n).tangent ∞
      (fun z : TotalSpace (Qa ℝ (Fin n)) G.Horizontal =>
        TotalSpace.mk' (ahC n)
          (E := (Qg (gI n) : G.Point → Type _)) z.proj z.2.val) :=
    G.e9.dR9
  have h := (contMDiff_snd_tangentBundle_modelSpace ℝ (𝓘(ℝ, ℝ))).comp
    ((H.bdO.contMDiff_tangentMap (m := ∞) (by simp)).comp hI)
  exact h.continuous
theorem l9U
    (j5 : aaM.{u} n)
    {K : Set G.Point} (hK : Qk K) :
    ∃ CR bjh : ℝ, 0 ≤ CR ∧ 0 ≤ bjh ∧
      (∀ q ∈ K, ∀ v w : G.Horizontal q, |arB G.wC q v w| ≤
        CR * Real.sqrt (G.e9.q8.inner q v v) *
          Real.sqrt (G.e9.q8.inner q w w)) ∧
      ∀ q ∈ K, ∀ v : G.Horizontal q,
        |aKR G q v.val| ≤
          bjh * Real.sqrt (G.e9.q8.inner q v v) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : ∀ q, Qd (G.Horizontal q) := fun q =>
    (metric.toCore q).toNormedAddCommGroupOfTopology
      (metric.continuousAt q) (metric.isVonNBounded q)
  let : ∀ q, InnerProductSpace ℝ (G.Horizontal q) := fun q =>
    .ofCoreOfTopology (metric.toCore q) (metric.continuousAt q) (metric.isVonNBounded q)
  let : RiemannianBundle G.Horizontal := ⟨metric⟩
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  obtain ⟨C0, hC0⟩ := hK.bddAbove_image H.pZW.continuousOn
  let CR := (n : ℝ) * max C0 0
  have hCR : 0 ≤ CR := mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)
  have m5 (q : G.Point) (hq : q ∈ K) (v w : G.Horizontal q) :
      |arB G.wC q v w| ≤
        CR * Real.sqrt (G.e9.q8.inner q v v) *
          Real.sqrt (G.e9.q8.inner q w w) := by
    let S := G.slices (G.e9.rW q)
    let qs : S.Point := aOx G.slices q
    let D := G.wC.at1 (G.e9.rW q)
    let j := S.aoE qs
    have hnorm (a : G.Horizontal q) : S.abN.cV qs (j.symm a) =
        Real.sqrt (G.e9.q8.inner q a a) := by
      change Real.sqrt (S.abN.inner qs (j.symm a) (j.symm a)) = _
      rw [S.ahN]
      change Real.sqrt (G.e9.q8.inner q (j (j.symm a))
        (j (j.symm a))) = _
      exact congrArg (fun z : G.Horizontal q =>
        Real.sqrt (G.e9.q8.inner q z z)) (j.apply_symm_apply a)
    have h := D.fkP
      (H.dde (G.e9.rW q)) qs (j.symm v) (j.symm w)
    rw [D.aXU, hnorm, hnorm] at h
    change |arB G.wC q v w| ≤
      (n : ℝ) * bfH G.wC q *
        Real.sqrt (G.e9.q8.inner q v v) *
          Real.sqrt (G.e9.q8.inner q w w) at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left ((hC0 ⟨q, hq, rfl⟩).trans (le_max_left _ _))
      (Nat.cast_nonneg n)
  obtain ⟨C1, hC1⟩ := (l88 G hK 1).bddAbove_image
    (ymU j5).abs.continuousOn
  let bjh := max C1 0
  refine ⟨CR, bjh, hCR, le_max_right _ _, m5, ?_⟩
  intro q hq v
  by_cases hv : v = 0
  · subst v
    simp only [ZeroMemClass.coe_zero, aKR, map_zero,
      abs_zero, Real.sqrt_zero, mul_zero, le_refl]
  have alA : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : G.Horizontal q := ‖v‖⁻¹ • v
  have hw : G.e9.q8.inner q w w = 1 := by
    change inner ℝ (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1
    rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hbound : |aKR G q w.val| ≤ bjh := by
    apply (hC1 ⟨TotalSpace.mk' (Qa ℝ (Fin n)) q w,
      ⟨hq, hw.le⟩, rfl⟩).trans
    exact le_max_left _ _
  change |aKR G q (‖v‖⁻¹ • v.val)| ≤ bjh at hbound
  rw [aKR, map_smul, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr alA)] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound alA.le
  rw [← mul_assoc, mul_inv_cancel₀ alA.ne', one_mul] at hmul
  have hnorm : ‖v‖ = Real.sqrt (G.e9.q8.inner q v v) := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  simpa only [hnorm, mul_comm, aKR] using hmul
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem ynq
    (jo : kD.{0})
    (j5 : aaM.{u} n)
    (LG : bmH G)
    (E : acB G T x) (H : alT G T tau x E)
    (q0 : (G.slices (T - tau)).Point)
    {A : Set (G.slices (T - tau)).Point} (hA : IsOpen A)
    {B : Set (G.Horizontal x)} (hB : Qk B)
    (hBD : ∀ Z ∈ B, (Z, Real.sqrt tau) ∈ E.domain)
    (c3m : ∀ Z (hZB : Z ∈ B),
      ajV (E.path Z (Real.sqrt tau) (hBD Z hZB) (Real.sqrt_pos.mpr H.ai5)))
    (hmin : ∀ q ∈ A, ∃ p : zH G T 0 tau x q.val,
      ajV p)
    (w7 : ∀ q ∈ A, ∀ p : zH G T 0 tau x q.val,
      ajV p → ∃ Z ∈ B,
        EqOn p.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 tau) ∧
        aL4 E tau H.ai5.le q0 Z = q)
    {q : (G.slices (T - tau)).Point} (hq : q ∈ A)
    (hdiff : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q' : (G.slices (T - tau)).Point => aMx G T 0 tau x q'.val) q)
    (aFj : q ∉ aL4 E tau H.ai5.le q0 ''
      {Z | ∃ hZ : (Z, Real.sqrt tau) ∈ E.domain,
        ¬ Function.Bijective (E.differential Z (Real.sqrt tau) hZ)}) :
    q ∈ H.ahe '' H.carrier := by
  have l7 (Z : G.Horizontal x) (hZ : (Z, Real.sqrt tau) ∈ E.domain)
      (hpoint : aL4 E tau H.ai5.le q0 Z = q) :
      Function.Bijective (E.differential Z (Real.sqrt tau) hZ) := by
    by_contra hbad
    exact aFj ⟨Z, ⟨hZ, hbad⟩, hpoint⟩
  obtain ⟨p, hp⟩ := hmin q hq
  obtain ⟨Z, hZB, _, hpoint⟩ := w7 q hq p hp
  have hZD := hBD Z hZB
  have hbij := l7 Z hZD hpoint
  have aiS : ∀ W ∈ B,
      aL4 E tau H.ai5.le q0 W =
        aL4 E tau H.ai5.le q0 Z → W = Z := by
    intro W hWB hWZ
    have hWq := hWZ.trans hpoint
    exact yna jo j5 LG E H.ai5 q0
      hA hmin (hBD W hWB) hZD (hWq.symm ▸ hq) hWZ (c3m W hWB) (c3m Z hZB)
      (l7 W (hBD W hWB) hWq) hbij (hWq.symm ▸ hdiff)
  obtain ⟨e, hZe, heD, hef⟩ := ym3 E H.ai5.le q0 hZD hbij
  have aBd := ymT E H.ai5 q0 hA hB hBD
    hmin w7 hZD (hpoint.symm ▸ hq) aiS hbij e hZe heD hef
  have o7 : Z ∈ H.carrier := (H.bAB Z).mpr aBd
  refine ⟨Z, o7, ?_⟩
  have heq : H.ahe Z = aL4 E tau H.ai5.le q0 Z := by
    apply Subtype.ext
    exact (H.bPn Z o7).trans
      ((H.cgc Z o7).trans (c3l E H.ai5.le q0 hZD).symm)
  exact heq.trans hpoint
theorem ym2
    (jo : kD.{0})
    (j5 : aaM.{u} n)
    (LG : bmH G)
    (E : acB G T x) (H : alT G T tau x E)
    (q0 : (G.slices (T - tau)).Point)
    {A : Set (G.slices (T - tau)).Point} (hA : IsOpen A)
    {B : Set (G.Horizontal x)} (hB : Qk B)
    (hBD : ∀ Z ∈ B, (Z, Real.sqrt tau) ∈ E.domain)
    (c3m : ∀ Z (hZB : Z ∈ B),
      ajV (E.path Z (Real.sqrt tau) (hBD Z hZB) (Real.sqrt_pos.mpr H.ai5)))
    (hmin : ∀ q ∈ A, ∃ p : zH G T 0 tau x q.val,
      ajV p)
    (w7 : ∀ q ∈ A, ∀ p : zH G T 0 tau x q.val,
      ajV p → ∃ Z ∈ B,
        EqOn p.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 tau) ∧
        aL4 E tau H.ai5.le q0 Z = q)
    (hlip : ∀ q ∈ A,
      q ∉ aL4 E tau H.ai5.le q0 ''
        {Z | ∃ hZ : (Z, Real.sqrt tau) ∈ E.domain,
          ¬ Function.Bijective (E.differential Z (Real.sqrt tau) hZ)} →
      ∃ S : Set (Qa ℝ (Fin n)), IsOpen S ∧ extChartAt (𝓡 n) q q ∈ S ∧
        S ⊆ (extChartAt (𝓡 n) q).target ∧
        ∃ K : ℝ≥0, LipschitzOnWith K
          ((fun q' : (G.slices (T - tau)).Point => aMx G T 0 tau x q'.val) ∘
            (extChartAt (𝓡 n) q).symm) S) :
    m7 (G.slices (T - tau)).abN
      (A \ H.ahe '' H.carrier) = 0 := by
  let C := aL4 E tau H.ai5.le q0 ''
    {Z | ∃ hZ : (Z, Real.sqrt tau) ∈ E.domain,
      ¬ Function.Bijective (E.differential Z (Real.sqrt tau) hZ)}
  let N := {q : (G.slices (T - tau)).Point | q ∈ A \ C ∧
    ¬ MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q' : (G.slices (T - tau)).Point => aMx G T 0 tau x q'.val) q}
  have hN : m7 (G.slices (T - tau)).abN N = 0 :=
    ynj (G.slices (T - tau)).abN
      (A \ C) (fun q hq => hlip q hq.1 hq.2)
  have hC : m7 (G.slices (T - tau)).abN C = 0 :=
    ynh E H.ai5.le q0
  apply measure_mono_null _ (measure_union_null hN hC)
  intro q hq
  by_cases hc : q ∈ C
  · exact Or.inr hc
  by_cases hd : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ))
      (fun q' : (G.slices (T - tau)).Point => aMx G T 0 tau x q'.val) q
  · exact (hq.2 (ynq jo j5 LG E H q0 hA hB hBD
      c3m hmin w7 hq.1 hd hc)).elim
  · exact Or.inl ⟨⟨hq.1, hc⟩, hd⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem w1D {g0 : k5}
    (F : ao0 g0) (P : byI) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ t ∈ Ico (F.lifetime / 2) F.lifetime,
      ∀ p : cZ, ∀ r : ℝ, 0 < r → r ≤ Real.sqrt (F.lifetime / 8) →
        (∀ s ∈ Ioc (t - r ^ 2) t, ∀ q ∈ (F.flow.metric t).ball p r,
          |(F.flow.connection s).iQ q| ≤ r⁻¹ ^ 2) →
        ENNReal.ofReal (kappa * r ^ 3) ≤
          m7 (F.flow.metric t) ((F.flow.metric t).ball p r) := by
  obtain ⟨l0, V, hl0, hV, wD⟩ := w1E F P.curvature
  obtain ⟨U15⟩ := P.cnb_generalized F.lifetime l0 V F.ayl hl0 hV
  obtain ⟨R, asq⟩ := w1F F P
  let I := aST F
  let G := aY6 R asq
  obtain ⟨w1G⟩ := P.exponential (I.domain × cZ) (fun z => z.1.val) I G
  refine ⟨U15.kappa, U15.aqS, ?_⟩
  intro t ht p r hr hr0 kq
  have ht0 : t ∈ Ioo 0 F.lifetime := ⟨by linarith [ht.1, F.ayl], ht.2⟩
  have hT : t ∈ I.domain := ⟨ht0.1.le, ht.2⟩
  have oO : 0 < F.lifetime / 8 := by linarith [F.ayl]
  have kB : 0 < t - F.lifetime / 8 := by linarith [ht.1, F.ayl]
  have hmax : t - F.lifetime / 8 < t := by linarith
  have lB : t - (t - F.lifetime / 8) = F.lifetime / 8 := by ring
  have hmem : t - (t - F.lifetime / 8) ∈ I.domain := by
    rw [lB]
    exact ⟨oO.le, by linarith [F.ayl]⟩
  have bOk : r ^ 2 ≤ F.lifetime / 8 := by
    calc
      r ^ 2 ≤ (Real.sqrt (F.lifetime / 8)) ^ 2 :=
        (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mpr hr0
      _ = _ := Real.sq_sqrt oO.le
  have hI : Icc (t - r ^ 2) t ⊆ I.domain := by
    intro s hs
    exact ⟨by linarith [hs.1, ht.1, F.ayl], hs.2.trans_lt ht.2⟩
  obtain ⟨out⟩ := w1H F P R asq ht0
  obtain ⟨Omega, aoV, z9, uj⟩ := wD t ht out.L out.eQv out.V p
  have hex := w1w (I := I) (F := F.flow) R asq w1G
    out.L hT kB hmax.le p
  have hbase : R.product.amx.tol9 (⟨t, hT⟩, p) =
      (R.product.ag2 ⟨t, hT⟩ p).val := by
    rw [R.product.bIM, R.product.b1d]
  rw [hbase] at hex
  obtain ⟨E, ⟨H⟩⟩ := hex
  have C := P.bkE cZ (R.product.slices t).Point
    (F.flow.metric t) (R.product.slices t).abN
    (R.product.ag2 ⟨t, hT⟩) 1 zero_lt_one
    (irh R.product ⟨t, hT⟩)
  have hclosed := wRB F.flow
    (show t - r ^ 2 < t by nlinarith [sq_pos_of_pos hr]) hI
    ((F.flow.metric t).ball p r) kq
  obtain ⟨B⟩ := w1b (I := I) (F := F.flow)
    R asq hT p hr C hI hclosed
  obtain ⟨configuration⟩ := w1o (I := I) (F := F.flow)
    R asq hT p out E H C (eTQ F P.curvature hT)
    hmax (show t - F.lifetime / 8 ≤ F.lifetime by linarith [ht.2])
    (show r ^ 2 ≤ t - F.lifetime / 8 by linarith [ht.1, F.ayl])
    hmem aoV (by simpa only [lB] using z9) uj B
  have hbound := U15.estimate (I.domain × cZ) (fun z => z.1.val) I G t
    (R.product.ag2 ⟨t, hT⟩ p) E r (lQT t r hr)
    (lQU (F.flow.metric t) p r) B configuration
  change ENNReal.ofReal (U15.kappa * r ^ 3) ≤
    m7 (R.product.slices t).abN
      ((R.product.slices t).abN.ball (R.product.ag2 ⟨t, hT⟩ p) r)
    at hbound
  rwa [lM5 R.product ⟨t, hT⟩ C] at hbound
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.rH
theorem wE5
    (P : aqZ.{u})
    {constants : agd} (setup : a76 constants)
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    {nO cbS theta : ℝ} (hr : 0 < nO) (hinner : 0 < cbS)
    (lX : 0 < theta) (a4a : theta < 1)
    {start A eta : ℝ} {aA4 : ℕ → ℝ}
    (X : ∀ n, dEc.{u}
      setup start nO A eta theta (aA4 n) cbS)
    (cJy : Tendsto aA4 atTop (𝓝 0))
    (jh : Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0))
    {c : ℝ} (hc : 0 ≤ c) (bBR : c ≤ theta)
    (hlim : Tendsto (fun n => (X n).sample.lifetime) atTop (𝓝 c)) :
    ∃ R0 K : ℝ, cbS < R0 ∧ 0 < K ∧
      ∃ T : ℝ, 0 < T ∧ c < T ∧ cnh X R0 T K := by
  obtain ⟨wE6, gEH, Ki, wE7, _hRinitial, jrr, hKi, z5⟩ :=
    wE8 P setup standard hr hinner
  obtain ⟨wE9, increment, K, _hinnerRestart, _hRrestart, dMo, hK, lKU,
    bql⟩ := wFa P setup standard unique hr hinner
      lX a4a hKi
  let R0 := max wE6 wE9
  have awR : cnh X R0 gEH K :=
    (z5 start A eta theta X cJy jh).mono (le_max_left _ _) le_rfl lKU
  have hstep (T : ℝ) (hT : 0 < T) (hTc : T ≤ c)
      (agz : cnh X R0 T K) :
      cnh X R0 (T + increment) K :=
    bql start A eta X cJy jh c hc bBR hlim R0 T
      (le_max_right _ _) hT hTc agz
  refine ⟨R0, K, wE7.trans_le (le_max_left _ _), hK, ?_⟩
  by_contra! hnot
  have j4 (T : ℝ) (hT : 0 < T) (agz : cnh X R0 T K) : T ≤ c := by
    by_contra hgt
    exact hnot T hT (lt_of_not_ge hgt) agz
  have ao2 (n : ℕ) : cnh X R0 (gEH + (n : ℝ) * increment) K := by
    induction n with
    | zero => simpa using awR
    | succ n hn =>
      have mo : 0 < gEH + (n : ℝ) * increment :=
        add_pos_of_pos_of_nonneg jrr (mul_nonneg (Nat.cast_nonneg n) dMo.le)
      have hnext := hstep _ mo (j4 _ mo hn) hn
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using hnext
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - gEH) / increment)
  have dTR : c < gEH + (n : ℝ) * increment := by
    have hmul := (div_lt_iff₀ dMo).mp hn
    linarith
  have mo : 0 < gEH + (n : ℝ) * increment :=
    add_pos_of_pos_of_nonneg jrr (mul_nonneg (Nat.cast_nonneg n) dMo.le)
  exact hnot _ mo dTR (ao2 n)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
theorem wFc
    (P : aqZ.{u})
    {constants : agd} (setup : a76 constants)
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    {start nO A eta theta cbS : ℝ}
    (hA : 0 < A) (wFd : 0 < eta) (lX : 0 < theta) (a4a : theta < 1)
    {aA4 : ℕ → ℝ}
    (X : ∀ n, dEc.{u}
      setup start nO A eta theta (aA4 n) cbS)
    (cJy : Tendsto aA4 atTop (𝓝 0))
    (jh : Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0))
    {c R0 T K : ℝ} (hc : 0 ≤ c) (bBR : c ≤ theta)
    (hlim : Tendsto (fun n => (X n).sample.lifetime) atTop (𝓝 c))
    (lKV : cbS < R0) (hT : 0 < T) (hcT : c < T) (hK : 0 < K)
    (agz : cnh X R0 T K) : False := by
  obtain ⟨poo, accuracy, compact, wFe, aHs, hcompact, lU, halt⟩ :=
    wFf P standard (eta := eta)
      hA lX.le a4a hK
  let R := max R0 poo
  have hR0 : R0 ≤ R := le_max_left _ _
  have lKW : poo ≤ R := le_max_right _ _
  obtain ⟨adu, aeY, aqQ, aPB, csR⟩ := halt R lKW
  let closedBall := {x : cZ |
    setup.n5.metric.edist 0 x ≤ ENNReal.ofReal A}
  have hclosed : Qk closedBall :=
    M36.byJ setup.n5 hA.le
  have poq : 0 < eta ^ 2 := sq_pos_of_pos wFd
  have aaW := lKX P standard unique agz jh hlim
    hT hK lX a4a hc bBR hcompact aHs
  have qO := wFg P standard unique agz jh hlim
    hT hK lX a4a hc bBR ⌊eta⁻¹⌋₊ hclosed poq
  have hfalse : ∀ᶠ _n in (atTop : Filter ℕ), False := by
    filter_upwards [agz R hR0, cJy.eventually (gt_mem_nhds aPB),
      jh.eventually (gt_mem_nhds aqQ), hlim.eventually (gt_mem_nhds hcT),
      aaW, qO] with n hn lKY fUC jNI wFh wFi
    obtain ⟨D⟩ := hn
    have iqp : (X n).sample.radius ≤ D.outer.radius := by
      rw [(X n).chf, D.chf]
      exact lKV.le.trans hR0
    have bcr : D.outer.lifetime = (X n).sample.lifetime :=
      le_antisymm ((X n).sample.wFj D.outer iqp)
        (by simpa only [min_eq_left jNI.le] using D.iqo)
    have htime {s : ℝ} (hs : s ∈ Ico (0 : ℝ) D.outer.lifetime) :
        s ∈ Ico (0 : ℝ) (min (X n).sample.lifetime T) := by
      rw [min_eq_left jNI.le, ← bcr]
      exact hs
    have kq : ∀ s ∈ Ico (0 : ℝ) D.outer.lifetime, ∀ y,
        (D.outer.ordinary.flow.connection s).iQ y ≤ K :=
      fun s hs y => D.curvature s (htime hs) y
    have hsource {x : cZ}
        (hx : x ∈ setup.n5.metric.ball 0 R) : x ∈ D.outer.chart.source := by
      rwa [D.outer.toaSi.source_eq, D.chf]
    have wFk := fun s (hs : s ∈ Ico (0 : ℝ) D.outer.lifetime)
        x (hx : x ∈ compact) =>
      wFh D.outer.toaSi D.ev5 s (htime hs) hs.2 x hx
        (hsource ((lU hx).trans_le (ENNReal.ofReal_le_ofReal lKW)))
    have acg : ∃ bound : ℝ, bound < eta ^ 2 ∧
        ∀ s (hs : s ∈ Ico (0 : ℝ) D.outer.lifetime),
        ∀ x ∈ (X n).data.flow.n5.metric.ball 0 A,
          aYV ((X n).data.observation.anT.metric s)
            ((X n).data.observation.anT.connection s)
            (fun y v => D.outer.cylinder.abL s hs (D.outer.chart y)
              (mfderiv (𝓡 3) (𝓡 3) D.outer.chart y (v 0))
              (mfderiv (𝓡 3) (𝓡 3) D.outer.chart y (v 1))) ⌊eta⁻¹⌋₊ x ≤ bound := by
      refine ⟨eta ^ 2 / 2, half_lt_self poq, ?_⟩
      intro s hs x hx
      have hxA : x ∈ setup.n5.metric.ball 0 A := by
        simpa only [(X n).data.cBO.alW] using hx
      have jNJ : x ∈ closedBall := by
        have wFl : setup.n5.metric.edist 0 x < ENNReal.ofReal A := hxA
        change setup.n5.metric.edist 0 x ≤ ENNReal.ofReal A
        exact wFl.le
      have c2x : x ∈ D.outer.chart.source :=
        hsource (hxA.trans_le (ENNReal.ofReal_le_ofReal (wFe.le.trans lKW)))
      have fUD : s ∈ Ico (0 : ℝ) 1 :=
        ⟨hs.1, (hs.2.trans_le
          (D.outer.cSU.trans (X n).data.iqq)).trans a4a⟩
      exact wFi D.outer.toaSi D.ev5 s (htime hs) hs.2
        x jNJ c2x ((X n).data.observation.anT.metric s)
        ((X n).data.wFm standard unique fUD)
        ((X n).data.observation.anT.connection s)
    have ace : (((X n).data.flow.event (X n).data.time (X n).data.cuL).vP
        (X n).data.cap).b9.epsilon ≤
          (X n).data.flow.aj5.cBN D.outer.eta := by
      simpa only [D.fUB] using (X n).wFn
    exact (X n).data.failure (csR (X n).data.flow (X n).data.observation setup
      (X n).data.cBO lKY.le (X n).data.time (X n).data.cuL
      (X n).data.cap (fun _ hs => (X n).data.gEI hs) (X n).data.amQ
      D.outer D.chf (by simpa only [D.fUB] using fUC.le) ace
      (X n).data.wFo kq wFk acg)
  exact hfalse.exists.choose_spec
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem itO (u : ℝ) (hu : u < 1)
    (p v : Qa ℝ (Fin 3)) (a : Fin 3) :
    (ayN u hu).inner p v (EuclideanSpace.basisFun (Fin 3) ℝ a) =
      ![32 * (1 - u) / (‖(wP p).1‖ ^ 2 + 4) ^ 2,
        32 * (1 - u) / (‖(wP p).1‖ ^ 2 + 4) ^ 2, 1] a * v a := by
  change bJw u p v (EuclideanSpace.basisFun (Fin 3) ℝ a) = _
  rw [dEJ, cTh]
  fin_cases a <;> simp [oK, EuclideanSpace.inner_single_right,
    itP, itQ]
theorem w5r (u : ℝ) (hu : u < 1) (q : aZ)
    (p : Qa ℝ (Fin 3)) (a b k : Fin 3) :
    fderiv ℝ (fun p : Qa ℝ (Fin 3) => (ayN u hu).inner p
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
        p (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      fderiv ℝ (fun p : n6 =>
        ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b)
        (wP p) (oK k) := by
  simp_rw [eUr u hu q]
  have hd := ((a22 u q a b).differentiable (by simp)
    (wP p)).hasFDerivAt.comp p wP.hasFDerivAt
  convert! congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ] ℝ =>
    L (EuclideanSpace.basisFun (Fin 3) ℝ k)) hd.fderiv using 1
  exact congrArg (fderiv ℝ (fun p : n6 =>
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b)
      (wP p)) (cTh k).symm
theorem lRV (u : ℝ) (hu : u < 1)
    (D : aO (ayN u hu)) (q : aZ)
    (p : Qa ℝ (Fin 3)) (a b d : Fin 3) :
    (D.aeZ (EuclideanSpace.basisFun (Fin 3) ℝ b)
      (EuclideanSpace.basisFun (Fin 3) ℝ d) p) a =
      akc u (chartAt (Qa ℝ (Fin 2)) q)
        (wP p) a b d := by
  have hk := D.bZK p (EuclideanSpace.basisFun (Fin 3) ℝ b)
    (EuclideanSpace.basisFun (Fin 3) ℝ d) (EuclideanSpace.basisFun (Fin 3) ℝ a)
  change 2 * (ayN u hu).inner p
    (D.aeZ (EuclideanSpace.basisFun (Fin 3) ℝ b)
      (EuclideanSpace.basisFun (Fin 3) ℝ d) p) (EuclideanSpace.basisFun (Fin 3) ℝ a) = _ at hk
  rw [itO] at hk
  simp_rw [w5r u hu q] at hk
  have hsymm : (fun p : n6 =>
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b) =
      fun p => ab6 u (chartAt (Qa ℝ (Fin 2)) q) p b a := by
    funext p
    by_cases hab : a = b
    · subst b
      rfl
    · simp [gGt, Matrix.diagonal, hab, Ne.symm hab]
  rw [hsymm] at hk
  unfold akc
  rw [pyO hu]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [← hk]
  have ht : 1 - u ≠ 0 := by linarith
  have hp : ‖(wP p).1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  fin_cases a <;> norm_num <;> field_simp
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.lN
theorem fmp {u : ℝ} (hu : u < 1)
    (q : aZ) (B : abl) (p : n6)
    (hB : ∀ a b : Fin 3, Qc ℝ ∞ (fun y =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) y a b) p)
    (n : ℕ) (a : Fin (2 + n) → Fin 3) :
    Qc ℝ ∞ (fun y => abt u
      (chartAt (Qa ℝ (Fin 2)) q) B n y a) p := by
  induction n with
  | zero => exact (hB (a 0) (a 1)).sub (a22 u q _ _).contDiffAt
  | succ n ih =>
    apply ContDiffAt.sub
    · exact ((ih (fun i => a i.succ)).fderiv_right (by simp)).clm_apply contDiffAt_const
    · exact ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
        (bqS hu q j (a 0) (a i.succ)).contDiffAt.mul
          (ih (Function.update (fun k => a k.succ) i j))))
private theorem w53 {u : ℝ} (hu : u < 1)
    (q : aZ) (B C : abl) (p : n6)
    (hB : ∀ a b : Fin 3, Qc ℝ ∞ (fun y =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) y a b) p)
    (hC : ∀ a b : Fin 3, Qc ℝ ∞ (fun y =>
      vh C (chartAt (Qa ℝ (Fin 2)) q) y a b) p)
    (n : ℕ) (a : Fin (2 + (n + 1)) → Fin 3) :
    (fun y => abt u (chartAt (Qa ℝ (Fin 2)) q)
        B (n + 1) y a -
      abt u (chartAt (Qa ℝ (Fin 2)) q) C (n + 1) y a)
      =ᶠ[𝓝 p] (fun y =>
        fderiv ℝ (fun z => abt u
          (chartAt (Qa ℝ (Fin 2)) q) B n z (fun i => a i.succ) -
          abt u (chartAt (Qa ℝ (Fin 2)) q)
            C n z (fun i => a i.succ)) y (oK (a 0)) -
        ∑ i : Fin (2 + n), ∑ j : Fin 3,
          akc u (chartAt (Qa ℝ (Fin 2)) q)
            y j (a 0) (a i.succ) *
          (abt u (chartAt (Qa ℝ (Fin 2)) q)
              B n y (Function.update (fun k => a k.succ) i j) -
            abt u (chartAt (Qa ℝ (Fin 2)) q)
              C n y (Function.update (fun k => a k.succ) i j))) := by
  have hb := ((fmp hu q B p hB n
    (fun i => a i.succ)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hc := ((fmp hu q C p hC n
    (fun i => a i.succ)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [hb, hc] with y hby hcy
  rw [fderiv_fun_sub (hby.differentiableAt (by simp)) (hcy.differentiableAt (by simp))]
  simp only [abt, awk,
    sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact sub_sub_sub_comm _ _ _ _
theorem w54
    (order : ℕ) (u : ℕ → ℝ) (hu : ∀ k, u k < 1) (q : ℕ → aZ)
    (B C : ℕ → abl) (p : ℕ → n6)
    (p₀ : n6) (hp : Tendsto p atTop (𝓝 p₀))
    (hB : ∀ k a b, Qc ℝ ∞ (fun y => vh
      (B k) (chartAt (Qa ℝ (Fin 2)) (q k)) y a b) (p k))
    (hC : ∀ k a b, Qc ℝ ∞ (fun y => vh
      (C k) (chartAt (Qa ℝ (Fin 2)) (q k)) y a b) (p k))
    (nQ : ∀ m ≤ order, ∀ a b : Fin 3, Tendsto (fun k => iteratedFDeriv ℝ m
      (fun y => vh (B k)
        (chartAt (Qa ℝ (Fin 2)) (q k)) y a b -
        vh (C k)
          (chartAt (Qa ℝ (Fin 2)) (q k)) y a b) (p k)) atTop (𝓝 0))
    (n r : ℕ) (hnr : n + r ≤ order) (a : Fin (2 + n) → Fin 3) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y =>
      abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
          (B k) n y a -
        abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
          (C k) n y a) (p k)) atTop (𝓝 0) := by
  let T (n k : ℕ) (a : Fin (2 + n) → Fin 3) (y : n6) :=
    abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
        (B k) n y a -
      abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
        (C k) n y a
  let G (a b d : Fin 3) (y : n6) :=
    akc 0 (chartAt (Qa ℝ (Fin 2)) (q 0)) y a b d
  have hG (a b d : Fin 3) : ContDiff ℝ ∞ (G a b d) :=
    bqS zero_lt_one (q 0) a b d
  have aQ4 (k : ℕ) (a b d : Fin 3) (y : n6) :
      akc (u k) (chartAt (Qa ℝ (Fin 2)) (q k)) y a b d =
        G a b d y := by
    change _ = akc 0 _ y a b d
    rw [ewI (hu k), ewI zero_lt_one]
  have hT (n k : ℕ) (a : Fin (2 + n) → Fin 3) : Qc ℝ ∞ (T n k a) (p k) :=
    (fmp (hu k) (q k) (B k) (p k) (hB k) n a).sub
      (fmp (hu k) (q k) (C k) (p k) (hC k) n a)
  change Tendsto (fun k => iteratedFDeriv ℝ r (T n k a) (p k)) atTop (𝓝 0)
  induction n generalizing r with
  | zero =>
    simpa only [T, abt, sub_sub_sub_cancel_right] using
      nQ r (by omega) (a 0) (a 1)
  | succ n ih =>
    let tail : Fin (2 + n) → Fin 3 := fun i => a i.succ
    let upd (i : Fin (2 + n)) (j : Fin 3) := Function.update tail i j
    let D (k : ℕ) (y : n6) :=
      fderiv ℝ (T n k tail) y (oK (a 0))
    let H (k : ℕ) (i : Fin (2 + n)) (j : Fin 3) (y : n6) :=
      G j (a 0) (a i.succ) y * T n k (upd i j) y
    have hD (k : ℕ) : Qc ℝ ∞ (D k) (p k) :=
      ((hT n k tail).fderiv_right (by simp)).clm_apply contDiffAt_const
    have hH (k : ℕ) (i : Fin (2 + n)) (j : Fin 3) :
        Qc ℝ ∞ (H k i j) (p k) :=
      (hG j (a 0) (a i.succ)).contDiffAt.mul (hT n k (upd i j))
    have hsum (k : ℕ) : Qc ℝ ∞
        (fun y => ∑ i : Fin (2 + n), ∑ j : Fin 3, H k i j y) (p k) :=
      ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => hH k i j))
    have hrec (k : ℕ) : T (n + 1) k a =ᶠ[𝓝 (p k)]
        (fun y => D k y - ∑ i : Fin (2 + n), ∑ j : Fin 3, H k i j y) := by
      simpa only [T, D, H, tail, upd, aQ4] using
        w53 (hu k) (q k) (B k) (C k) (p k) (hB k) (hC k) n a
    have a6o : Tendsto (fun k => iteratedFDeriv ℝ r (D k) (p k)) atTop (𝓝 0) := by
      have h := lQ8
        (f := fun k => T n k tail) (f₀ := fun _ => (0 : ℝ)) (p₀ := p₀)
        r (oK (a 0)) contDiffAt_const
        (Eventually.of_forall fun k => hT n k tail) (by
          simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using ih (r + 1) (by omega) tail)
      simpa using h
    have jRi (i : Fin (2 + n)) (j : Fin 3) :
        Tendsto (fun k => iteratedFDeriv ℝ r (H k i j) (p k)) atTop (𝓝 0) := by
      have h := fmc
        (f := fun _ => G j (a 0) (a i.succ)) (f₀ := G j (a 0) (a i.succ))
        (g := fun k => T n k (upd i j)) (g₀ := fun _ => (0 : ℝ)) (p₀ := p₀) r
        (hG j (a 0) (a i.succ)).contDiffAt contDiffAt_const
        (Eventually.of_forall fun _ => (hG j (a 0) (a i.succ)).contDiffAt)
        (Eventually.of_forall fun k => hT n k (upd i j))
        (fun m _ => ((hG j (a 0) (a i.succ)).contDiffAt.continuousAt_iteratedFDeriv
          (by exact_mod_cast le_top (a := (m : ℕ∞)))).tendsto.comp hp)
        (fun m hm => by
          simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using ih m (by omega) (upd i j))
      simpa only [mul_zero, iteratedFDeriv_fun_zero, Pi.zero_apply] using h
    have jtl : Tendsto (fun k => ∑ i : Fin (2 + n), ∑ j : Fin 3,
        iteratedFDeriv ℝ r (H k i j) (p k)) atTop
        (𝓝 (∑ _i : Fin (2 + n), ∑ _j : Fin 3,
          (0 : n6 [×r]→L[ℝ] ℝ))) := by
      apply tendsto_finsetSum
      intro i _
      exact tendsto_finsetSum _ (fun j _ => jRi i j)
    simp only [Finset.sum_const_zero] at jtl
    have heq (k : ℕ) : iteratedFDeriv ℝ r (T (n + 1) k a) (p k) =
        iteratedFDeriv ℝ r (D k) (p k) -
          ∑ i : Fin (2 + n), ∑ j : Fin 3, iteratedFDeriv ℝ r (H k i j) (p k) := by
      have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
      rw [((hrec k).iteratedFDeriv ℝ r).eq_of_nhds,
        fun_iteratedFDeriv_sub_apply ((hD k).of_le hr) ((hsum k).of_le hr),
        iteratedFDeriv_fun_sum_apply (fun i _ =>
          (ContDiffAt.sum (fun j _ => hH k i j)).of_le hr)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact iteratedFDeriv_fun_sum_apply (fun j _ => (hH k i j).of_le hr)
    have hout := a6o.sub jtl
    simp only [sub_zero] at hout
    exact hout.congr' (Eventually.of_forall fun k => (heq k).symm)
noncomputable def dUm (u : ℝ) (B C : abl)
    (order : ℕ) (z : e8) : ℝ :=
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  ∑ n ∈ Finset.range (order + 1), akP u c p
    (fun a => abt u c B n p a -
      abt u c C n p a)
theorem w55 {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) {r : ℕ} (T S : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) T ≤
      2 * akP u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) S +
      2 * akP u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) (fun a => T a - S a) := by
  simp only [cuO hu, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hw : 0 ≤ ∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i) :=
    Finset.prod_nonneg (fun i _ => (eUs hu (a i)).le)
  have hs : (T a) ^ 2 ≤ 2 * (S a) ^ 2 + 2 * (T a - S a) ^ 2 := by
    nlinarith [sq_nonneg (T a - 2 * S a)]
  convert mul_le_mul_of_nonneg_left hs hw using 1
  ring
theorem w56 {u : ℝ} (hu : u < 1)
    (B C : abl) (order : ℕ) (z : e8) :
    ah1 u B order z ≤
      2 * ah1 u C order z +
        2 * dUm u B C order z := by
  unfold ah1 dUm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ =>
    w55 hu z.1 z.2 _ _)
theorem jRj
    (order : ℕ) (u : ℕ → ℝ) (hu : ∀ k, u k < 1) (u₀ : ℝ) (hu₀ : u₀ < 1)
    (itT : Tendsto u atTop (𝓝 u₀)) (q : ℕ → aZ)
    (B C : ℕ → abl) (s : ℕ → ℝ) (s₀ : ℝ)
    (hs : Tendsto s atTop (𝓝 s₀))
    (hB : ∀ k a b, Qc ℝ ∞ (fun y => vh
      (B k) (chartAt (Qa ℝ (Fin 2)) (q k)) y a b) (0, s k))
    (hC : ∀ k a b, Qc ℝ ∞ (fun y => vh
      (C k) (chartAt (Qa ℝ (Fin 2)) (q k)) y a b) (0, s k))
    (nQ : ∀ m ≤ order, ∀ a b : Fin 3, Tendsto (fun k => iteratedFDeriv ℝ m
      (fun y => vh (B k)
        (chartAt (Qa ℝ (Fin 2)) (q k)) y a b -
        vh (C k)
          (chartAt (Qa ℝ (Fin 2)) (q k)) y a b) (0, s k)) atTop (𝓝 0)) :
    Tendsto (fun k => dUm (u k) (B k) (C k)
      order (q k, s k)) atTop (𝓝 0) := by
  have hw (a : Fin 3) : Tendsto
      (fun k => ![(2 * (1 - u k))⁻¹, (2 * (1 - u k))⁻¹, 1] a) atTop
      (𝓝 (![(2 * (1 - u₀))⁻¹, (2 * (1 - u₀))⁻¹, 1] a)) := by
    have hinv := (tendsto_const_nhds.mul (tendsto_const_nhds.sub itT)).inv₀
      (show (2 : ℝ) * (1 - u₀) ≠ 0 by positivity)
    fin_cases a <;> first | exact hinv | exact tendsto_const_nhds
  have xO (n : ℕ) (hn : n ≤ order) (a : Fin (2 + n) → Fin 3) :
      Tendsto (fun k => abt (u k)
        (chartAt (Qa ℝ (Fin 2)) (q k)) (B k) n (0, s k) a -
        abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
          (C k) n (0, s k) a) atTop (𝓝 0) := by
    have h := w54 order u hu q B C
      (fun k => (0, s k)) (0, s₀) (tendsto_const_nhds.prodMk_nhds hs)
      hB hC nQ n 0 (by omega) a
    have he := ((continuousMultilinearCurryFin0 ℝ n6 ℝ).continuous.tendsto
      0).comp h
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply, map_zero] using he
  have hterm (n : ℕ) (hn : n ∈ Finset.range (order + 1)) :
      Tendsto (fun k => ∑ a : Fin (2 + n) → Fin 3,
        (∏ i, ![(2 * (1 - u k))⁻¹, (2 * (1 - u k))⁻¹, 1] (a i)) *
          (abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
              (B k) n (0, s k) a -
            abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
              (C k) n (0, s k) a) ^ 2) atTop (𝓝 0) := by
    have ht (a : Fin (2 + n) → Fin 3) :=
      (tendsto_finsetProd Finset.univ (fun i _ => hw (a i))).mul
        ((xO n (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hn) a).pow 2)
    have hz := tendsto_finsetSum Finset.univ (fun a _ => ht a)
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero] using hz
  have hsum := tendsto_finsetSum (Finset.range (order + 1)) hterm
  simp only [Finset.sum_const_zero] at hsum
  convert hsum using 1
  funext k
  unfold dUm
  simp only [aLa]
  apply Finset.sum_congr rfl
  intro n _
  simpa only [aLa] using cuO (hu k)
    (q k) (s k) (fun a => abt (u k)
      (chartAt (Qa ℝ (Fin 2)) (q k)) (B k) n (0, s k) a -
        abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
          (C k) n (0, s k) a)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem w51 {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) {r : ℕ}
    (T : n6 → (Fin r → Fin 3) → ℝ)
    (hT : ∀ a, Qc ℝ ∞ (fun p => T p a) (0, s))
    (a : Fin (r + 1) → Fin 3) (v : n6) :
    fderiv ℝ (fun p => awk u
      (chartAt (Qa ℝ (Fin 2)) q) T p a) (0, s) v =
      fderiv ℝ (fun p => fderiv ℝ (fun x => T x (fun i => a i.succ)) p
        (oK (a 0))) (0, s) v -
      ∑ i : Fin r, ∑ j : Fin 3,
        fderiv ℝ (fun p => akc u
          (chartAt (Qa ℝ (Fin 2)) q) p j (a 0) (a i.succ)) (0, s) v *
          T (0, s) (Function.update (fun k => a k.succ) i j) := by
  classical
  have fO := (((hT (fun i => a i.succ)).fderiv_right (m := ∞)
    (by simp)).clm_apply (contDiffAt_const
      (c := oK (a 0)))).differentiableAt (by simp)
  have hc (i : Fin r) (j : Fin 3) :=
    ((bqS hu q j (a 0) (a i.succ)).differentiable
      (by simp) (0, s)).hasFDerivAt.mul
        ((hT (Function.update (fun k => a k.succ) i j)).differentiableAt
          (by simp)).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hc i j))
  have hd := fO.hasFDerivAt.sub hs
  unfold awk
  convert! congrArg (fun L : n6 →L[ℝ] ℝ => L v) hd.fderiv using 1
  simp [dBL, mul_comm]
theorem w5T {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) (B : abl)
    (hB : ∀ a b, Qc ℝ ∞ (fun p : n6 =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) p a b)
        (0, s)) (a : Fin 4 → Fin 3) :
    abt u (chartAt (Qa ℝ (Fin 2)) q)
      B 2 (0, s) a =
      fderiv ℝ (fun p => fderiv ℝ (fun x => abt u
        (chartAt (Qa ℝ (Fin 2)) q) B 0 x
          (fun i : Fin 2 => a i.succ.succ)) p (oK (a 1)))
        (0, s) (oK (a 0)) -
      ∑ i : Fin 2, ∑ j : Fin 3,
        fderiv ℝ (fun p => akc u
          (chartAt (Qa ℝ (Fin 2)) q) p j (a 1) (a i.succ.succ))
          (0, s) (oK (a 0)) *
        abt u (chartAt (Qa ℝ (Fin 2)) q)
          B 0 (0, s) (Function.update (fun k : Fin 2 => a k.succ.succ) i j) := by
  have hT (b : Fin 2 → Fin 3) : Qc ℝ ∞ (fun p =>
      abt u (chartAt (Qa ℝ (Fin 2)) q)
        B 0 p b) (0, s) :=
    (hB (b 0) (b 1)).sub (a22 u q (b 0) (b 1)).contDiffAt
  change awk u (chartAt (EuclideanSpace ℝ (Fin 2)) q)
    (abt u (chartAt (Qa ℝ (Fin 2)) q) B 1)
    (0, s) a = _
  rw [ePF]
  exact w51 hu q s _ hT
    (fun i : Fin 3 => a i.succ) (oK (a 0))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.ah5
variable {length : ℝ} {center : cZ}
theorem lSx (N : ah5 length center) :
    IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.coordinate
      (univ ×ˢ Ioo (-length) length) := by
  let P : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 cZ ∞ :=
    { toFun := N.coordinate
      invFun := N.inverse
      source := univ ×ˢ Ioo (-length) length
      target := N.carrier
      map_source' := fun z hz => N.baW ▸ mem_image_of_mem _ hz
      map_target' := fun x hx => ⟨mem_univ _, N.inverse_domain x hx⟩
      left_inv' := N.aZ1
      right_inv' := N.aZ2
      open_source := isOpen_univ.prod isOpen_Ioo
      open_target := N.rO
      contMDiffOn_toFun := N.av5
      contMDiffOn_invFun := N.yF }
  intro z
  exact ⟨P, z.property, fun _ _ => rfl⟩
theorem fWo (N : ah5 length center)
    (q : aZ) {p : Qa ℝ (Fin 3)}
    (hp : (lN.wP p).2 ∈ Ioo (-length) length) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (N.coordinate ∘ lN.ak1 q) p := by
  have hc := (N.lSx
    ⟨lN.ak1 q p, ⟨mem_univ _, hp⟩⟩).contMDiffAt
  exact hc.comp p (lN.chE q p)
theorem fmu (N : ah5 length center)
    (q : aZ) {p : Qa ℝ (Fin 3)}
    (hp : (lN.wP p).2 ∈ Ioo (-length) length) :
    (mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ lN.ak1 q) p).IsInvertible := by
  have hc := N.lSx
    ⟨lN.ak1 q p, ⟨mem_univ _, hp⟩⟩
  have hi : (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      N.coordinate (lN.ak1 q p)).IsInvertible :=
    ⟨hc.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  rw [mfderiv_comp p (hc.mdifferentiableAt (by simp))
    ((lN.chE q p).mdifferentiableAt (by simp))]
  exact hi.comp (lN.fWg q p)
theorem gGv (N : ah5 length center)
    (g : RiemannianMetric 3 cZ) (q : aZ)
    {p : Qa ℝ (Fin 3)}
    (hp : (lN.wP p).2 ∈ Ioo (-length) length) (a b : Fin 3) :
    g.c7 (N.coordinate ∘ lN.ak1 q) p
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      vh (oP g N.coordinate)
        (chartAt (Qa ℝ (Fin 2)) q) (lN.wP p) a b := by
  have hc := (N.lSx
    ⟨lN.ak1 q p, ⟨mem_univ _, hp⟩⟩).mdifferentiableAt (by simp)
  have hd := (lN.chE q p).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p hc hd
  have hv (i : Fin 3) :
      mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ lN.ak1 q) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.coordinate (lN.ak1 q p)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm
          (lN.wP p).1 (oK i).1,
          (oK i).2) := by
    have lC := lN.dEI q p (EuclideanSpace.basisFun (Fin 3) ℝ i)
    rw [lN.cTh] at lC
    refine Eq.trans (congrArg (fun L => L (EuclideanSpace.basisFun (Fin 3) ℝ i)) hcomp) ?_
    exact congrArg
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.coordinate (lN.ak1 q p)) lC
  exact congrArg₂ (fun v w => g.inner (N.coordinate (lN.ak1 q p)) v w) (hv a) (hv b)
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem w72
    {M : Type*} [Qb M] [Qe E3 M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (coordinate : e8 → M)
    (q : aZ) (p : E3) (a b : Fin 3)
    (hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate (ak1 q p)) :
    g.c7 (coordinate ∘ ak1 q) p
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      vh (oP g coordinate)
        (chartAt E2 q) (wP p) a b := by
  have hcomp := mfderiv_comp p (hc.mdifferentiableAt (by simp))
    ((chE q p).mdifferentiableAt (by simp))
  have hv (i : Fin 3) :
      mfderiv (𝓡 3) (𝓡 3) (coordinate ∘ ak1 q) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate (ak1 q p)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 q).symm (wP p).1
          (oK i).1, (oK i).2) := by
    have lC := dEI q p (EuclideanSpace.basisFun (Fin 3) ℝ i)
    rw [cTh] at lC
    exact (congrArg (fun L => L (EuclideanSpace.basisFun (Fin 3) ℝ i)) hcomp).trans
      (congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate
        (ak1 q p)) lC)
  exact congrArg₂ (fun v w => g.inner (coordinate (ak1 q p)) v w) (hv a) (hv b)
theorem w73
    {M : Type*} [Qb M] [Qe E3 M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (coordinate : e8 → M)
    {U : Set e8} (hU : IsOpen U)
    (hc : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate U)
    (q : aZ) (p : n6)
    (hp : ((chartAt E2 q).symm p.1, p.2) ∈ U) (a b : Fin 3) :
    Qc ℝ ∞ (fun y => vh
      (oP g coordinate) (chartAt E2 q) y a b) p := by
  have hdom : ak1 q (wP.symm p) ∈ U := by
    simpa only [ak1, ContinuousLinearEquiv.apply_symm_apply] using hp
  have u7 := (hc.contMDiffAt (hU.mem_nhds hdom)).comp
    (wP.symm p) (chE q _)
  have hg := g.aii u7
  have ha := hg.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))
  have hab := ha.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
  apply (hab.comp p wP.symm.contDiff.contDiffAt).congr_of_eventuallyEq
  have iJ := (fWf q p).continuousAt.preimage_mem_nhds
    (hU.mem_nhds hp)
  filter_upwards [iJ] with y hy
  have hdy : ak1 q (wP.symm y) ∈ U := by
    simpa only [ak1, ContinuousLinearEquiv.apply_symm_apply, mem_preimage] using hy
  simpa only [ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] using
    (w72 g coordinate q
      (wP.symm y) a b (hc.contMDiffAt (hU.mem_nhds hdy))).symm
theorem ewM
    {M : Type*} [Qb M] [Qe E3 M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (coordinate : e8 → M)
    (epsilon Q : ℝ)
    (hc : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)) :
    akJ epsilon
      (fun z v w => Q * oP g coordinate z v w) := by
  intro q a b p hp
  have hs := w73 g coordinate
    (isOpen_univ.prod isOpen_Ioo) hc q p ⟨mem_univ _, hp.2⟩ a b
  exact ((contDiffAt_const (c := Q)).mul hs).contDiffWithinAt
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
theorem ceW (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (p : cZ) (r : ℝ) :
    (ase ht).symm '' (F.metric t).ball p r =
      ((aNe F).metric t).ball ((ase ht).symm p) r := by
  change _ = (metric F t).ball ((ase ht).symm p) r
  simpa only [Real.sqrt_one, one_mul] using (dde P F ht).ceW p r
theorem volume_ball (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (p : cZ) (r : ℝ) :
    m7 ((aNe F).metric t)
      (((aNe F).metric t).ball ((ase ht).symm p) r) =
        m7 (F.metric t) ((F.metric t).ball p r) := by
  rw [← ceW P F ht p r]
  exact b4V P F ht _
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
theorem aO.w60
    {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M)
    (h : ∀ u v : Qg (𝓡 3) x, 0 ≤ D.jW x u v u v) :
    D.agn x = 0 := by
  apply max_eq_right
  apply neg_nonpos.mpr
  apply Real.sInf_nonneg
  rintro k ⟨u, v, _, rfl⟩
  exact h u v
namespace lN.aiF
theorem w61 (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) :
    (connection F t).agn ((ase ht).symm x) =
      (F.connection t).agn x :=
  Proofs.M13.lM1 (dde P F ht)
    (lSi F ht) (F.connection t) (connection F t) x
theorem w59 (P : aov) {g₀ : k5}
    (E : agj g₀) :
    lkt (aNe E.flow.base.flow) := by
  have hscalar (t : ℝ) (ht : t ∈ Ico 0 E.flow.base.lifetime)
      (x : (slice (Ico 0 E.flow.base.lifetime) t).carrier) :
      0 ≤ (aNe E.flow.base.flow).scalar ⟨t, x⟩ :=
    ((E.ahx ht x.val).trans_eq (scalar_eq P E.flow.base.flow ht x.val).symm).le
  have hneg (t : ℝ) (ht : t ∈ Ico 0 E.flow.base.lifetime)
      (x : (slice (Ico 0 E.flow.base.lifetime) t).carrier) :
      (connection E.flow.base.flow t).agn x = 0 :=
    (w61 P E.flow.base.flow ht x.val).trans
      ((E.flow.connection t).w60 x.val
        (E.bk5 t ht x.val))
  refine ⟨(fun t ht x => ⟨hscalar t ht x, hneg t ht x⟩), ?_⟩
  intro t ht x
  refine ⟨(by linarith [hscalar t ht x]), ?_⟩
  intro hpos
  exact (not_lt_of_ge (hneg t ht x).le hpos).elim
end lN.aiF
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
noncomputable def gGA {J : Set ℝ} (F : bY 3 cZ J)
    {a : ℝ} (ha : a ∈ J) (Q : ℝ) (hQ : 0 < Q) (I : Set ℝ)
    (U : Set (slice J a).carrier) (htime : ∀ s ∈ I, a + s / Q ∈ J) :
    abI (aNe F) (slice J a) a Q I U where
  iO := hQ
  forward s hs x := (ase (htime s hs)).symm (ase ha x)
  inverse s hs y := (ase ha).symm (ase (htime s hs) y)
  aa6 s hs := ((ase (htime s hs)).symm.contMDiff.comp
    (ase ha).contMDiff).contMDiffOn
  yF s hs := ((ase ha).symm.contMDiff.comp
    (ase (htime s hs)).contMDiff).contMDiffOn
  tA _ _ _ _ := rfl
  z7 _ _ _ _ := rfl
  embedding := by
    let : Qb (Σ t : ℝ, (slice J t).carrier) := ebV J
    exact (gGz J).symm.isEmbedding.comp
      ((w5x hQ htime).prodMap
        ((ase ha).toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal))
  aAZ _ _ x _ := by
    refine ⟨(), x.val, 1, zero_lt_one, ?_⟩
    intro s hs _
    exact ⟨htime s hs, rfl⟩
theorem lSl {J : Set ℝ} (F : bY 3 cZ J)
    {a : ℝ} (ha : a ∈ J) (Q : ℝ) (hQ : 0 < Q) (I : Set ℝ)
    (U : Set (slice J a).carrier) (htime : ∀ s ∈ I, a + s / Q ∈ J)
    (h₀ : 0 ∈ I) (x : (slice J a).carrier) :
    (gGA F ha Q hQ I U htime).aaF 0 h₀ x =
      (⟨a, x⟩ : (aNe F).point) := by
  rcases x with ⟨x, hx⟩
  change a ∈ J at hx
  change (⟨a + 0 / Q, ⟨x, htime 0 h₀⟩⟩ : Σ t : ℝ, {_x : cZ // t ∈ J}) =
    ⟨a, ⟨x, hx⟩⟩
  apply (lSj J).injective
  change ((⟨a + 0 / Q, htime 0 h₀⟩ : J), x) = ((⟨a, hx⟩ : J), x)
  congr 1
  exact Subtype.ext (by simp only [zero_div, add_zero])
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.aiF
theorem lSd (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (y : (slice J t).carrier) (v : Qg (𝓡 3) y) :
    mvfderiv (𝓡 3) (connection F t).aF y v =
      mvfderiv (𝓡 3) (F.connection t).aF y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : (slice J t).carrier → cZ) y v) := by
  have hf : (connection F t).aF =
      (F.connection t).aF ∘
        (Subtype.val : (slice J t).carrier → cZ) := by
    funext z
    exact scalar_eq P F ht z.val
  rw [hf]
  have hreg := Poincare.bY.ad8.fTC P.curvature J F t ht
  exact mvfderiv_comp_apply y
    (hreg.mdifferentiable (by simp) _)
    ((ase ht).contMDiff.mdifferentiable (by simp) _) v
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Filter
open scoped Manifold ContDiff Bundle BigOperators Topology Matrix.Norms.Elementwise
namespace PoincareMT.lN
local notation:max "E" n:max => EuclideanSpace ℝ (Fin n)
private theorem py4 {n : ℕ} {g : RiemannianMetric n (E n)}
    (D : aO g) (x u v : E n) (b : Module.Basis (Fin n) ℝ (E n)) :
    D.e4 x u v = ∑ i, ∑ j,
      (Matrix.of (fun a c => g.inner x (b a) (b c)))⁻¹ i j *
        D.jW x u (b i) v (b j) :=
  D.fmf x b (D.bRY x).choose
    (D.bRY x).choose_spec u v
theorem fmq {n : ℕ} {g : RiemannianMetric n (E n)}
    (D : aO g) (x u v : E n) :
    Qc ℝ ∞ (fun y => D.e4 y u v) x := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  simp_rw [py4 D _ u v b]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (fmr g x b i j).mul
      (itW D x u (b i) v (b j))
theorem lR7 {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p u v : E n) (r : ℕ)
    (nQ : ∀ m ≤ r + 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (aiq k).e4 y u v) (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun y => D.e4 y u v) p)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let term (g' : RiemannianMetric n (E n)) (D' : aO g')
      (i j : Fin n) (y : E n) :=
    (Matrix.of (fun a c => g'.inner y (b a) (b c)))⁻¹ i j *
      D'.jW y u (b i) v (b j)
  have hs (g' : RiemannianMetric n (E n)) (D' : aO g')
      (x : E n) (i j : Fin n) : Qc ℝ ∞ (term g' D' i j) x :=
    (fmr g' x b i j).mul
      (itW D' x u (b i) v (b j))
  have heq (g' : RiemannianMetric n (E n)) (D' : aO g') (x : E n) :
      iteratedFDeriv ℝ r (fun y => D'.e4 y u v) x =
        ∑ i, ∑ j, iteratedFDeriv ℝ r (term g' D' i j) x := by
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    simp_rw [py4 D' _ u v b]
    change iteratedFDeriv ℝ r (fun y => ∑ i, ∑ j, term g' D' i j y) x = _
    rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
      (ContDiffAt.sum fun j _ => hs g' D' x i j).of_le hr)]
    apply Finset.sum_congr rfl
    intro i _
    exact iteratedFDeriv_fun_sum_apply (fun j _ => (hs g' D' x i j).of_le hr)
  simp_rw [heq]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact fmc r (fmr g p b i j)
    (itW D p u (b i) v (b j))
    (Eventually.of_forall fun k => fmr (aa1 k) (adQ k) b i j)
    (Eventually.of_forall fun k =>
      itW (aiq k) (adQ k) u (b i) v (b j))
    (fun m hm => lR8 adQ p b i j m
      (fun l hl => nQ l (by omega)))
    (fun m hm => jRl aiq D adQ p u (b i) v (b j)
      m (fun l hl => nQ l (by omega)))
theorem lR6 {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n) :
    Qc ℝ ∞ D.aF x := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change ContDiffAt ℝ ∞ (fun y => D.aF y) x
  simp_rw [cSF D _ b]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (fmr g x b i j).mul (fmq D x (b i) (b j))
theorem py2 {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p : E n) (r : ℕ)
    (nQ : ∀ m ≤ r + 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (aiq k).aF (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ r D.aF p)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let term (g' : RiemannianMetric n (E n)) (D' : aO g')
      (i j : Fin n) (y : E n) :=
    (Matrix.of (fun a c => g'.inner y (b a) (b c)))⁻¹ i j * D'.e4 y (b i) (b j)
  have hs (g' : RiemannianMetric n (E n)) (D' : aO g')
      (x : E n) (i j : Fin n) : Qc ℝ ∞ (term g' D' i j) x :=
    (fmr g' x b i j).mul (fmq D' x (b i) (b j))
  have heq (g' : RiemannianMetric n (E n)) (D' : aO g') (x : E n) :
      iteratedFDeriv ℝ r D'.aF x =
        ∑ i, ∑ j, iteratedFDeriv ℝ r (term g' D' i j) x := by
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    change iteratedFDeriv ℝ r (fun y => D'.aF y) x = _
    simp_rw [cSF D' _ b]
    change iteratedFDeriv ℝ r (fun y => ∑ i, ∑ j, term g' D' i j y) x = _
    rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
      (ContDiffAt.sum fun j _ => hs g' D' x i j).of_le hr)]
    apply Finset.sum_congr rfl
    intro i _
    exact iteratedFDeriv_fun_sum_apply (fun j _ => (hs g' D' x i j).of_le hr)
  simp_rw [heq]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact fmc r (fmr g p b i j)
    (fmq D p (b i) (b j))
    (Eventually.of_forall fun k => fmr (aa1 k) (adQ k) b i j)
    (Eventually.of_forall fun k => fmq (aiq k) (adQ k) (b i) (b j))
    (fun m hm => lR8 adQ p b i j m
      (fun l hl => nQ l (by omega)))
    (fun m hm => lR7 aiq D adQ p (b i) (b j) m
      (fun l hl => nQ l (by omega)))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
@[instance_reducible] private noncomputable def xaw :
    Qd (V →L[ℝ] ℝ) := inferInstance
attribute [local instance] xaw
@[instance_reducible] private noncomputable def xax :
    Qd (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
attribute [local instance] xax
private theorem pAc {g : RiemannianMetric 3 V}
    (D : aO g) (x : V) (v : Fin 4 → V) :
    D.jW x (v 0) (v 1) (v 2) (v 3) =
      ∑ i : Fin 4 → Fin 3, (∏ r, v r (i r)) *
        D.jW x (EuclideanSpace.basisFun (Fin 3) ℝ (i 0))
          (EuclideanSpace.basisFun (Fin 3) ℝ (i 1))
          (EuclideanSpace.basisFun (Fin 3) ℝ (i 2))
          (EuclideanSpace.basisFun (Fin 3) ℝ (i 3)) := by
  obtain ⟨A, hA⟩ := D.bRY x
  rw [hA, glF A (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, ← hA]
theorem xay
    {aa1 : ℕ → RiemannianMetric 3 V} {g : RiemannianMetric 3 V}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → V) (p : V)
    (nQ : ∀ m ≤ 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p)))
    (ckj : ℕ → Fin 4 → V) (v : Fin 4 → V)
    (hv : ∀ i, Tendsto (fun k => ckj k i) atTop (𝓝 (v i))) :
    Tendsto (fun k => (aiq k).jW (adQ k)
      (ckj k 0) (ckj k 1) (ckj k 2) (ckj k 3)) atTop
      (𝓝 (D.jW p (v 0) (v 1) (v 2) (v 3))) := by
  have hseq := funext (fun k => pAc (aiq k) (adQ k) (ckj k))
  rw [hseq, pAc D p v]
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.mul
  · apply tendsto_finsetProd
    intro r _
    exact ((EuclideanSpace.proj (i r) : V →L[ℝ] ℝ).continuous.tendsto _).comp (hv r)
  · have h := ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto _).comp
      (jRl aiq D adQ p
        (EuclideanSpace.basisFun (Fin 3) ℝ (i 0))
        (EuclideanSpace.basisFun (Fin 3) ℝ (i 1))
        (EuclideanSpace.basisFun (Fin 3) ℝ (i 2))
        (EuclideanSpace.basisFun (Fin 3) ℝ (i 3)) 0
        (fun m hm => nQ m (by omega)))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
theorem xaz
    {aa1 : ℕ → RiemannianMetric 3 V} {g : RiemannianMetric 3 V}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → V) (p : V)
    (nQ : ∀ m ≤ 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p)))
    (u v : ℕ → V)
    (hunit : ∀ᶠ k in atTop, (aa1 k).inner (adQ k) (u k) (u k) = 1 ∧
      (aa1 k).inner (adQ k) (v k) (v k) = 1 ∧
      (aa1 k).inner (adQ k) (u k) (v k) = 0)
    (kq : Tendsto (fun k => (aiq k).jW (adQ k)
      (u k) (v k) (u k) (v k)) atTop (𝓝 0)) :
    ∃ a b : V, g.inner p a a = 1 ∧ g.inner p b b = 1 ∧
      g.inner p a b = 0 ∧ D.jW p a b a b = 0 := by
  have d7 : Tendsto (fun k => (aa1 k).jd (adQ k)) atTop
      (𝓝 (g.jd p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ V (V →L[ℝ] V →L[ℝ] ℝ)).continuous.tendsto _).comp
      (nQ 0 (by omega))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  obtain ⟨c, hc, nW⟩ := bVW
    (B := fun _ : V => g.jd p) (K := {0}) isCompact_singleton
    continuousOn_const (fun _ _ w hw => g.pos p w hw)
  have jG : ∀ᶠ k in atTop, ∀ w : V,
      (c / 2) * ‖w‖ ^ 2 ≤ (aa1 k).inner (adQ k) w w := by
    filter_upwards [Metric.tendsto_nhds.mp d7 (c / 2) (half_pos hc)] with k hk w
    have he := (g.jd p - (aa1 k).jd (adQ k)).le_opNorm₂ w w
    change ‖g.inner p w w - (aa1 k).inner (adQ k) w w‖ ≤
      ‖g.jd p - (aa1 k).jd (adQ k)‖ * ‖w‖ * ‖w‖ at he
    have hnorm : ‖g.jd p - (aa1 k).jd (adQ k)‖ ≤ c / 2 := by
      rw [norm_sub_rev]
      simpa only [dist_eq_norm] using hk.le
    have hdiff : g.inner p w w - (aa1 k).inner (adQ k) w w ≤ (c / 2) * ‖w‖ ^ 2 := by
      calc
        _ ≤ |g.inner p w w - (aa1 k).inner (adQ k) w w| := le_abs_self _
        _ ≤ ‖g.jd p - (aa1 k).jd (adQ k)‖ * ‖w‖ ^ 2 := by
          simpa only [Real.norm_eq_abs, pow_two, mul_assoc] using he
        _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖w‖)
    have h := nW 0 (mem_singleton _) w
    change c * ‖w‖ ^ 2 ≤ g.inner p w w at h
    nlinarith only [h, hdiff]
  let R := max (2 / c) 0 + 1
  have hbound : ∀ᶠ k in atTop,
      (u k, v k) ∈ Metric.closedBall (0 : V) R ×ˢ Metric.closedBall (0 : V) R := by
    filter_upwards [jG, hunit] with k hk pAd
    have hb (w : V) (hw : (aa1 k).inner (adQ k) w w = 1) :
        w ∈ Metric.closedBall (0 : V) R := by
      have h := hk w
      rw [hw] at h
      have aek : ‖w‖ ^ 2 ≤ 2 / c := (le_div_iff₀ hc).mpr (by linarith)
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [R]
      nlinarith only [aek, le_max_left (2 / c) 0, sq_nonneg (‖w‖ - 1 / 2)]
    exact ⟨hb (u k) pAd.1, hb (v k) pAd.2.1⟩
  obtain ⟨w, _hw, sigma, oO, hlim⟩ :=
    ((isCompact_closedBall (0 : V) R).prod (isCompact_closedBall (0 : V) R)).tendsto_subseq'
      hbound.frequently
  have hu : Tendsto (u ∘ sigma) atTop (𝓝 w.1) := hlim.fst_nhds
  have hv : Tendsto (v ∘ sigma) atTop (𝓝 w.2) := hlim.snd_nhds
  have aMg : Tendsto (fun k => (aa1 (sigma k)).jd (adQ (sigma k)))
      atTop (𝓝 (g.jd p)) := d7.comp oO.tendsto_atTop
  have happ : Continuous (fun z : (V →L[ℝ] V →L[ℝ] ℝ) × V × V => z.1 z.2.1 z.2.2) := by
    fun_prop
  have heval {a b : ℕ → V} {a₀ b₀ : V}
      (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
      Tendsto (fun k => (aa1 (sigma k)).inner (adQ (sigma k)) (a k) (b k)) atTop
        (𝓝 (g.inner p a₀ b₀)) :=
    (happ.tendsto (g.jd p, a₀, b₀)).comp
      (aMg.prodMk_nhds (ha.prodMk_nhds hb))
  have bHE := oO.tendsto_atTop.eventually hunit
  refine ⟨w.1, w.2, ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (heval hu hu)
      (tendsto_const_nhds.congr' (bHE.mono (fun _ hk => hk.1.symm)))
  · exact tendsto_nhds_unique (heval hv hv)
      (tendsto_const_nhds.congr' (bHE.mono (fun _ hk => hk.2.1.symm)))
  · exact tendsto_nhds_unique (heval hu hv)
      (tendsto_const_nhds.congr' (bHE.mono (fun _ hk => hk.2.2.symm)))
  · have h := xay (fun k => aiq (sigma k)) D
      (adQ ∘ sigma) p (fun m hm => (nQ m hm).comp oO.tendsto_atTop)
      (fun k => ![u (sigma k), v (sigma k), u (sigma k), v (sigma k)])
      ![w.1, w.2, w.1, w.2] (by intro i; fin_cases i <;> first | exact hu | exact hv)
    exact tendsto_nhds_unique h (kq.comp oO.tendsto_atTop)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Ip" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private noncomputable def cgN
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (f : Qa ℝ (Fin n) → M)
    (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hi : ∀ x, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible) :
    RiemannianMetric n (Qa ℝ (Fin n)) :=
  RiemannianMetric.cyF (g.c7 f)
    (contDiff_iff_contDiffAt.mpr fun x => g.aii (hf x))
    (fun x u v => g.symm (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v))
    (fun x v hv => g.pos (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (fun hz => hv ((hi x).injective
      (hz.trans (map_zero (mfderiv (𝓡 n) (𝓡 n) f x)).symm))))
theorem pAM (q : aZ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (chartAt E2 q).symm := by
  intro x
  have hx : x ∈ (chartAt E2 q).target := by rw [bVK]; trivial
  exact (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) x hx).contMDiffAt
    ((chartAt E2 q).open_target.mem_nhds hx)
theorem pAN (q : aZ) (x : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 q).symm x).IsInvertible := by
  have hx : x ∈ (extChartAt (𝓡 2) q).target := by simp [bVK]
  have h := isInvertible_mfderivWithin_extChartAt_symm hx
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h
noncomputable def eUy (F : bvZ) (t : ℝ)
    (q : aZ) : RiemannianMetric 2 E2 :=
  cgN (F.metric t) (chartAt E2 q).symm
    (pAM q) (pAN q)
noncomputable def fmz (F : bvZ) (t : ℝ)
    (q : aZ) : aO (eUy F t q) :=
  (eUy F t q).a6k
theorem pAG (F : bvZ) (t : ℝ) (ht : t ≤ 0)
    (q : aZ) : aC7 (eUy F t q)
      (fmz F t q) := by
  obtain ⟨c, hc, aeV⟩ := F.round t ht
  refine ⟨c, hc, ?_⟩
  intro x u v hu hv huv
  let f := (chartAt E2 q).symm
  let A := mfderiv (𝓡 2) (𝓡 2) f x
  have hm : ∀ᶠ y in 𝓝 x, ∀ a b : E2,
      (eUy F t q).inner y a b =
        (F.metric t).inner (f y) (mfderiv (𝓡 2) (𝓡 2) f y a)
          (mfderiv (𝓡 2) (𝓡 2) f y b) := Eventually.of_forall fun _ _ _ => rfl
  have hu' : (F.metric t).inner (f x) (A u) (A u) = 1 := hu
  have hv' : (F.metric t).inner (f x) (A v) (A v) = 1 := hv
  have huv' : (F.metric t).inner (f x) (A u) (A v) = 0 := huv
  have hr := aeV (f x) (A u) (A v) hu' hv' huv'
  have hR := (fmz F t q).cqU
    (F.connection t) (pAM q x)
    (Eventually.of_forall (pAN q)) hm u v u v
  unfold aO.oH at hr ⊢
  rw [hu', hv', huv'] at hr
  rw [hu, hv, huv, hR]
  simpa only [one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] using hr
variable {M : Type*} [Qb M] [Qe V M]
  [Qf (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M]
  {K : oz 3 M}
theorem pAO (N : ais K)
    (q : aZ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (N.cover ∘ ak1 q) :=
  N.aY4.contMDiff.comp (chE q)
theorem lTr (N : ais K)
    (q : aZ) (x : V) :
    (mfderiv (𝓡 3) (𝓡 3) (N.cover ∘ ak1 q) x).IsInvertible := by
  have hc : (mfderiv Ip (𝓡 3) N.cover (ak1 q x)).IsInvertible :=
    ⟨N.aY4.mfderivToContinuousLinearEquiv (by simp) _, rfl⟩
  rw [mfderiv_comp x (N.aY4.mdifferentiable (by simp) _)
    ((chE q).mdifferentiable (by simp) x)]
  exact hc.comp (fWg q x)
noncomputable def iug (N : ais K)
    (t : ℝ) (q : aZ) : RiemannianMetric 3 V :=
  cgN (K.flow.metric t) (N.cover ∘ ak1 q)
    (pAO N q) (lTr N q)
noncomputable def lTm (N : ais K)
    (t : ℝ) (q : aZ) : aO (iug N t q) :=
  (iug N t q).a6k
theorem xb3
    (N : ais K) (t : ℝ) (ht : t ≤ 0)
    (q : aZ) (x u v : V) :
    (iug N t q).inner x u v =
      (eUy N.sphere t q).inner (wP x).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2 := by
  change (K.flow.metric t).inner (N.cover (ak1 q x))
    (mfderiv (𝓡 3) (𝓡 3) (N.cover ∘ ak1 q) x u)
    (mfderiv (𝓡 3) (𝓡 3) (N.cover ∘ ak1 q) x v) = _
  rw [mfderiv_comp_apply x (N.aY4.mdifferentiable (by simp) _)
    ((chE q).mdifferentiable (by simp) x),
    mfderiv_comp_apply x (N.aY4.mdifferentiable (by simp) _)
    ((chE q).mdifferentiable (by simp) x), N.bTz t ht]
  rw [bvZ.bmR, dEI, dEI]
  rfl
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.lN
noncomputable section
local notation "V" => EuclideanSpace ℝ (Fin 3)
local instance afc5 : Qd (V →L[ℝ] ℝ) := inferInstance
local instance afc6 : Ql ℝ (V →L[ℝ] ℝ) := inferInstance
local instance afc7 : Qd (V →L[ℝ] V →L[ℝ] ℝ) :=
  inferInstance
local instance afc8 : Ql ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
theorem w9j
    {aa1 : ℕ → RiemannianMetric 3 V} {g : RiemannianMetric 3 V}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    {bA0 : ℕ → V → V} {Z : V → V} (adQ : ℕ → V) (p : V)
    (hZ : Qc ℝ ∞ Z p) (pzY : ∀ k, Qc ℝ ∞ (bA0 k) (adQ k))
    (d7 : ∀ m ≤ 1, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p)))
    (aaL : ∀ m ≤ 1, Tendsto (fun k => iteratedFDeriv ℝ m (bA0 k) (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m Z p)))
    (hunit : ∀ᶠ k in atTop, (aa1 k).inner (adQ k)
      (bA0 k (adQ k)) (bA0 k (adQ k)) = 1)
    (aum : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ w : V,
      (aa1 k).inner (adQ k) ((aiq k).connection (bA0 k) (adQ k) w)
        ((aiq k).connection (bA0 k) (adQ k) w) ≤
          ε ^ 2 * (aa1 k).inner (adQ k) w w) :
    g.inner p (Z p) (Z p) = 1 ∧ ∀ w : V, D.connection Z p w = 0 := by
  have hB : Tendsto (fun k => (aa1 k).jd (adQ k)) atTop
      (𝓝 (g.jd p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ V (V →L[ℝ] V →L[ℝ] ℝ)).continuous.tendsto _).comp
      (d7 0 (by omega))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hV : Tendsto (fun k => bA0 k (adQ k)) atTop (𝓝 (Z p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ V V).continuous.tendsto _).comp
      (aaL 0 (by omega))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hDV : Tendsto (fun k => fderiv ℝ (bA0 k) (adQ k)) atTop
      (𝓝 (fderiv ℝ Z p)) := by
    let C := continuousMultilinearCurryFin1 ℝ V V
    have heq (f : V → V) (x : V) : C (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
      ext v
      simp [C, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    have h := (C.continuous.tendsto _).comp (aaL 1 le_rfl)
    simpa only [Function.comp_def, heq] using h
  have lSP : Continuous (fun z : (V →L[ℝ] V →L[ℝ] ℝ) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have lSQ : Continuous (fun z : (V →L[ℝ] ℝ) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have uj := (lSQ.tendsto _).comp
    (((lSP.tendsto _).comp (hB.prodMk_nhds hV)).prodMk_nhds hV)
  have bHE : (fun k => (aa1 k).jd (adQ k)
      (bA0 k (adQ k)) (bA0 k (adQ k))) =ᶠ[atTop] (fun _ => (1 : ℝ)) := hunit
  refine ⟨tendsto_nhds_unique uj (tendsto_const_nhds.congr' bHE.symm), ?_⟩
  intro w
  have ahj : Tendsto
      (fun k => (aiq k).aeZ w (bA0 k (adQ k)) (adQ k)) atTop
      (𝓝 (D.aeZ w (Z p) p)) := by
    have hj := pzh aiq D adQ p w 0 hZ pzY
      (fun m hm => d7 m (by omega)) (fun m hm => aaL m (by omega))
    have h := ((continuousMultilinearCurryFin0 ℝ V V).continuous.tendsto _).comp hj
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hconn : Tendsto (fun k => (aiq k).connection (bA0 k) (adQ k) w) atTop
      (𝓝 (D.connection Z p w)) := by
    have heq k := (aiq k).buP
      ((pzY k).differentiableAt (by simp)) w
    have he := D.buP (hZ.differentiableAt (by simp)) w
    have hev : Continuous (fun z : (V →L[ℝ] V) × V => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hd := (hev.tendsto _).comp (hDV.prodMk_nhds (tendsto_const_nhds (x := w)))
    simpa only [heq, he] using! hd.add ahj
  have hnorm := (lSQ.tendsto _).comp
    (((lSP.tendsto _).comp (hB.prodMk_nhds hconn)).prodMk_nhds hconn)
  have fG4 := (lSQ.tendsto _).comp
    (((lSP.tendsto _).comp (hB.prodMk_nhds (tendsto_const_nhds (x := w)))).prodMk_nhds
      (tendsto_const_nhds (x := w)))
  have hle (ε : ℝ) (hε : 0 < ε) :
      g.inner p (D.connection Z p w) (D.connection Z p w) ≤ ε ^ 2 * g.inner p w w :=
    le_of_tendsto_of_tendsto hnorm (tendsto_const_nhds.mul fG4)
      ((aum ε hε).mono fun k hk => hk w)
  have hz : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2 * g.inner p w w)
      atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).mul
      (tendsto_const_nhds (x := g.inner p w w))
  have atw : g.inner p (D.connection Z p w) (D.connection Z p w) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hz
      (Eventually.of_forall fun n => hle _ (by positivity))
  by_contra hne
  exact (not_le_of_gt (g.pos p (D.connection Z p w) hne)) atw
end
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single 2 1
theorem xcb
    (g : RiemannianMetric 3 cZ) {a b : ℝ} (hab : a ≤ b) :
    g.pathELength (fun s : ℝ => s • e2) a b =
      ENNReal.ofReal (acJ g b - acJ g a) := by
  rw [g.aUb]
  have hd (s : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => t • e2) s 1 = e2 := by
    rw [mfderiv_eq_fderiv]
    have hh : HasDerivAt (fun t : ℝ => t • e2) e2 s := by
      simpa using (hasDerivAt_id s).smul_const e2
    rw [hh.hasFDerivAt.fderiv]
    exact one_smul ℝ e2
  simp_rw [hd]
  change (∫⁻ s in Icc a b, ENNReal.ofReal (Real.sqrt (ai8 g s))) = _
  have hcont : Continuous (fun s => Real.sqrt (ai8 g s)) :=
    (b2l g).continuous.sqrt
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
    (ae_of_all _ (fun s => Real.sqrt_nonneg _))]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => bGj g s) (hcont.intervalIntegrable a b)
theorem jRL
    (g : RiemannianMetric 3 cZ) {a b : ℝ} (hab : a ≤ b) :
    g.edist (a • e2) (b • e2) ≤
      ENNReal.ofReal (acJ g b - acJ g a) := by
  let : Bundle.RiemannianBundle (Qg (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [← xcb g hab]
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun s : ℝ => s • e2) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  exact Manifold.riemannianEDist_le_pathELength hsm.contMDiffOn rfl rfl hab
theorem pAE
    (g : RiemannianMetric 3 cZ) (hcomplete : mC g)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) :
    ∃ b : ℝ, a < b ∧ acJ g b - acJ g a = L := by
  have hsa : 0 ≤ acJ g a := by
    simpa only [aXq] using (aRr g).monotone ha
  obtain ⟨b, _hb, heq⟩ := lRI g hcomplete (add_nonneg hsa hL.le)
  refine ⟨b, ?_, by linarith⟩
  apply (aRr g).lt_iff_lt.mp
  rw [heq]
  linarith
theorem xbV
    (g : RiemannianMetric 3 cZ) {a b L : ℝ}
    (hL : 0 < L) (uj : acJ g b - acJ g a = L) :
    ∀ u ∈ Icc a b, u • e2 ∈ g.ball (a • e2) (2 * L) := by
  intro u hu
  change g.edist (a • e2) (u • e2) < ENNReal.ofReal (2 * L)
  apply (jRL g hu.1).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) hL)).mpr
  have h := (aRr g).monotone hu.2
  linarith
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem w9n :
    ∃ (q : aZ) (x y : V) (R : ℝ), 0 < R ∧
      x ∈ Metric.ball 0 R ∧ y ∈ Metric.ball 0 R ∧
      ak1 q y = a0N (ak1 q x) := by
  let : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp⟩
  let q : aZ := ⟨EuclideanSpace.single (2 : Fin 3) 1, by simp⟩
  let p : aZ := ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hp : p ∈ (chartAt E2 q).source := by
    change p ∈ (stereographic' 2 (-q)).source
    rw [stereographic'_source]
    change p ≠ -q
    intro he
    have h := congrArg (fun z : aZ => z.val 0) he
    norm_num [p, q, h02] at h
  have hnp : -p ∈ (chartAt E2 q).source := by
    change -p ∈ (stereographic' 2 (-q)).source
    rw [stereographic'_source]
    change -p ≠ -q
    intro he
    have h := congrArg (fun z : aZ => z.val 0) he
    norm_num [p, q, h02] at h
  let x := wP.symm ((chartAt E2 q) p, 0)
  let y := wP.symm ((chartAt E2 q) (-p), 0)
  have hx : ak1 q x = (p, 0) := by
    simp only [x, ak1, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext ((chartAt E2 q).left_inv hp) rfl
  have hy : ak1 q y = (-p, 0) := by
    simp only [y, ak1, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext ((chartAt E2 q).left_inv hnp) rfl
  refine ⟨q, x, y, max ‖x‖ ‖y‖ + 1, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt ((norm_nonneg x).trans (le_max_left _ _))
      (lt_add_of_pos_right _ zero_lt_one)
  · rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one)
  · rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ zero_lt_one)
  · rw [hx, hy]
    simp only [a0N, neg_zero]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem lSR
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2} {x : V}
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : V,
      g.inner y u v = h.inner (wP y).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    (u v w : V) :
    fderiv ℝ (fun y : V => g.inner y u v) x w =
      fderiv ℝ (fun y : E2 => h.inner y
        (wP u).1 (wP v).1)
        (wP x).1 (wP w).1 := by
  let L := (ContinuousLinearMap.fst ℝ E2 ℝ).comp
    wP.toContinuousLinearMap
  let a := (wP u).1
  let b := (wP v).1
  have hs : Qh ℝ (fun y : E2 => h.inner y a b) (L x) :=
    (((h.afL (L x)).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hd := (hs.hasFDerivAt.comp x L.hasFDerivAt).add_const
    ((wP u).2 * (wP v).2)
  have he : (fun y : V => g.inner y u v) =ᶠ[𝓝 x]
      (fun y => h.inner (L y) a b +
        (wP u).2 * (wP v).2) :=
    d7.mono fun y hy => hy u v
  rw [he.fderiv_eq]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using!
    congrArg (fun A : V →L[ℝ] ℝ => A w) hd.fderiv
theorem jRA
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h) {x : V}
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : V,
      g.inner y u v = h.inner (wP y).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    (u v : V) :
    D.aeZ u v x = wP.symm
      (Dh.aeZ (wP u).1
        (wP v).1 (wP x).1, 0) := by
  apply (g.akx x).injective
  apply ContinuousLinearMap.ext
  intro w
  have h3 := D.bZK x u v w
  have h2 := Dh.bZK (wP x).1
    (wP u).1 (wP v).1
    (wP w).1
  rw [lSR d7,
    lSR d7,
    lSR d7] at h3
  have hpair := d7.self_of_nhds
  change @Eq ℝ _ _
  rw [hpair, hpair]
  simp only [ContinuousLinearEquiv.apply_symm_apply, zero_mul, add_zero]
  rw [hpair] at h3
  change 2 * (h.inner (wP x).1
      (wP (D.aeZ u v x)).1
      (wP w).1 +
      (wP (D.aeZ u v x)).2 *
        (wP w).2) = _ at h3
  change 2 * h.inner (wP x).1
    (Dh.aeZ (wP u).1
      (wP v).1 (wP x).1)
    (wP w).1 = _ at h2
  linarith only [h3, h2]
theorem w9k
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h) {x : V}
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : V,
      g.inner y u v = h.inner (wP y).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    {Z : V → V} (hZ : Qh ℝ Z x) (w : V) :
    fderiv ℝ (fun y => (wP (Z y)).2) x w =
      (wP (D.connection Z x w)).2 := by
  let L := (ContinuousLinearMap.snd ℝ E2 ℝ).comp
    wP.toContinuousLinearMap
  have hd := (L.hasFDerivAt.comp x hZ.hasFDerivAt).fderiv
  have hd' : fderiv ℝ (fun y => L (Z y)) x w = L (fderiv ℝ Z x w) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun A : V →L[ℝ] ℝ => A w) hd
  change fderiv ℝ (fun y => L (Z y)) x w = _
  rw [hd', D.buP hZ, jRA D Dh d7]
  simp [L, ContinuousLinearMap.comp_apply]
theorem w9l
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h) {x : V}
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : V,
      g.inner y u v = h.inner (wP y).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    {Z : V → V} (hZ : Qh ℝ Z x) (w : E2) :
    Dh.connection (fun y : E2 => (wP
      (Z (wP.symm (y, (wP x).2)))).1)
      (wP x).1 w =
        (wP
          (D.connection Z x (wP.symm (w, 0)))).1 := by
  let L := (ContinuousLinearMap.fst ℝ E2 ℝ).comp
    wP.toContinuousLinearMap
  let A := wP.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E2 ℝ)
  let phi : E2 → V := fun y => wP.symm
    (y, (wP x).2)
  have jw : HasFDerivAt phi A (wP x).1 :=
    wP.symm.hasFDerivAt.comp _
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have aW0 : phi (wP x).1 = x :=
    wP.symm_apply_apply x
  have lSS : HasFDerivAt Z (fderiv ℝ Z x) (phi (wP x).1) := by
    simpa only [aW0] using hZ.hasFDerivAt
  have hd := L.hasFDerivAt.comp _ (lSS.comp _ jw)
  have hd' : fderiv ℝ (fun y => L (Z (phi y))) (wP x).1 w =
      L (fderiv ℝ Z x (A w)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun B : E2 →L[ℝ] E2 => B w) hd.fderiv
  have hYs : Qh ℝ (fun y => L (Z (phi y)))
      (wP x).1 := hd.differentiableAt
  change Dh.connection (fun y => L (Z (phi y))) (wP x).1 w = _
  rw [Dh.buP hYs, D.buP hZ]
  change @Eq E2 _ _
  rw [hd', jRA D Dh d7]
  simp [L, A, aW0, ContinuousLinearMap.comp_apply]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Matrix
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
private noncomputable def cB9 : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, -1, 0; 0, 0, -1], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.det_fin_three]⟩
private theorem lRF (r : ℝ) :
    aav cB9 (r • e 2) = (-r) • e 2 := by
  ext i
  fin_cases i <;> simp [aav, cB9, e, EuclideanSpace.single, dotProduct]
private theorem w4G : aav cB9 (e 2) = -e 2 := by
  simpa only [one_smul, neg_one_smul] using lRF 1
private theorem w4H : aav cB9 (e 0) = e 0 := by
  ext i
  fin_cases i <;> simp [aav, cB9, e, EuclideanSpace.single, dotProduct]
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
include nY
theorem w4I : Function.Even (ai8 g) := by
  intro r
  change g.jd ((-r) • e 2) (e 2) (e 2) =
    g.jd (r • e 2) (e 2) (e 2)
  have h := nY cB9 (r • e 2) (e 2) (e 2)
  rw [cJG] at h
  change g.inner (aav cB9 (r • e 2))
    (aav cB9 (e 2)) (aav cB9 (e 2)) = _ at h
  change g.jd (aav cB9 (r • e 2))
    (aav cB9 (e 2)) (aav cB9 (e 2)) =
      g.jd (r • e 2) (e 2) (e 2) at h
  simpa only [lRF, w4G, map_neg, neg_apply, neg_neg] using h
theorem w4s : Function.Even (aEZ g) := by
  intro r
  change g.jd ((-r) • e 2) (e 0) (e 0) =
    g.jd (r • e 2) (e 0) (e 0)
  have h := nY cB9 (r • e 2) (e 0) (e 0)
  rw [cJG] at h
  change g.inner (aav cB9 (r • e 2))
    (aav cB9 (e 0)) (aav cB9 (e 0)) = _ at h
  change g.jd (aav cB9 (r • e 2))
    (aav cB9 (e 0)) (aav cB9 (e 0)) =
      g.jd (r • e 2) (e 0) (e 0) at h
  simpa only [lRF, w4H] using h
omit nY in
theorem bGb : ContDiff ℝ ∞ (acJ g) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (bGj g r).differentiableAt, ?_⟩
  have hd : deriv (acJ g) = fun r => Real.sqrt (ai8 g r) :=
    funext (fun r => (bGj g r).deriv)
  rw [hd]
  exact (b2l g).sqrt (fun r => (az8 g r).ne')
theorem lRG : Function.Odd (acJ g) := by
  intro r
  have h := intervalIntegral.integral_comp_neg
    (fun s => Real.sqrt (ai8 g s)) (a := (0 : ℝ)) (b := r)
  have he (s : ℝ) : Real.sqrt (ai8 g (-s)) =
      Real.sqrt (ai8 g s) :=
    congrArg Real.sqrt (w4I g nY s)
  simp_rw [he] at h
  rw [neg_zero, intervalIntegral.integral_symm 0 (-r)] at h
  change acJ g r = -acJ g (-r) at h
  linarith only [h]
theorem lRH (hcomplete : mC g) :
    Function.Surjective (acJ g) := by
  intro s
  by_cases hs : 0 ≤ s
  · obtain ⟨r, _, hr⟩ := lRI g hcomplete hs
    exact ⟨r, hr⟩
  · obtain ⟨r, _, hr⟩ := lRI g hcomplete (neg_nonneg.mpr (le_of_not_ge hs))
    exact ⟨-r, by rw [lRG g nY, hr, neg_neg]⟩
noncomputable def aAl (hcomplete : mC g) : ℝ ≃o ℝ :=
  (aRr g).orderIsoOfSurjective (acJ g)
    (lRH g nY hcomplete)
theorem pyv (hcomplete : mC g) (r : ℝ) :
    aAl g nY hcomplete r = acJ g r := rfl
theorem ebT (hcomplete : mC g) :
    ContDiff ℝ ∞ ((aAl g nY hcomplete).symm : ℝ → ℝ) := by
  let Φ := (aAl g nY hcomplete).toHomeomorph
  exact Φ.contDiff_symm_deriv
    (fun r => (Real.sqrt_pos.mpr (az8 g r)).ne')
    (bGj g) (bGb g)
theorem ddc (hcomplete : mC g) :
    (aAl g nY hcomplete).symm 0 = 0 := by
  apply (aAl g nY hcomplete).injective
  rw [OrderIso.apply_symm_apply, pyv, aXq]
theorem lRA (hcomplete : mC g) :
    Function.Odd ((aAl g nY hcomplete).symm : ℝ → ℝ) := by
  intro s
  apply (aAl g nY hcomplete).injective
  rw [OrderIso.apply_symm_apply, pyv,
    lRG g nY]
  change -s = -(aAl g nY hcomplete
    ((aAl g nY hcomplete).symm s))
  rw [OrderIso.apply_symm_apply]
theorem eUo (hcomplete : mC g) (s : ℝ) :
    HasDerivAt (aAl g nY hcomplete).symm
      (Real.sqrt (ai8 g
        ((aAl g nY hcomplete).symm s)))⁻¹ s := by
  let Φ := (aAl g nY hcomplete).toHomeomorph
  exact Φ.toOpenPartialHomeomorph.hasDerivAt_symm
    (mem_univ s) (Real.sqrt_pos.mpr (az8 g (Φ.symm s))).ne'
    (bGj g (Φ.symm s))
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem jhr {n m : ℕ}
    (x : Qa ℝ (Fin n)) (y : Qa ℝ (Fin m)) (i : Fin n) :
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (x, y) (Fin.castAdd m i) = x i := by
  simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    PiLp.sumPiLpEquivProdLpPiLp, WithLp.prodContinuousLinearEquiv,
    WithLp.linearEquiv, finSumFinEquiv]
  rfl
theorem jhs {n m : ℕ}
    (x : Qa ℝ (Fin n)) (y : Qa ℝ (Fin m)) (i : Fin m) :
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)).symm (x, y) (Fin.natAdd n i) = y i := by
  simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    PiLp.sumPiLpEquivProdLpPiLp, WithLp.prodContinuousLinearEquiv,
    WithLp.linearEquiv, finSumFinEquiv]
  rfl
theorem nTt {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {W : Fin 2 → Plane → Qa ℝ (Fin m)} {a : Plane} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hu : MemLp u 4 (volume.restrict (Metric.ball a R)))
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (Metric.ball a R)))
    (hw : ∀ i b, aaK i (fun x => W i x b) (fun x => u x b)
      (Metric.ball a R))
    {O K : Set (Plane × Qa ℝ (Fin m))}
    (hO : IsOpen O) (hK : Qk K) (hKO : K ⊆ O)
    (hmap : MapsTo (fun x => (x, u x)) (Metric.closedBall a R) K)
    {F : (Plane × Qa ℝ (Fin m)) → ℝ} (hF : Qj ℝ 1 F O)
    (i : Fin 2) :
    aaK i
      (fun x => fderiv ℝ F (x, u x) (EuclideanSpace.single i 1, W i x))
      (fun x => F (x, u x)) (Metric.ball a r) := by
  let e : Qa ℝ (Fin (2 + m)) ≃L[ℝ] Plane × Qa ℝ (Fin m) :=
    EuclideanSpace.finAddEquivProd
  let U : Plane → Qa ℝ (Fin (2 + m)) := fun x => e.symm (x, u x)
  let Q : Fin 2 → Plane → Qa ℝ (Fin (2 + m)) :=
    fun j x => e.symm (EuclideanSpace.single j 1, W j x)
  let : IsFiniteMeasure (volume.restrict (Metric.ball a R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball a R) < ⊤)⟩
  have hU : MemLp U 4 (volume.restrict (Metric.ball a R)) :=
    e.symm.toContinuousLinearMap.comp_memLp'
      (memLp_prod_iff.mpr ⟨bxA continuousOn_id, hu⟩)
  have hQ (j : Fin 2) : MemLp (Q j) 2 (volume.restrict (Metric.ball a R)) :=
    e.symm.toContinuousLinearMap.comp_memLp'
      (memLp_prod_iff.mpr ⟨memLp_const _, hW j⟩)
  have hwQ (j : Fin 2) (b : Fin (2 + m)) :
      aaK j (fun x => Q j x b) (fun x => U x b) (Metric.ball a R) := by
    cases b using Fin.addCases with
    | left k =>
      simp only [Q, U, e, jhr]
      have ht := aaK.of_contDiff (i := j)
        (Ω := Metric.ball a R) Metric.isOpen_ball
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff : ContDiff ℝ 1 _)
      simpa only [aaK, ContinuousLinearMap.fderiv, PiLp.proj_apply] using ht
    | right k =>
      simpa only [Q, U, e, jhs] using hw j k
  have hKe : Qk (e.symm '' K) := hK.image e.symm.continuous
  have sKz : e.symm '' K ⊆ e ⁻¹' O := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [mem_preimage, e.apply_symm_apply] using hKO hz
  have gmI : MapsTo U (Metric.closedBall a R) (e.symm '' K) :=
    fun x hx => mem_image_of_mem _ (hmap hx)
  have hFc : Qj ℝ 1 (F ∘ e) (e ⁻¹' O) :=
    hF.comp e.contDiff.contDiffOn (fun _ hx => hx)
  have ht := kK9 hr hrR hU hQ hwQ
    (hO.preimage e.continuous) hKe sKz gmI hFc i
  have he (x : Plane) : fderiv ℝ (F ∘ e) (U x) (Q i x) =
      fderiv ℝ F (x, u x) (EuclideanSpace.single i 1, W i x) := by
    rw [e.comp_right_fderiv]
    simp [U, Q]
  simpa only [he, Function.comp_apply, U, e.apply_symm_apply] using ht
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qe Plane S] [Qf (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem s95
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (hr : T.length < 1)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (htip : T.eoG p q.1) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  by_cases hint : q.1 ∈ interior (⋃ s, ((T.caps p).face s).carrier)
  · exact T.n29 g p q hint
  by_cases aIF : T.eoH q.1
  · obtain ⟨e, terminal, he⟩ := aIF
    rw [he]
    exact T.n3a g e terminal
  obtain ⟨R, ⟨z, hz, hzq⟩, _, wD, sW⟩ :=
    T.s9L p hr (T.n4e p)
      htip aIF hint
  rcases htip with ⟨i, hi⟩ | ⟨i, hi⟩
  · by_cases hind : LinearIndependent ℝ
        (![chartAt Plane (T.chart R : S) ((T.caps p).akO false) - z,
          chartAt Plane (T.chart R : S) ((T.caps p).akO true) - z] : Fin 2 → Plane)
    · rw [hi]
      exact T.s8F g p R i hz (hzq.trans hi)
        (fun s hs => wD s (hi.symm ▸ hs)) (fun a => hi ▸ sW a) hind
    · exact T.s96 g p R i q hzq hz hi
        (fun s hs => wD s (hi.symm ▸ hs)) (fun a => hi ▸ sW a) hind
  · by_cases hind : LinearIndependent ℝ
        (![chartAt Plane (T.chart R : S) ((T.caps p).akN false) - z,
          chartAt Plane (T.chart R : S) ((T.caps p).akN true) - z] : Fin 2 → Plane)
    · rw [hi]
      exact T.s8J g p R i hz (hzq.trans hi)
        (fun s hs => wD s (hi.symm ▸ hs)) (fun a => hi ▸ sW a) hind
    · exact T.s97 g p R i q hzq hz hi
        (fun s hs => wD s (hi.symm ▸ hs)) (fun a => hi ▸ sW a) hind
theorem n3b (g : RiemannianMetric 2 S) (hr : T.length < 1)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  by_cases hcap : ∃ p s, q.1 ∈ ((T.caps p).face s).carrier
  · obtain ⟨p, s, hs⟩ := hcap
    by_cases htip : T.eoG p q.1
    · exact T.s95 g p hr q htip
    · exact T.s77 g p hr
        (T.n4e p) q ⟨s, hs⟩ (fun h => False.elim (htip h))
  · exact T.s8D g q (fun p s hs => hcap ⟨p, s, hs⟩)
end PoincareMT.Topology.Surface.awe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open adw ahp Poincare.Geometry.Euclidean Poincare.Geometry.Manifold
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
def a01 (data : ayn M P p e) (i : Fin 3) : S1 → S2 :=
  match data.labels i with
  | .inl j => data.ends.bhT j
  | .inr j => data.ends.bt5 j
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
