/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Sequences
import PoincareCore.Part454
import PoincareCore.Part436
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => IsCompact
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => AffineBasis
local notation:max "Qi" => IsManifold
local notation:max "Qj" => BorelSpace
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qf (Qe ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem uhc
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9)
    (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A0 : agw (P.flow.metric time) ad9 agM)
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < auxiliary) :
    let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
    let c1 := anB Q (Q.circle.quotient delta) ∘ agM
    ∃ (m : ℕ) (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
      (R T : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
      (H0 H1 : ℝ ≃o ℝ) (D : ℝ)
      (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ),
      ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e ∧ IsClosedEmbedding e ∧
      q6.aKE (n := (n + 1) + 1) e ∧
      (∀ q, R (e q) = aSK q.1.2) ∧
      (∀ q, T (e q) = aSK q.2) ∧
      0 < D ∧
      (∀ x, H0 (x + c9) = H0 x + D) ∧
      (∀ x, H1 (x + c9) = H1 x + D) ∧
      (∀ x, P.circle.quotient (H0 x) = (ad9 x).2) ∧
      (∀ x, P.circle.quotient (H1 x) = (agM x).2) ∧
      Continuous B ∧ (∀ q v, 0 ≤ B q v v) ∧
      (∀ q v w, B q v w = B q w v) ∧
      (∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
        B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
          (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = (Q.flow.metric time).inner q v v) ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ L : ah9 (n := (n + 1) + 1)
            e R c0 c1 H0 H1 (c9 / circumference) D,
          L.annulus.anI B r ≤ aMt (Q.flow.metric time) c0 c1 ∧
          ∀ s : ℝ, 0 < s →
            ∀ A : ah9 (n := (n + 1) + 1)
                e R c0 c1 H0 H1 (c9 / circumference) D,
              L.annulus.anI B r ≤ A.annulus.anI B s := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
  let c1 := anB Q (Q.circle.quotient delta) ∘ agM
  have hc0 : Continuous c0 :=
    (csI Q _).continuous.comp axj.continuous
  have hc1 : Continuous c1 :=
    (csI Q _).continuous.comp aTx.continuous
  have bO1 : Function.Periodic c0 c9 :=
    fun x => congrArg (anB Q (Q.circle.quotient 0)) (hp0 x)
  have bLF : Function.Periodic c1 c9 :=
    fun x => congrArg (anB Q (Q.circle.quotient delta)) (hp1 x)
  have hsub : interior pJ ⊆
      preimage (fun p : aW => p 1) (Ioo (0 : ℝ) 1) := by
    intro p hp
    exact ((aZJ p).mp hp).2.2
  obtain ⟨lo, hi, hlo, -, akM⟩ := ugq P Q time
    ad9 agM axj aTx hp0 hp1 a5p A0 hdelta cQ
  obtain ⟨r0, -, aie, ajd, -, -, -, -, -, -, A, hA, -, -⟩ := akM 1 one_pos
  obtain ⟨H0, H1, D, hD, hH0, hH1, hzero, hone⟩ := uf1
    P Q time ad9 agM axj aTx hp0 hp1 a5p bku
    (Q.circle.quotient 0) (Q.circle.quotient delta) aie ajd A (hA.mono hsub)
  obtain ⟨m, e, R, T, he, hei, yA, hR, hT⟩ :=
    ugx P Q
  have he1 : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e := he.of_le (by simp)
  obtain ⟨B, K, hB, hK, hb, hpos, hsymm, acN⟩ :=
    juM (Q.flow.metric time) e he1 yA
  have hdiag := h6Z (Q.flow.metric time) e he1 B acN
  obtain ⟨C, hC, atg⟩ :=
    ovJ (Q.flow.metric time) e he1 B acN
  obtain ⟨W, -, -⟩ := ovl P Q time
    e he1 R hR c0 c1 bO1 bLF H0 H1 hzero hone hH0 B hdiag
    aie ajd A (hA.mono hsub)
  have hq : Q.circle.quotient 0 ≠ Q.circle.quotient delta := by
    intro hh
    have hz : (delta : AddCircle auxiliary) = 0 := hh.symm
    exact hdelta.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hdelta.le, cQ⟩).mp hz)
  obtain ⟨V, v0, v1, hv, hv0, hv1⟩ := ugy P Q e T hT hq
  have hfreq : c9 / circumference ≠ 0 := by
    exact (div_pos (by unfold c9; positivity) P.circle.positive).ne'
  obtain ⟨r, hr, L, ai4⟩ := ah9.uha
    e he1 hei yA R c0 c1 hc0 hc1 H0 H1 hfreq hD.ne' hH0 hH1 V hv
    (fun x => hv0 (ad9 x)) (fun x => hv1 (agM x))
    B hB hK hb hpos hsymm hC atg W
  refine ⟨m, e, R, T, H0, H1, D, B, he, hei, yA, hR, hT, hD, hH0, hH1,
    hzero, hone, hB, hpos, hsymm, hdiag, r, hr, L, ?_, ai4⟩
  apply le_of_forall_pos_le_add
  intro eps oQ
  obtain ⟨s, hs, aGF, biY, -, -, -, -, -, -, uhd, uhe, -, uhf⟩ :=
    akM eps oQ
  obtain ⟨uhg, -, uhh⟩ := ovl P Q time
    e he1 R hR c0 c1 bO1 bLF H0 H1 hzero hone hH0 B hdiag
    aGF biY uhd (uhe.mono hsub)
  exact (ai4 s (hlo.trans_le hs.1) uhg).trans ((uhh s).trans_le uhf.le)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem oIX
    {phi : d6 → ℝ} {ell : d6 →L[ℝ] ℝ}
    {q : d6} (jw : HasFDerivAt phi ell q) (w : d6) :
    HasDerivAt (fun r : ℝ => phi (q + r • w)) (ell w) 0 := by
  have acX : HasDerivAt (fun r : ℝ => q + r • w) w 0 := by
    convert! (hasDerivAt_const (0 : ℝ) q).add
      ((hasDerivAt_id (0 : ℝ)).smul_const w) using 1
    simp
  have hd : HasFDerivAt phi ell (q + (0 : ℝ) • w) := by simpa using jw
  exact hd.comp_hasDerivAt 0 acX
private theorem uQ6
    (ell : d6 →L[ℝ] ℝ) (hell : ell ≠ 0)
    {S : Set d6} (hS : IsOpen S)
    (hnonneg : ∀ w ∈ S, 0 ≤ ell w) {w : d6} (hw : w ∈ S) :
    0 < ell w := by
  have hv : ∃ v, ell v ≠ 0 := by
    by_contra h
    push Not at h
    exact hell (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hv
  have hsurj : Function.Surjective ell := by
    intro r
    refine ⟨(r / ell v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have himage : ell '' S ⊆ Ici (0 : ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hnonneg z hz
  have hopen : IsOpen (ell '' S) := ell.isOpenMap hsurj S hS
  have hmem := interior_mono himage
    (hopen.interior_eq.symm ▸ mem_image_of_mem ell hw)
  simpa only [interior_Ici, mem_Ioi] using hmem
theorem oD8
    {I : Type*} [Finite I]
    (F : I → Qa d6 d6)
    (b : I → Qh (Fin 3) ℝ d6)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (cW : ∀ i j, i ≠ j →
      (F i '' convexHull ℝ (range (b i))) ∩ (F j '' convexHull ℝ (range (b j))) ⊆
        frontier (F i '' convexHull ℝ (range (b i)))) {q w : d6}
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      q + r • w ∈ ⋃ i, F i '' convexHull ℝ (range (b i)))
    (a95 : ∀ i, q ∈ F i '' convexHull ℝ (range (b i)) →
      ∀ k, (b i).coord k ((F i).symm q) = 0 →
        fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w ≠ 0) :
    ∃! i, q ∈ F i '' convexHull ℝ (range (b i)) ∧
      ∀ k, (b i).coord k ((F i).symm q) = 0 →
        0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w := by
  classical
  have hex : ∃ i, q ∈ F i '' convexHull ℝ (range (b i)) ∧
      ∀ k, (b i).coord k ((F i).symm q) = 0 →
        0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w := by
    by_contra hnone
    have kO (i : I) :
        ∀ᶠ r in 𝓝[>] (0 : ℝ), q + r • w ∉ F i '' convexHull ℝ (range (b i)) := by
      by_cases hqi : q ∈ F i '' convexHull ℝ (range (b i))
      · have hnot : ¬ ∀ k, (b i).coord k ((F i).symm q) = 0 →
            0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w :=
          fun h => hnone ⟨i, hqi, h⟩
        push Not at hnot
        obtain ⟨k, hzero, hle⟩ := hnot
        have hqt : q ∈ (F i).target := by
          obtain ⟨z, hz, rfl⟩ := hqi
          exact (F i).map_source (hsource i hz)
        exact oIP (F i) (b i) (hFi i) (hsource i)
          hqt k hzero (lt_of_le_of_ne hle (a95 i hqi k hzero))
      · have hclosed : IsClosed (F i '' convexHull ℝ (range (b i))) :=
          (((finite_range (b i)).isCompact_convexHull ℝ).image_of_continuousOn
            ((F i).continuousOn.mono (hsource i))).isClosed
        have abf : ContinuousAt (fun r : ℝ => q + r • w) 0 := by fun_prop
        have hnot : ∀ᶠ r in 𝓝 (0 : ℝ),
            q + r • w ∉ F i '' convexHull ℝ (range (b i)) := by
          change (fun r : ℝ => q + r • w) ⁻¹'
            (F i '' convexHull ℝ (range (b i)))ᶜ ∈ 𝓝 (0 : ℝ)
          exact abf.preimage_mem_nhds (by
            simpa only [zero_smul, add_zero] using hclosed.isOpen_compl.mem_nhds hqi)
        exact hnot.filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr, hnot⟩ := (acX.and (eventually_all.mpr kO)).exists
    obtain ⟨i, hi⟩ := mem_iUnion.mp hr
    exact hnot i hi
  obtain ⟨i, hi, hpos⟩ := hex
  refine ⟨i, ⟨hi, hpos⟩, ?_⟩
  intro j hj
  by_contra hji
  exact oIQ
    (F i) (F j) (b i) (b j) (hFi i) (hFi j) (hsource i) (hsource j)
    (cW i j (Ne.symm hji)) hi hj.1 hpos hj.2
theorem uQd
    {I : Type*} [Finite I]
    (F : I → Qa d6 d6)
    (b : I → Qh (Fin 3) ℝ d6)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (cW : ∀ i j, i ≠ j →
      (F i '' convexHull ℝ (range (b i))) ∩ (F j '' convexHull ℝ (range (b j))) ⊆
        frontier (F i '' convexHull ℝ (range (b i))))
    {q : d6} {phi : d6 → ℝ}
    {ell : d6 →L[ℝ] ℝ} (jw : HasFDerivAt phi ell q)
    (hzero : phi q = 0)
    (wD : ∀ᶠ z in 𝓝 q,
      z ∈ ⋃ i, F i '' convexHull ℝ (range (b i)) ↔ 0 ≤ phi z) :
    ∀ᵐ w : d6, 0 < ell w → ∃! i,
      q ∈ F i '' convexHull ℝ (range (b i)) ∧
        ∀ k, (b i).coord k ((F i).symm q) = 0 →
          0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w := by
  have a95 (i : I) : ∀ᵐ w : d6,
      q ∈ F i '' convexHull ℝ (range (b i)) →
        ∀ k, (b i).coord k ((F i).symm q) = 0 →
          fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w ≠ 0 := by
    by_cases hqi : q ∈ F i '' convexHull ℝ (range (b i))
    · have hqt : q ∈ (F i).target := by
        obtain ⟨z, hz, rfl⟩ := hqi
        exact (F i).map_source (hsource i hz)
      have hk (k : Fin 3) : ∀ᵐ w : d6,
          fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w ≠ 0 := by
        rw [ae_iff]
        simpa only [not_not] using
          lcM (F i) (b i) (hF i) (hFi i) hqt k
      filter_upwards [ae_all_iff.mpr hk] with w hw
      exact fun _ k _ => hw k
    · exact Eventually.of_forall (fun _ h => (hqi h).elim)
  filter_upwards [ae_all_iff.mpr a95] with w hw
  intro ar3
  have hd := oIX jw w
  have hs := hd.tendsto_slope_zero_right.eventually_const_lt ar3
  have abf : Tendsto (fun r : ℝ => q + r • w) (𝓝[>] 0) (𝓝 q) := by
    have hc : ContinuousAt (fun r : ℝ => q + r • w) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have acX : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      q + r • w ∈ ⋃ i, F i '' convexHull ℝ (range (b i)) := by
    filter_upwards [hs, abf.eventually wD, self_mem_nhdsWithin] with r hr hreg hrpos
    apply hreg.mpr
    have cz9 : 0 < r := hrpos
    simp only [zero_add, zero_smul, add_zero, hzero, sub_zero, smul_eq_mul] at hr
    exact ((mul_pos_iff_of_pos_left (inv_pos.mpr cz9)).mp hr).le
  exact oD8 F b hFi hsource cW acX hw
theorem uQe
    {I : Type*}
    (F : I → Qa d6 d6)
    (b : I → Qh (Fin 3) ℝ d6)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    {q : d6} {phi : d6 → ℝ}
    {ell : d6 →L[ℝ] ℝ} (jw : HasFDerivAt phi ell q)
    (hzero : phi q = 0) (hell : ell ≠ 0)
    (wD : ∀ᶠ z in 𝓝 q,
      z ∈ ⋃ i, F i '' convexHull ℝ (range (b i)) ↔ 0 ≤ phi z)
    (i : I) (hqi : q ∈ F i '' convexHull ℝ (range (b i)))
    (w : d6)
    (hw : ∀ k, (b i).coord k ((F i).symm q) = 0 →
      0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w) : 0 < ell w := by
  let C : Set d6 := {v | ∀ k, (b i).coord k ((F i).symm q) = 0 →
    0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q v}
  have hopen : IsOpen C := by
    have hk (k : Fin 3) : IsOpen {v : d6 |
        (b i).coord k ((F i).symm q) = 0 →
          0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q v} := by
      by_cases h : (b i).coord k ((F i).symm q) = 0
      · simp only [h, true_implies]
        exact isOpen_lt continuous_const (ContinuousLinearMap.continuous _)
      · simpa only [h, false_implies, ofPred_true] using isOpen_univ
    simpa only [C, ofPred_forall] using isOpen_iInter_of_finite hk
  apply uQ6 ell hell hopen ?_ hw
  intro v hv
  have hd := oIX jw v
  have c99 := jw7 (F i) (b i)
    (hFi i) (hsource i) hqi hv
  have abf : Tendsto (fun r : ℝ => q + r • v) (𝓝[>] 0) (𝓝 q) := by
    have hc : ContinuousAt (fun r : ℝ => q + r • v) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [c99, abf.eventually wD, self_mem_nhdsWithin] with r hr hreg hrpos
  have hnonneg := hreg.mp (mem_iUnion.mpr ⟨i, interior_subset hr⟩)
  have cz9 : 0 < r := hrpos
  simp only [zero_add, zero_smul, add_zero, hzero, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr cz9.le) hnonneg
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem lcJ (B : bWH) :
    B.rE.akz ⊆ B.rE.carrier :=
  fun _ hp => B.rE.aoL.frontier_subset
    (B.rE.b9t (Or.inl (Or.inl (Or.inl hp))))
private theorem fLe (p : Prop) [Decidable p] (S : Set d6) :
    (if p then S else ∅) ⊆ S := by
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _
private theorem fLf (B : bWH) (right : Bool)
    {p : d6}
    (hp : p ∈ if right then B.rE.ajW else B.rE.akV)
    (jG : p ∈ B.rE.akz) : p = (B.rE.ajE right).map 0 := by
  rw [← B.rE.aVu] at hp
  obtain ⟨t, ht, heq⟩ := hp
  have ht0 := (eNB B.rE right ht).mp
    (heq.symm ▸ jG)
  simpa only [ht0] using heq.symm
namespace dam
variable {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
  {U : Set d6} {C : cHK alpha beta A B U}
  {corner : Bool → J} {sigma : ℝ → d6} {T : ℝ}
  (D : dam C corner sigma T)
theorem dQg (j : J) (a2U : j = corner false ∨ j = corner true)
    (i : Fin D.chain.count) : C.carrier j ∩ (D.chain.rE i).carrier ⊆
      (D.chain.rE i).akV ∪ (D.chain.rE i).ajW := by
  intro p hp
  have hcap : p ∈ C.carrier (corner false) ∪ C.carrier (corner true) := by
    rcases a2U with rfl | rfl
    · exact Or.inl hp.1
    · exact Or.inr hp.1
  rcases (D.dAG i).subset ⟨hcap, hp.2⟩ with h | h
  · exact Or.inl (fLe _ _ h)
  · exact Or.inr (fLe _ _ h)
theorem eNC
    (htip : ∀ e : Bool,
      sigma (if e then T - C.radius (corner e) else C.radius (corner e)) ∈
        ({C.chart (corner e) (C.radius (corner e), 0),
          C.chart (corner e) (0, C.radius (corner e))} : Set d6))
    (j : J) (a2U : j = corner false ∨ j = corner true) (i : Fin D.chain.count) :
    C.carrier j ∩ (D.chain.rE i).akz ⊆
      {C.chart j (C.radius j, 0), C.chart j (0, C.radius j)} := by
  intro p hp
  have bO9 (e : Bool) (h : p ∈ ({C.chart (corner e) (C.radius (corner e), 0),
      C.chart (corner e) (0, C.radius (corner e))} : Set d6)) :
      p ∈ ({C.chart j (C.radius j, 0), C.chart j (0, C.radius j)} : Set d6) := by
    by_cases he : j = corner e
    · simpa only [he] using h
    · have hmem : p ∈ C.carrier (corner e) := by
        rcases h with h | h
        · have ht := ((C.b5F (corner e)).symm.subset
            (Or.inl ⟨C.radius (corner e), ⟨(C.radius_pos _).le, le_rfl⟩,
              (C.c0e (corner e) (C.radius (corner e))).symm⟩)).1
          exact h.symm ▸ ht
        · have ht := ((C.b5F (corner e)).symm.subset
            (Or.inr ⟨C.radius (corner e), ⟨(C.radius_pos _).le, le_rfl⟩,
              (C.c0f (corner e) (C.radius (corner e))).symm⟩)).1
          exact h.symm ▸ ht
      exact (disjoint_left.mp (C.separated he) hp.1 hmem).elim
  have hcap : p ∈ C.carrier (corner false) ∪ C.carrier (corner true) := by
    rcases a2U with rfl | rfl
    · exact Or.inl hp.1
    · exact Or.inr hp.1
  have csP := lcJ (.bx6 D.chain i) hp.2
  rcases (D.dAG i).subset ⟨hcap, csP⟩ with h | h
  · by_cases j8 : D.chain.cut i.castSucc = C.radius (corner (if D.reversed then true else false))
    · rw [if_pos j8] at h
      have hb := fLf (.bx6 D.chain i) false h hp.2
      change p = ((D.chain.rE i).ajE false).map 0 at hb
      rw [D.chain.eJh] at hb
      change p = sigma (if D.reversed then T - D.chain.cut i.castSucc
        else D.chain.cut i.castSucc) at hb
      rw [j8] at hb
      apply bO9 (if D.reversed then true else false)
      have heq : p = sigma (if (if D.reversed then true else false) then
          T - C.radius (corner (if D.reversed then true else false))
          else C.radius (corner (if D.reversed then true else false))) := by
        cases hrev : D.reversed <;>
          simpa only [hrev, Bool.false_eq_true, if_false, if_true] using hb
      rw [heq]
      exact htip _
    · rw [if_neg j8] at h
      exact h.elim
  · by_cases j8 : D.chain.cut i.succ = T - C.radius (corner (if D.reversed then false else true))
    · rw [if_pos j8] at h
      have hb := fLf (.bx6 D.chain i) true h hp.2
      change p = ((D.chain.rE i).ajE true).map 0 at hb
      rw [D.chain.eJh] at hb
      change p = sigma (if D.reversed then T - D.chain.cut i.succ
        else D.chain.cut i.succ) at hb
      rw [j8] at hb
      apply bO9 (if D.reversed then false else true)
      have heq : p = sigma (if (if D.reversed then false else true) then
          T - C.radius (corner (if D.reversed then false else true))
          else C.radius (corner (if D.reversed then false else true))) := by
        cases hrev : D.reversed <;>
          simpa only [hrev, Bool.false_eq_true, if_false, if_true, sub_sub_cancel] using hb
      rw [heq]
      exact htip _
    · rw [if_neg j8] at h
      exact h.elim
end dam
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT
theorem oGD
    {I J : Type*} [Finite I] [Finite J]
    (H : J → Qa (ℝ × ℝ) d6) (r : J → ℝ)
    (face : J → Bool × Bool → auq d6) (positive : J → Bool)
    (C : J → Bool × Bool → Qa d6 d6)
    (b : J → Bool × Bool → Qh (Fin 3) ℝ d6)
    (hC : ∀ e i, Qc (𝓡 2) (𝓡 2) ∞ (C e i) (C e i).source)
    (hCi : ∀ e i, Qc (𝓡 2) (𝓡 2) ∞ (C e i).symm (C e i).target)
    (hsource : ∀ e i, convexHull ℝ (range (b e i)) ⊆ (C e i).source)
    (o7 : ∀ e i, (face e i).carrier = C e i '' convexHull ℝ (range (b e i)))
    (fq : ∀ e i k, ((face e i).boundary k).map = C e i ∘
      adz (b e i (k.succAbove 0)) (b e i (k.succAbove 1)))
    (hsub : ∀ e i, (face e i).carrier ⊆ H e '' ((H e).source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ e i, ∀ t ∈ Icc (0 : ℝ) 1, ((face e i).boundary 1).map t =
      H e (aey 0 i (0, t * r e)))
    (fO : ∀ e i, ∀ t ∈ Icc (0 : ℝ) 1, ((face e i).boundary 2).map t =
      H e (aey 0 i (t * r e, 0)))
    (ahd : ∀ e i t, ((face e i).boundary 0).map t =
      (1 - t) • H e (aey 0 i (r e, 0)) +
        t • H e (aey 0 i (0, r e)))
    (L : I → d6 ≃L[ℝ] d6)
    (lo : I → ℝ → ℝ) (a d ua wa ub wb ra rb : I → ℝ)
    (B : ∀ i, ajc (L i).toHomeomorph.toOpenPartialHomeomorph
      (lo i) (a i) (d i) (ua i) (wa i) (ub i) (wb i) (ra i) (rb i))
    {U K R : Set d6}
    (aQm : ∀ e, (fun t : ℝ => H e (0, t * r e)) '' Icc 0 1 ∪
      (fun t : ℝ => H e (t * r e, 0)) '' Icc 0 1 ⊆ K)
    (ffr : ∀ e, (⋃ i, ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
      (face e i).carrier) ⊆ R)
    (fL2 : ∀ i, (B i).carrier ⊆ R)
    (jG : ∀ i, (B i).akz ⊆ K)
    (hcover : ∀ p ∈ closure U ∩ K, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ R)
    (T : vE) (hT : T.tobzA.support = closure (U \ R)) :
    ∃ S : vE,
      S.tobzA.support = T.tobzA.support ∧
      S.tobzA.caI T.tobzA ∧
      (∀ e i, (if positive e then i = (true, true) else i ≠ (true, true)) →
        ∀ t : S.Triangle, aqX
          (OpenPartialHomeomorph.refl d6) (C e i) (acE S t) (b e i)) ∧
      ∀ i (t : S.Triangle) (j : Fin (B i).interface.count × Bool),
        aqX (OpenPartialHomeomorph.refl d6)
          ((B i).adI j) (acE S t) ((B i).aa5 j) := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨lines, _, hsupport, sW⟩ := uNq
    L lo a d ua wa ub wb ra rb B fL2 jG hcover T hT
  have hfinite (s : Finset J) : ∃ S : vE,
      S.tobzA.support = T.tobzA.support ∧
      S.tobzA.caI T.tobzA ∧
      (∀ e ∈ s, ∀ i, (if positive e then i = (true, true) else i ≠ (true, true)) →
        ∀ t : S.Triangle, aqX
          (OpenPartialHomeomorph.refl d6) (C e i) (acE S t) (b e i)) ∧
      ∀ i (t : S.Triangle) (j : Fin (B i).interface.count × Bool),
        aqX (OpenPartialHomeomorph.refl d6)
          ((B i).adI j) (acE S t) ((B i).aa5 j) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨T.ac7 lines, hsupport, T.dQy lines,
        by simp, sW⟩
    | @insert e s _ ih =>
      obtain ⟨S, hS, hST, adJ, aQl⟩ := ih
      obtain ⟨cuts, _, hsupport', hcap⟩ := lf5
        (H e) (r e) (face e) (positive e) (C e) (b e)
        (hC e) (hCi e) (hsource e) (o7 e) (fq e)
        (hsub e) (kJ e) (fO e) (ahd e)
        (aQm e) (ffr e) hcover S (hS.trans hT)
      refine ⟨S.ac7 cuts, hsupport'.trans hS,
        (S.dQy cuts).trans hST, ?_, ?_⟩
      · intro f hf i hi
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact hcap i hi
        · exact jxW
            (S.dQy cuts) (C f i) (b f i) (hsource f i)
            (adJ f hf i hi)
      · intro i t j
        exact jxW
          (S.dQy cuts) ((B i).adI j) ((B i).aa5 j)
          ((B i).bdy j) (fun u => aQl i u j) t
  obtain ⟨S, hS, hST, adJ, aQl⟩ := hfinite Finset.univ
  exact ⟨S, hS, hST, fun e => adJ e (Finset.mem_univ e), aQl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
theorem uOI
    {I : Type*} [Finite I]
    (F : I → Qa Plane d6)
    (b : I → Qh (Fin 3) ℝ Plane)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (aXV : ∀ i j, i ≠ j → aqX (F i) (F j) (b i) (b j))
    (marks : Finset d6)
    (hmarks : (marks : Set d6) ⊆ ⋃ i, F i '' convexHull ℝ (range (b i))) :
    ∃ (m : ℕ) (G : Fin m → Qa Plane d6)
      (d : Fin m → Qh (Fin 3) ℝ Plane),
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (G p) (G p).source) ∧
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (G p).symm (G p).target) ∧
      (∀ p, convexHull ℝ (range (d p)) ⊆ (G p).source) ∧
      (∀ p q, p ≠ q → aqX (G p) (G q) (d p) (d q)) ∧
      (⋃ p, G p '' convexHull ℝ (range (d p))) = ⋃ i, F i '' convexHull ℝ (range (b i)) ∧
      ∀ q ∈ marks, ∃ p k, G p (d p k) = q := by
  classical
  let M (i : I) := (vE.single (b i) (b i).ind).dQD
    (marks.image (F i).symm)
  have hsupport (i : I) : (M i).tobzA.support = convexHull ℝ (range (b i)) := by
    rw [vE.oH5, vE.bH4]
  have aGe (i : I) (t : (M i).Triangle) :
      convexHull ℝ (range (acE (M i) t)) ⊆ convexHull ℝ (range (b i)) := by
    rw [← hsupport i]
    exact aMZ (M i) t
  obtain ⟨lV, hcover⟩ := lgO
    F b hsource aXV M hsupport
  let Child := (i : I) × (M i).Triangle
  let _ := Fintype.ofFinite Child
  let index := Fintype.equivFin Child
  let G : Fin (Fintype.card Child) → Qa Plane d6 :=
    fun p => F (index.symm p).1
  let d : Fin (Fintype.card Child) → Qh (Fin 3) ℝ Plane :=
    fun p => acE (M (index.symm p).1) (index.symm p).2
  refine ⟨Fintype.card Child, G, d, fun p => hF _, fun p => hFi _,
    fun p => (aGe _ _).trans (hsource _), ?_, ?_, ?_⟩
  · intro p q hpq
    exact lV (index.symm p) (index.symm q) (fun h => hpq (index.symm.injective h))
  · rw [← hcover]
    ext q
    constructor
    · intro hq
      obtain ⟨p, hp⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨index.symm p, hp⟩
    · intro hq
      obtain ⟨p, hp⟩ := mem_iUnion.mp hq
      apply mem_iUnion.mpr
      refine ⟨index p, ?_⟩
      change q ∈ F (index.symm (index p)).1 ''
        convexHull ℝ (range (acE (M (index.symm (index p)).1)
          (index.symm (index p)).2))
      rw [index.symm_apply_apply]
      exact hp
  · intro q hq
    obtain ⟨i, z, hz, hzq⟩ := mem_iUnion.mp (hmarks hq)
    have yQ : (F i).symm q = z := by
      rw [← hzq]
      exact (F i).left_inv (hsource i hz)
    have fMh : z ∈ marks.image (F i).symm :=
      Finset.mem_image.mpr ⟨q, hq, yQ⟩
    have c8x : z ∈ (vE.single (b i) (b i).ind).tobzA.support := by
      rw [vE.bH4]
      exact hz
    obtain ⟨t, ht, v, hv, hpos⟩ :=
      (vE.single (b i) (b i).ind).uOJ
        (marks.image (F i).symm) fMh c8x
    let triangle : (M i).Triangle := ⟨t, ht⟩
    have lgP : v ∈ range ((M i).akA triangle) := by
      rw [(M i).b0h]
      exact hv
    obtain ⟨k, hk⟩ := lgP
    refine ⟨index ⟨i, triangle⟩, k, ?_⟩
    change F (index.symm (index ⟨i, triangle⟩)).1
      (acE (M (index.symm (index ⟨i, triangle⟩)).1)
        (index.symm (index ⟨i, triangle⟩)).2 k) = q
    rw [index.symm_apply_apply]
    change F i ((M i).position ((M i).akA triangle k)) = q
    change (M i).position v = z at hpos
    rw [hk, hpos]
    exact hzq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
theorem lfI
    {I J : Type*} [Finite I] [Finite J]
    (F : I → Qa d6 d6)
    (lo : I → ℝ → ℝ) (a b ua wa ub wb ra rb : I → ℝ)
    (B : ∀ i, ajc (F i) (lo i) (a i) (b i)
      (ua i) (wa i) (ub i) (wb i) (ra i) (rb i))
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hBB : ∀ (p q : (i : I) × (Fin (B i).interface.count × Bool)), p ≠ q →
      aqX
        ((B p.1).adI p.2) ((B q.1).adI q.2)
        ((B p.1).aa5 p.2) ((B q.1).aa5 q.2))
    (ahw : ∀ i (right : Bool), ∃ u v : d6,
      ((B i).ajE right).map '' Icc (0 : ℝ) 1 = segment ℝ u v)
    (G : J → Qa Plane d6)
    (d : J → Qh (Fin 3) ℝ Plane)
    (hG : ∀ j, Qc (𝓡 2) (𝓡 2) ∞ (G j) (G j).source)
    (hGi : ∀ j, Qc (𝓡 2) (𝓡 2) ∞ (G j).symm (G j).target)
    (hsource : ∀ j, convexHull ℝ (range (d j)) ⊆ (G j).source)
    (hGG : ∀ j k, j ≠ k → aqX (G j) (G k) (d j) (d k))
    (k : J → Fin 3) (u v : J → d6)
    (ahd : ∀ j, G j '' affineSegment ℝ (d j ((k j).succAbove 0))
      (d j ((k j).succAbove 1)) = segment ℝ (u j) (v j))
    (o9 : ∀ i j, (B i).carrier ∩ (G j '' convexHull ℝ (range (d j))) ⊆
      (B i).akV ∪ (B i).ajW)
    (hcap : ∀ i j, (B i).carrier ∩ (G j '' convexHull ℝ (range (d j))) ⊆
      G j '' affineSegment ℝ (d j ((k j).succAbove 0)) (d j ((k j).succAbove 1)))
    (T : vE)
    (eN2 : ∀ (t : T.Triangle) j,
      aqX (OpenPartialHomeomorph.refl d6)
        (G j) (acE T t) (d j))
    (fLT : ∀ (t : T.Triangle) i (p : Fin (B i).interface.count × Bool),
      aqX (OpenPartialHomeomorph.refl d6)
        ((B i).adI p) (acE T t) ((B i).aa5 p)) :
    ∃ (m : ℕ) (C : Fin m → Qa Plane d6)
      (c : Fin m → Qh (Fin 3) ℝ Plane),
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p) (C p).source) ∧
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p).symm (C p).target) ∧
      (∀ p, convexHull ℝ (range (c p)) ⊆ (C p).source) ∧
      (∀ p q, p ≠ q → aqX (C p) (C q) (c p) (c q)) ∧
      (⋃ p, C p '' convexHull ℝ (range (c p))) =
        ((⋃ j, G j '' convexHull ℝ (range (d j))) ∪ ⋃ i, (B i).carrier) ∪
          T.tobzA.support := by
  classical
  choose M hsupport _ kS using fun i =>
    oHi (B i) (ahw i) G d hsource
      k u v ahd (o9 i) (hcap i)
  let K := (i : I) × (Fin (B i).interface.count × Bool)
  let E : K → Qa Plane d6 :=
    fun p => (B p.1).adI p.2
  let e : K → Qh (Fin 3) ℝ Plane := fun p => (B p.1).aa5 p.2
  let mesh : K → vE := fun p => M p.1 p.2
  let Child := (p : K) × (mesh p).Triangle
  have aGe (p : Child) : convexHull ℝ (range (acE (mesh p.1) p.2)) ⊆
      convexHull ℝ (range (e p.1)) := by
    rw [← hsupport p.1.1 p.1.2]
    exact aMZ (mesh p.1) p.2
  have bWQ (p : K) : convexHull ℝ (range (e p)) ⊆ (E p).source :=
    (B p.1).bdy p.2
  obtain ⟨lg4, hcover⟩ := lgO
    E e bWQ hBB mesh (fun p => hsupport p.1 p.2)
  let A := J ⊕ (Child ⊕ T.Triangle)
  let C : A → Qa Plane d6 := Sum.elim G
    (Sum.elim (fun p => E p.1) (fun _ => OpenPartialHomeomorph.refl d6))
  let c : A → Qh (Fin 3) ℝ Plane := Sum.elim d
    (Sum.elim (fun p => acE (mesh p.1) p.2) (acE T))
  have hC (p : A) : Qc (𝓡 2) (𝓡 2) ∞ (C p) (C p).source := by
    rcases p with j | p
    · exact hG j
    · rcases p with p | t
      · exact (B p.1.1).ce5 (hF p.1.1) p.1.2
      · exact contMDiffOn_id
  have hCi (p : A) : Qc (𝓡 2) (𝓡 2) ∞ (C p).symm (C p).target := by
    rcases p with j | p
    · exact hGi j
    · rcases p with p | t
      · exact (B p.1.1).ckO (hFi p.1.1) p.1.2
      · exact contMDiffOn_id
  have bth (p : A) : convexHull ℝ (range (c p)) ⊆ (C p).source := by
    rcases p with j | p
    · exact hsource j
    · rcases p with p | t
      · exact (aGe p).trans (bWQ p.1)
      · exact subset_univ _
  have ibd (t : T.Triangle) (p : Child) :
      aqX (OpenPartialHomeomorph.refl d6)
        (E p.1) (acE T t) (acE (mesh p.1) p.2) :=
    jxR _ _ (acE T t) (e p.1)
      (acE T t) (acE (mesh p.1) p.2)
      (subset_univ _) (bWQ p.1) (Subset.refl _) (aGe p)
      (fLT t p.1.1 p.1.2)
  have aXV (p q : A) (hpq : p ≠ q) :
      aqX (C p) (C q) (c p) (c q) := by
    rcases p with j | p
    · rcases q with l | q
      · exact hGG j l (fun h => hpq (congrArg Sum.inl h))
      · rcases q with q | t
        · exact (kS q.1.1 q.1.2 q.2 j).symm
        · exact (eN2 t j).symm
    · rcases p with p | t
      · rcases q with j | q
        · exact kS p.1.1 p.1.2 p.2 j
        · rcases q with q | s
          · exact lg4 p q (fun h => hpq (congrArg (Sum.inr ∘ Sum.inl) h))
          · exact (ibd s p).symm
      · rcases q with j | q
        · exact eN2 t j
        · rcases q with q | s
          · exact ibd t q
          · exact jys T
              (OpenPartialHomeomorph.refl d6) (subset_univ _) t s
              (fun h => hpq (congrArg (Sum.inr ∘ Sum.inr) h))
  have aQl : (⋃ p : K, E p '' convexHull ℝ (range (e p))) =
      ⋃ i, (B i).carrier := by
    ext x
    simp only [K, E, e, mem_iUnion, Sigma.exists, ← ajc.aLP]
    simp only [ajc.carrier, mem_iUnion]
  have ajC : (⋃ p : A, C p '' convexHull ℝ (range (c p))) =
      ((⋃ j, G j '' convexHull ℝ (range (d j))) ∪ ⋃ i, (B i).carrier) ∪
        T.tobzA.support := by
    simp only [A, C, c, iUnion_sum, Sum.elim_inl, Sum.elim_inr,
      OpenPartialHomeomorph.refl_apply, image_id]
    rw [hcover, aQl, dNN, union_assoc]
  let _ := Fintype.ofFinite A
  let index := Fintype.equivFin A
  refine ⟨Fintype.card A, C ∘ index.symm, c ∘ index.symm,
    fun p => hC _, fun p => hCi _, fun p => bth _, ?_, ?_⟩
  · intro p q hpq
    exact aXV _ _ (fun h => hpq (index.symm.injective h))
  · rw [← ajC]
    ext x
    constructor
    · rintro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index.symm p, hp⟩
    · rintro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨index p, ?_⟩
      simpa only [Function.comp_apply, index.symm_apply_apply] using hp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
open PoincareMT.Topology.Surface
namespace PoincareMT
namespace bWH
theorem dAS (B E : bWH)
    (h : Disjoint B.rE.carrier E.rE.carrier)
    (i : Fin B.rE.interface.count × Bool) (j : Fin E.rE.interface.count × Bool) :
    aqX (B.rE.adI i) (E.rE.adI j)
      (B.rE.aa5 i) (E.rE.aa5 j) := by
  apply aqX.disjoint
  rw [← B.rE.aLP, ← E.rE.aLP]
  exact h.mono (fun _ hp => mem_iUnion.mpr ⟨i, hp⟩) (fun _ hp => mem_iUnion.mpr ⟨j, hp⟩)
end bWH
namespace bWG
theorem fLP {gamma : ℝ → d6} {a b : ℝ}
    {U : Set d6} (E : bWG gamma a b U)
    (p q : (i : Fin E.count) × (Fin (E.rE i).interface.count × Bool)) (hpq : p ≠ q) :
    aqX ((E.rE p.1).adI p.2)
      ((E.rE q.1).adI q.2) ((E.rE p.1).aa5 p.2)
      ((E.rE q.1).aa5 q.2) :=
  jxL _ _ _ _ _ _ _ _ _ _ E.rE
    (fun k => segment ℝ (gamma (E.cut k)) (gamma (E.cut k) + E.length • E.direction (E.cut k)))
    E.eNL E.eNM E.separated E.adjacent p q hpq
end bWG
namespace daz
theorem fLP {gamma : Bool → ℝ → d6} {T b : Bool → ℝ}
    {U : Set d6} (P : daz gamma T b U)
    (p q : (e : Bool) × (Fin (P.rE e).interface.count × Bool)) (hpq : p ≠ q) :
    aqX ((P.rE p.1).adI p.2)
      ((P.rE q.1).adI q.2) ((P.rE p.1).aa5 p.2)
      ((P.rE q.1).aa5 q.2) := by
  have mD (i : Fin (P.rE false).interface.count × Bool)
      (j : Fin (P.rE true).interface.count × Bool) :=
    lfq (P.rE false) (P.rE true) true false
      (by
        rw [(P.rE false).aVu]
        exact P.intersection.trans (P.h9N false).symm)
      (by rw [(P.rE false).aVu, (P.rE true).aVu]
          exact (P.h9N false).trans (P.h9N true).symm) i j
  rcases p with ⟨e, i⟩
  rcases q with ⟨f, j⟩
  cases e <;> cases f
  · exact lfr (P.rE false) i j
      (fun h => hpq (by cases h; rfl))
  · exact mD i j
  · exact (mD j i).symm
  · exact lfr (P.rE true) i j
      (fun h => hpq (by cases h; rfl))
end daz
namespace eNN
theorem oGx
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
    {C : bFA gamma sigma T S U}
    (J : eNN C b) (e : Bool) (i : Fin (J.chain e).count)
    (f : Bool) (p : Fin ((J.chain e).rE i).interface.count × Bool)
    (q : Fin (J.patch.rE f).interface.count × Bool) :
    aqX (((J.chain e).rE i).adI p)
      ((J.patch.rE f).adI q) (((J.chain e).rE i).aa5 p)
      ((J.patch.rE f).aa5 q) := by
  by_cases hef : e = f
  · subst f
    by_cases aph : (J.chain e).cut (if e then i.castSucc else i.succ) = b e
    · have aLO : ((J.patch.rE e).ajE e).map '' Icc (0 : ℝ) 1 =
          (((J.chain e).rE i).ajE (!e)).map '' Icc (0 : ℝ) 1 := by
        rw [(J.patch.rE e).aVu, ((J.chain e).rE i).aVu,
          J.oFe]
        cases e
        · change _ = ((J.chain false).rE i).ajW
          change (J.chain false).cut i.succ = b false at aph
          rw [(J.chain false).eNM, aph]
        · change _ = ((J.chain true).rE i).akV
          change (J.chain true).cut i.castSucc = b true at aph
          rw [(J.chain true).eNL, aph]
      have hinter : (J.patch.rE e).carrier ∩ ((J.chain e).rE i).carrier =
          ((J.patch.rE e).ajE e).map '' Icc (0 : ℝ) 1 := by
        rw [aLO, ((J.chain e).rE i).aVu, J.ldL]
        cases e <;> exact if_pos aph
      exact (lfq (J.patch.rE e)
        ((J.chain e).rE i) e (!e) hinter aLO q p).symm
    · have hd : Disjoint (J.patch.rE e).carrier ((J.chain e).rE i).carrier := by
        apply disjoint_iff_inter_eq_empty.mpr
        rw [J.ldL]
        cases e <;> exact if_neg aph
      exact bWH.dAS
        (.bx6 (J.chain e) i) (.iaB J.patch e) hd.symm p q
  · have hf : f = !e := by cases e <;> cases f <;> simp_all
    subst f
    exact bWH.dAS
      (.bx6 (J.chain e) i) (.iaB J.patch (!e)) (J.oFd e i).symm p q
end eNN
namespace bWM
theorem lfu
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
    {C : bFA gamma sigma T S U}
    (D : bWM C b)
    (p q : (i : D.bPf) × (Fin (D.awF i).rE.interface.count × Bool))
    (hpq : p ≠ q) :
    aqX ((D.awF p.1).rE.adI p.2)
      ((D.awF q.1).rE.adI q.2) ((D.awF p.1).rE.aa5 p.2)
      ((D.awF q.1).rE.aa5 q.2) := by
  have oGy (e : Bool) (i : Fin (D.joined.chain e).count) (j : Fin D.third.count) :
      Disjoint (D.third.rE j).carrier ((D.joined.chain e).rE i).carrier :=
    (D.separated j).mono_right fun _ hp => mem_iUnion.mpr ⟨e, Or.inl (mem_iUnion.mpr ⟨i, hp⟩)⟩
  have oGz (e : Bool) (j : Fin D.third.count) :
      Disjoint (D.third.rE j).carrier (D.joined.patch.rE e).carrier :=
    (D.separated j).mono_right fun _ hp => mem_iUnion.mpr ⟨e, Or.inr hp⟩
  rcases p with ⟨⟨e, i⟩ | (e | i), p⟩
  · rcases q with ⟨⟨f, j⟩ | (f | j), q⟩
    · by_cases hef : e = f
      · subst f
        exact (D.joined.chain e).fLP ⟨i, p⟩ ⟨j, q⟩
          (fun h => hpq (by cases h; rfl))
      · have hd : Disjoint ((D.joined.chain e).rE i).carrier
            ((D.joined.chain f).rE j).carrier := by
          cases e <;> cases f
          · exact (hef rfl).elim
          · exact D.joined.ldN i j
          · exact (D.joined.ldN j i).symm
          · exact (hef rfl).elim
        exact bWH.dAS
          (.bx6 (D.joined.chain e) i) (.bx6 (D.joined.chain f) j) hd p q
    · exact D.joined.oGx e i f p q
    · exact bWH.dAS
        (.bx6 (D.joined.chain e) i) (.bx6 D.third j) (oGy e i j).symm p q
  · rcases q with ⟨⟨f, j⟩ | (f | j), q⟩
    · exact (D.joined.oGx f j e q p).symm
    · exact D.joined.patch.fLP ⟨e, p⟩ ⟨f, q⟩
        (fun h => hpq (by cases h; rfl))
    · exact bWH.dAS
        (.iaB D.joined.patch e) (.bx6 D.third j) (oGz e j).symm p q
  · rcases q with ⟨⟨f, j⟩ | (f | j), q⟩
    · exact bWH.dAS
        (.bx6 D.third i) (.bx6 (D.joined.chain f) j) (oGy f j i) p q
    · exact bWH.dAS
        (.bx6 D.third i) (.iaB D.joined.patch f) (oGz f i) p q
    · exact D.third.fLP ⟨i, p⟩ ⟨j, q⟩ (fun h => hpq (by cases h; rfl))
end bWM
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT.b0U
variable {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
  {C : dQC base alpha beta D A B U} (P : b0U C)
def piece : Fin 3 ⊕ P.bPf → Set d6
  | .inl j => C.carrier j
  | .inr i => (P.awF i).rE.carrier
theorem dQt : (⋃ i, P.piece i) = P.carrier := by
  have h : (⋃ i, P.piece i) = (⋃ j, C.carrier j) ∪ ⋃ i, (P.awF i).rE.carrier := by
    ext p
    simp only [piece, mem_iUnion, Sum.exists, mem_union]
  change (⋃ i, P.piece i) =
    (⋃ j, C.carrier j) ∪ (P.bWN.bands ∪ (P.a7B.bands ∪ P.a7C.bands))
  rw [h, P.fLN]
theorem dQu (i : Fin 3 ⊕ P.bPf) : Qd (P.piece i) := by
  cases i with
  | inl j => exact C.compact j
  | inr i => exact isCompact_iUnion fun j => ((P.awF i).rE.face j).gvA
theorem lfm (i : Fin 3 ⊕ P.bPf) : P.piece i ⊆ closure U := by
  cases i with
  | inl j => exact C.occupied j
  | inr i => exact (P.iav i).trans P.occupied
theorem lfn
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B)) :
    ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧ ∀ i,
        frontier (P.piece i) ⊆ frontier U ∪ ⋃ l ∈ lines, {z | l z = 0} := by
  have hlocal (i : Fin 3 ⊕ P.bPf) :
      ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
        (∀ l ∈ lines, Function.Surjective l) ∧
          frontier (P.piece i) \ frontier U ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
    cases i with
    | inl j =>
      obtain ⟨_, _, lines, aRR, hcap⟩ := lcN
        (C.radius_pos j) (C.chart j) (C.cap j) (C.positive j)
        (C.erR j) (C.erS j) (C.cHO j)
        (C.dQv j) (C.dQw j) (C.erT j) (C.erU j)
        (C.fLM j)
      exact ⟨lines, aRR, fun _ hp => (hcap hp.1).resolve_left hp.2⟩
    | inr i =>
      obtain ⟨lines, aRR, sW⟩ := iaw
        (P.awF i).frame (P.awF i).rE
      exact ⟨lines, aRR, fun _ hp =>
        (sW hp.1).resolve_left (fun h => hp.2 (P.iax cW i h))⟩
  obtain ⟨lines, aRR, hsub⟩ := Poincare.Topology.Plane.gvZ
    (fun i => frontier (P.piece i) \ frontier U) hlocal
  refine ⟨lines, aRR, ?_⟩
  intro i p hp
  by_cases h : p ∈ frontier U
  · exact Or.inl h
  · exact Or.inr (hsub (mem_iUnion.mpr ⟨i, hp, h⟩))
open Classical in
theorem lfo (hU : IsOpen U) (hcompact : Qd (closure U))
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B)) :
    ∃ (lines : List (d6 →ᵃ[ℝ] ℝ)) (core : vE),
      (∀ l ∈ lines, Function.Surjective l) ∧
      (∀ i, frontier (P.piece i) ⊆ frontier U ∪ ⋃ l ∈ lines, {z | l z = 0}) ∧
      core.tobzA.support = closure (U \ P.carrier) ∧
      core.tobzA.support ⊆ U ∧
      closure U = P.carrier ∪ core.tobzA.support ∧
      (∀ i, core.tobzA.support ∩ P.piece i ⊆
        frontier (P.piece i) ∩ ⋃ l ∈ lines, {z | l z = 0}) ∧
      ∃ (basis : Qh (Fin 3) ℝ Plane) (cuts : List (Plane →ᵃ[ℝ] ℝ))
        (Q : Finset ((vE.single basis basis.ind).ac7 cuts).Vertex → Prop),
        core = ((vE.single basis basis.ind).ac7 cuts).amV Q ∧
        core.tobzA.support ⊆ interior (convexHull ℝ (range basis)) := by
  obtain ⟨lines, aRR, iay⟩ := P.lfn cW
  have lC : ∀ i, frontier (P.piece i) ⊆ frontier U ∪
      (chartAt d6 (0 : d6)) ⁻¹'
        (⋃ l ∈ lines, {z | l z = 0}) := by
    intro i
    simpa using iay i
  have hcover : ∀ p ∈ closure U ∩ frontier U, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ ⋃ i, P.piece i := by
    rw [P.dQt]
    exact fun p hp => P.iaz cW p hp.2
  obtain ⟨core, lP, _, _, lU, aMW, kS, fLO⟩ :=
    iaA (0 : d6)
      hU hcompact (by intro p _; simp) P.piece (fun i => (P.dQu i).isClosed)
      P.lfm (Subset.refl (frontier U)) lines aRR lC hcover
  refine ⟨lines, core, aRR, iay, ?_, ?_, ?_, ?_, fLO⟩
  · simpa only [P.dQt, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      image_id] using lP
  · simpa using lU
  · simpa [P.dQt] using aMW
  · intro i
    simpa using kS i
end PoincareMT.b0U
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uLU
    {n0 n1 : ℕ}
    (F : Fin n0 ⊕ Fin n1 → Qa d6 d6)
    (lo : Fin n0 ⊕ Fin n1 → ℝ → ℝ)
    (a b ua wa ub wb ra rb : Fin n0 ⊕ Fin n1 → ℝ)
    (B : ∀ i, ajc (F i) (lo i) (a i) (b i)
      (ua i) (wa i) (ub i) (wb i) (ra i) (rb i))
    (bLQ : Fin (n0 + 1) → Set d6)
    (dm5 : ∀ i, (B (.inl i)).akV = bLQ i.castSucc)
    (c9P : ∀ i, (B (.inl i)).ajW = bLQ i.succ)
    (cHy : ∀ i j : Fin n0, i.succ < j.castSucc →
      Disjoint (B (.inl i)).carrier (B (.inl j)).carrier)
    (fLX : ∀ i j : Fin n0, i.succ = j.castSucc →
      (B (.inl i)).carrier ∩ (B (.inl j)).carrier = bLQ i.succ)
    (cQ1 : Fin (n1 + 1) → Set d6)
    (jtB : ∀ i, (B (.inr i)).akV = cQ1 i.castSucc)
    (oG8 : ∀ i, (B (.inr i)).ajW = cQ1 i.succ)
    (czM : ∀ i j : Fin n1, i.succ < j.castSucc →
      Disjoint (B (.inr i)).carrier (B (.inr j)).carrier)
    (hadj1 : ∀ i j : Fin n1, i.succ = j.castSucc →
      (B (.inr i)).carrier ∩ (B (.inr j)).carrier = cQ1 i.succ)
    (mD : ∀ (i : Fin n0) (j : Fin n1),
      Disjoint (B (.inl i)).carrier (B (.inr j)).carrier) :
    ∀ (p q : (i : Fin n0 ⊕ Fin n1) × (Fin (B i).interface.count × Bool)), p ≠ q →
      aqX
        ((B p.1).adI p.2) ((B q.1).adI q.2)
        ((B p.1).aa5 p.2) ((B q.1).aa5 q.2) := by
  have h0 := jxL _ _ _ _ _ _ _ _ _ _
    (fun i : Fin n0 => B (.inl i)) bLQ dm5 c9P cHy fLX
  have h1 := jxL _ _ _ _ _ _ _ _ _ _
    (fun i : Fin n1 => B (.inr i)) cQ1 jtB oG8 czM hadj1
  rintro ⟨i, p⟩ ⟨j, q⟩ hpq
  rcases i with i | i <;> rcases j with j | j
  · apply h0 ⟨i, p⟩ ⟨j, q⟩
    intro h
    apply hpq
    exact congrArg
      (fun x : (k : Fin n0) × (Fin (B (.inl k)).interface.count × Bool) =>
        (⟨.inl x.1, x.2⟩ :
          (k : Fin n0 ⊕ Fin n1) × (Fin (B k).interface.count × Bool))) h
  · apply aqX.disjoint
    rw [← (B (.inl i)).aLP,
      ← (B (.inr j)).aLP]
    exact (mD i j).mono (fun _ hx => mem_iUnion.mpr ⟨p, hx⟩)
      (fun _ hx => mem_iUnion.mpr ⟨q, hx⟩)
  · apply aqX.disjoint
    rw [← (B (.inr i)).aLP,
      ← (B (.inl j)).aLP]
    exact (mD j i).symm.mono (fun _ hx => mem_iUnion.mpr ⟨p, hx⟩)
      (fun _ hx => mem_iUnion.mpr ⟨q, hx⟩)
  · apply h1 ⟨i, p⟩ ⟨j, q⟩
    intro h
    apply hpq
    exact congrArg
      (fun x : (k : Fin n1) × (Fin (B (.inr k)).interface.count × Bool) =>
        (⟨.inr x.1, x.2⟩ :
          (k : Fin n0 ⊕ Fin n1) × (Fin (B k).interface.count × Bool))) h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT
theorem uLW
    {I : Type*} [Finite I]
    (H : Bool → Qa (ℝ × ℝ) d6) (r : Bool → ℝ)
    (face : Bool → Bool × Bool → auq d6) (positive : Bool → Bool)
    (C : Bool → Bool × Bool → Qa d6 d6)
    (b : Bool → Bool × Bool → Qh (Fin 3) ℝ d6)
    (hC : ∀ e i, Qc (𝓡 2) (𝓡 2) ∞ (C e i) (C e i).source)
    (hCi : ∀ e i, Qc (𝓡 2) (𝓡 2) ∞ (C e i).symm (C e i).target)
    (hsource : ∀ e i, convexHull ℝ (range (b e i)) ⊆ (C e i).source)
    (o7 : ∀ e i, (face e i).carrier = C e i '' convexHull ℝ (range (b e i)))
    (fq : ∀ e i k, ((face e i).boundary k).map = C e i ∘
      adz (b e i (k.succAbove 0)) (b e i (k.succAbove 1)))
    (hsub : ∀ e i, (face e i).carrier ⊆ H e '' ((H e).source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ e i, ∀ t ∈ Icc (0 : ℝ) 1, ((face e i).boundary 1).map t =
      H e (aey 0 i (0, t * r e)))
    (fO : ∀ e i, ∀ t ∈ Icc (0 : ℝ) 1, ((face e i).boundary 2).map t =
      H e (aey 0 i (t * r e, 0)))
    (ahd : ∀ e i t, ((face e i).boundary 0).map t =
      (1 - t) • H e (aey 0 i (r e, 0)) +
        t • H e (aey 0 i (0, r e)))
    (L : I → d6 ≃L[ℝ] d6)
    (lo : I → ℝ → ℝ) (a d ua wa ub wb ra rb : I → ℝ)
    (B : ∀ i, ajc (L i).toHomeomorph.toOpenPartialHomeomorph
      (lo i) (a i) (d i) (ua i) (wa i) (ub i) (wb i) (ra i) (rb i))
    {U K R : Set d6}
    (aQm : ∀ e, (fun t : ℝ => H e (0, t * r e)) '' Icc 0 1 ∪
      (fun t : ℝ => H e (t * r e, 0)) '' Icc 0 1 ⊆ K)
    (ffr : ∀ e, (⋃ i, ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
      (face e i).carrier) ⊆ R)
    (fL2 : ∀ i, (B i).carrier ⊆ R)
    (jG : ∀ i, (B i).akz ⊆ K)
    (hcover : ∀ p ∈ closure U ∩ K, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ R)
    (T : vE) (hT : T.tobzA.support = closure (U \ R)) :
    ∃ S : vE,
      S.tobzA.support = T.tobzA.support ∧
      S.tobzA.caI T.tobzA ∧
      (∀ e i, (if positive e then i = (true, true) else i ≠ (true, true)) →
        ∀ t : S.Triangle, aqX
          (OpenPartialHomeomorph.refl d6) (C e i) (acE S t) (b e i)) ∧
      ∀ i (t : S.Triangle) (j : Fin (B i).interface.count × Bool),
        aqX (OpenPartialHomeomorph.refl d6)
          ((B i).adI j) (acE S t) ((B i).aa5 j) := by
  obtain ⟨S, hS, hST, csc, aQl⟩ := oG4
    (H false) (r false) (face false) (positive false) (C false) (b false)
      (hC false) (hCi false) (hsource false) (o7 false) (fq false)
      (hsub false) (kJ false) (fO false) (ahd false)
      L lo a d ua wa ub wb ra rb B (aQm false) (ffr false)
      fL2 jG hcover T hT
  obtain ⟨lines, _, hsupport, cj8⟩ := lf5
    (H true) (r true) (face true) (positive true) (C true) (b true)
      (hC true) (hCi true) (hsource true) (o7 true) (fq true)
      (hsub true) (kJ true) (fO true) (ahd true)
      (aQm true) (ffr true) hcover S (hS.trans hT)
  refine ⟨S.ac7 lines, hsupport.trans hS,
    (S.dQy lines).trans hST, ?_, ?_⟩
  · intro e i hi
    cases e
    · exact jxW
        (S.dQy lines) (C false i) (b false i) (hsource false i)
        (csc i hi)
    · exact cj8 i hi
  · intro i t j
    exact jxW
      (S.dQy lines) ((B i).adI j) ((B i).aa5 j)
      ((B i).bdy j) (fun s => aQl i s j) t
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace bY.aMS bY.aTa
  oz.cbE oz.dDq
theorem wgo
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∀ kappa : ℝ, 0 < kappa →
          ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
            ∀ {M : Type u} [Qb M]
              [Qf (Qe ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
              [Qg M] [Qj M] [T2Space M] [T3Space M]
              [SecondCountableTopology M] [Qk M]
              (K : oz 3 M) (p : M),
              aBl K.flow kappa → Qd (univ : Set M) →
              aRm K →
              D < Real.sqrt ((K.flow.connection 0).aF p) *
                au4 (K.flow.metric 0) univ →
              (∃ N : amh K 0 epsilon, N.center = p) ∨
              (∃ A : nJ (K.flow.metric 0),
                A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core) := by
  classical
  obtain ⟨cHi, hL, cQ, abE⟩ :=
    wf8 P
  obtain ⟨bSK, hP, mo⟩ :=
    aFB.Positive.v8g P (v9q P)
  refine ⟨min cHi bSK, lt_min hL hP,
    (min_le_left _ _).trans cQ, ?_⟩
  intro epsilon hepsilon hε kappa aaS
  obtain ⟨C₀, hC₀, adJ⟩ :=
    mo epsilon hepsilon (hε.trans (min_le_right _ _))
  obtain ⟨C, hC, inH⟩ :=
    abE epsilon hepsilon (hε.trans (min_le_left _ _)) kappa aaS C₀ hC₀
  suffices h : ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qe ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
        [Qg M] [Qj M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa → Qd (univ : Set M) →
        aRm K →
        D < Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ →
        (∃ N : amh K 0 epsilon, N.center = p) ∨
        (∃ A : nJ (K.flow.metric 0),
          A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core) by
    obtain ⟨D, hD, h⟩ := h
    exact ⟨C, D, hC, hD, h⟩
  by_contra hbad
  obtain ⟨S, _, hno, hdiam, ach, hcap⟩ :=
    wgg P aaS hbad
  obtain ⟨G, _, amp, _, dDs, cSu, aaW, bLX, d97⟩ :=
    inH S hno hdiam ach hcap
  let L : oz 3 (ULift.{u} G.limit.carrier.carrier) := G.limit.flow.ulift
  have hpos : bTx L 0 := by
    rcases lCw P L with hpos | hS | hP | hT
    · exact hpos 0 le_rfl
    · exact (aaW hS).elim
    · exact (bLX hP).elim
    · exact (d97 hT).elim
  obtain ⟨A, hA, hAC, _, hcover⟩ := adJ L amp hpos
  by_cases hx : ULift.up G.limit.base ∈ A.core
  · exact cSu ⟨A, hA, hAC.le, hx⟩
  · exact dDs (hcover _ hx)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
open aFB.Positive
theorem pcW
    (P : a6Q.{u}) :
    ∃ atS : ℝ, 0 < atS ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ atS →
        ∃ delta C : ℝ, 0 < delta ∧ delta ≤ epsilon / 4 ∧ 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qf (Qe ℝ (Fin 3)) M]
            [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
            (K : oz 3 M),
            ¬ Qd (univ : Set M) → bTx K 0 →
            ∃ cap : nJ (K.flow.metric 0),
              cap.epsilon = epsilon ∧ cap.aan = C ∧
              cap.connection = K.flow.connection 0 ∧
              Qd (closure cap.carrier) ∧
              Qd (closure cap.carrier \ cap.core) ∧
              ∀ x : M, x ∉ cap.core →
                ∃ N : amh K 0 delta, N.center = x := by
  obtain ⟨fSz, imU, _, aMn⟩ :=
    paJ P (jKa P)
  obtain ⟨gCL, af6, cQ, hbounds⟩ :=
    pbd P
  refine ⟨gCL, af6, ?_⟩
  intro epsilon hepsilon hest
  have aZV : epsilon ≤ 1 / 200 := hest.trans cQ
  obtain ⟨a2X, hd₀, lC7, apj⟩ :=
    pbj.{u} hepsilon aZV
  let delta := min a2X fSz
  have hd : 0 < delta := lt_min hd₀ imU
  have fSH : delta ≤ a2X := min_le_left _ _
  obtain ⟨D, R, _, hD, hDR, _, cbC⟩ :=
    aMn delta hd (min_le_right _ _)
  obtain ⟨C, hC, hbound⟩ := hbounds R (by linarith)
  refine ⟨delta, C, hd, fSH.trans lC7, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp mo
  obtain ⟨S, G, _, _⟩ := cbC K amp mo
  obtain ⟨H⟩ := apj G fSH
  have B := hbound K S H amp hest
  let cap := H.dTc aZV hC B
  refine ⟨cap, rfl, rfl, rfl, H.pbp, ?_, ?_⟩
  · exact H.pbp.diff G.cl3
  · intro x hx
    exact G.im6 x (fun hi => hx (interior_subset hi).1)
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem v7B
    (P : a6Q.{u}) :
    ∃ atS : ℝ, 0 < atS ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ atS →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qf (Qe ℝ (Fin 3)) M]
            [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Qk M],
            ∀ K : oz 3 M,
              ¬ Qd (Set.univ : Set M) →
              bTx K 0 →
              ∃ T : do6 K 0 epsilon C,
                ∀ x : M, x ∈ T.cap.cap.core ∨
                  ∃ N : amh K 0 epsilon, N.center = x := by
  obtain ⟨imV, hcap, adJ⟩ :=
    aFB.Positive.lCR P
      (jKa P)
  obtain ⟨lCS, ajU, _, eSb⟩ :=
    aFB.Positive.v7C.{u}
  refine ⟨min imV lCS, lt_min hcap ajU, ?_⟩
  intro epsilon hepsilon hest
  obtain ⟨C, hC, cbC⟩ :=
    adJ epsilon hepsilon (hest.trans (min_le_left _ _))
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp mo
  obtain ⟨cap, he, hconstant, _, awx⟩ := cbC K amp mo
  obtain ⟨T, _, _, aR7⟩ :=
    eSb K cap he hconstant.le (hest.trans (min_le_right _ _)) awx
  exact ⟨T, aR7⟩
theorem v6s
    (P : aJL.{u}) :
    ∃ atS : ℝ, 0 < atS ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ atS →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qf (Qe ℝ (Fin 3)) M]
            [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Qk M],
            ∀ K : oz 3 M,
              ¬ Qd (Set.univ : Set M) →
              bTx K 0 →
              Nonempty (do6 K 0 epsilon C) := by
  obtain ⟨atS, ab8, gCM⟩ :=
    v7B P.fjP
  refine ⟨atS, ab8, ?_⟩
  intro epsilon hepsilon hest
  obtain ⟨C, hC, cbC⟩ := gCM epsilon hepsilon hest
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp mo
  obtain ⟨T, _⟩ := cbC K amp mo
  exact ⟨T⟩
theorem v7D
    (P : aXn.{u}) :
    ∃ atS : ℝ, 0 < atS ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ atS →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qf (Qe ℝ (Fin 3)) M]
            [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Qk M],
            ∀ K : oz 3 M,
              ¬ Qd (Set.univ : Set M) →
              bTx K 0 →
              cbz K epsilon C := by
  obtain ⟨imV, hcap, adJ⟩ :=
    aFB.Positive.lCR P.fjP
      (jKa P.fjP)
  obtain ⟨lCS, ajU, _, eSb⟩ :=
    aFB.Positive.paM.{u}
  refine ⟨min imV lCS, lt_min hcap ajU, ?_⟩
  intro epsilon hepsilon hest
  obtain ⟨C, hC, cbC⟩ :=
    adJ epsilon hepsilon (hest.trans (min_le_left _ _))
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp mo
  obtain ⟨cap, he, hconstant, _, awx⟩ := cbC K amp mo
  obtain ⟨A, aZD, clY, oL, hdisjoint⟩ :=
    eSb K cap he hconstant.le (hest.trans (min_le_right _ _)) awx
  exact v7E K amp mo A
    (aZD ▸ he) clY (aZD ▸ hconstant.le) oL
    (aZD ▸ hdisjoint) (aZD ▸ awx)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vpF
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) {A1 : ℝ}
    (aqb : ∀ r < A1, iG.cAR
      (fun k x => ((H.aAj T k).edist (H.aGj T k) x).toReal)
      (fun k x => (H.bCP T k).aF x) r) :
    ∀ n : ℕ, ∀ᶠ k in atTop,
      A1 - 1 / ((n : ℝ) + 1) <
        ((H.aAj T k).edist (H.aGj T k)
          (H.etG T k)).toReal := by
  intro n
  let r : ℝ := A1 - 1 / (2 * ((n : ℝ) + 1))
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hr : r < A1 := by
    dsimp [r]
    have hpos : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    linarith
  obtain ⟨K, hK⟩ := aqb r hr
  have hK' : ∀ᶠ k in atTop, ∀ y : (T k).aeb,
      ((H.aAj T k).edist (H.aGj T k) y).toReal < r →
        (H.bCP T k).aF y ≤ K := hK
  have tW : ∀ᶠ k in atTop, K <
      (H.bCP T k).aF (H.etG T k) :=
    (H.oTT T).eventually (eventually_gt_atTop K)
  filter_upwards [hK', tW] with k hk lrn
  by_contra hnot
  have hle : ((H.aAj T k).edist (H.aGj T k)
      (H.etG T k)).toReal ≤ A1 - 1 / ((n : ℝ) + 1) :=
    le_of_not_gt hnot
  have hlt : ((H.aAj T k).edist (H.aGj T k)
      (H.etG T k)).toReal < r := by
    dsimp [r]
    have kF : 1 / (2 * ((n : ℝ) + 1)) <
        1 / ((n : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt hn
      linarith
    linarith
  have hbound := hk (H.etG T k) hlt
  exact (not_lt_of_ge hbound) lrn
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option linter.style.haveILetI false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem oUb
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 →
        ∀ (K : ℝ) (l : ℕ), ∃ B : ℝ, 0 ≤ B ∧
          ∀ (k : ℕ) (x : (T k).aeb),
            (H.bCP T k).aF x ≤ K →
            (H.bCP T k).aah l x ≤ B := by
  obtain ⟨bg9, vpG, cz5, ifT⟩ :=
    jC6 P
  obtain ⟨avU, vpH, cAS, K₀, hK₀, hsource⟩ :=
    vgk P.bfE
  let l8 := min bg9 avU
  have aIk : 0 < l8 := lt_min vpG vpH
  have fgu : l8 ≤ (1 / 200 : ℝ) :=
    (min_le_right _ _).trans cAS
  refine ⟨l8, aIk, fgu, ?_⟩
  intro epsilon C A E H T hepsilon
  have vpI : epsilon ≤ bg9 :=
    hepsilon.trans (min_le_left _ _)
  have vpJ : epsilon ≤ avU :=
    hepsilon.trans (min_le_right _ _)
  have dRN : 0 < epsilon := by
    rw [← (T 0).aaX]
    exact (T 0).iG.epsilon_pos
  obtain ⟨B, hB, vpK⟩ := hsource epsilon dRN vpJ
  intro K l
  have hmax : 0 ≤ max K 1 := le_trans (by norm_num) (le_max_right K 1)
  refine ⟨(max K 1) ^ (l + 2) * B l,
    mul_nonneg (pow_nonneg hmax _) (hB l).le, ?_⟩
  intro k x hscalar
  obtain ⟨J, fOT⟩ :=
    (ifT (E (k + H.shift)) (H.segment k)
      (H.aez k) vpI (T k) x x.property)
  obtain ⟨HJ⟩ := zS.gys J
  letI : Qf (Qe ℝ (Fin 3)) (ak9 J).carrier :=
    TopologicalSpace.Opens.instChartedSpace (ak9 J)
  have vpL := vpK (E (k + H.shift)).flow
    (E (k + H.shift)).time J HJ
  have vpM :
      baF J ∈
        ((zS.aRk J HJ).metric 0).ball
          (baF J) (epsilon⁻¹ / 16) := by
    change ((zS.aRk J HJ).metric 0).edist
      (baF J) (baF J) <
      ENNReal.ofReal (epsilon⁻¹ / 16)
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr
        (div_pos (inv_pos.mpr dRN) (by norm_num))
  have hderiv :
      (HJ.rescaling.flow.connection 0).aah l
        (baF J) ≤ B l := by
    simpa only [zS.oSX] using
      vpL.2 l (baF J) vpM
  let Q : ℝ :=
    ((E (k + H.shift)).flow.connection (E (k + H.shift)).time).aF
      (E (k + H.shift)).basepoint
  have hQ : 0 < Q := by
    simpa only [uO.scalar] using H.aez k
  let D := H.bCQ k
  let a : ℝ := Q * J.scale ^ 2
  have ha : 0 < a := by
    dsimp [a]
    exact mul_pos hQ (sq_pos_of_pos J.iO)
  have aiA : a * D.aF J.center = 1 := by
    have jg : J.scale ^ 2 *
        ((E (k + H.shift)).flow.connection (E (k + H.shift)).time).aF
          J.center = 1 := by
      rw [J.bII, ← Real.rpow_mul_natCast
        J.aiy.le (-1 / 2 : ℝ) 2]
      simpa [Real.rpow_neg_one] using
        (inv_mul_cancel₀ J.aiy.ne')
    have vpN : D.aF J.center =
        ((E (k + H.shift)).flow.connection (E (k + H.shift)).time).aF
          J.center / Q := by
      simpa only [D, Q, uO.scalar] using
        H.b57 k J.center
    calc
      a * D.aF J.center =
          (Q * J.scale ^ 2) *
            (((E (k + H.shift)).flow.connection
              (E (k + H.shift)).time).aF J.center / Q) := by
        dsimp only [a]
        rw [vpN]
      _ = J.scale ^ 2 *
          ((E (k + H.shift)).flow.connection
            (E (k + H.shift)).time).aF J.center := by
        field_simp [hQ.ne']
      _ = 1 := jg
  have bIW : D.aF x.val ≤ K := by
    rw [← H.etH T k x]
    exact hscalar
  have vpO : D.aF J.center ≤ K := by
    simpa only [fOT] using bIW
  have hinv := vgO ha aiA vpO
  have vpP :
      (Real.sqrt a)⁻¹ ^ (l + 2) ≤ (max K 1) ^ (l + 2) := by
    exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg a)) hinv _
  have abK := zS.vgN
    J HJ Q hQ D l (baF J)
  change D.aah l J.center =
      (Real.sqrt (Q * J.scale ^ 2))⁻¹ ^ (l + 2) *
        (HJ.rescaling.flow.connection 0).aah l
          (baF J) at abK
  have ahv : D.aah l x.val ≤
      (max K 1) ^ (l + 2) * B l := by
    have vpQ : D.aah l J.center ≤
        (max K 1) ^ (l + 2) * B l := by
      rw [abK]
      calc
        (Real.sqrt a)⁻¹ ^ (l + 2) *
            (HJ.rescaling.flow.connection 0).aah l
              (baF J) ≤
            (max K 1) ^ (l + 2) *
              (HJ.rescaling.flow.connection 0).aah l
                (baF J) :=
          mul_le_mul_of_nonneg_right vpP
            (by
              unfold aO.aah RiemannianMetric.acp
              exact Real.sqrt_nonneg _)
        _ ≤ (max K 1) ^ (l + 2) * B l :=
          mul_le_mul_of_nonneg_left hderiv (pow_nonneg hmax _)
    simpa only [fOT] using vpQ
  simpa only [oUc
    (g := H.aBk k) (V := (T k).aeb)
    (DU := H.bCP T k) (D := D) l x] using ahv
theorem vpR
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → oVD H T := by
  obtain ⟨l8, hpos, cQ, dB5⟩ :=
    oUb P
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon K tau kB l
  obtain ⟨B, hB, hbound⟩ := dB5 H T hepsilon K l
  refine ⟨B, hB, ?_⟩
  intro k x hscalar
  apply hbound k x
  apply hscalar x
  change (H.aAj T k).edist x x < ENNReal.ofReal tau
  simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
    ENNReal.ofReal_pos.mpr kB
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
private abbrev ae3n
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) :
    ∀ k, (T k).aeb → ℝ :=
  fun k x => ((H.aAj T k).edist (H.aGj T k) x).toReal
private abbrev vp4
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) :
    ∀ k, (T k).aeb → ℝ :=
  fun k x => (H.bCP T k).aF x
def oVE
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) {A1 delta : ℝ}
    (k : ℕ) (x : H.aJJ T A1 k) : Prop :=
  ∃ i : ℤ, i ∈ (T k).chain.shape.active ∧
    (x : (T k).aeb).val
      ∈ ((T k).chain.b9 i).carrier ∧
    |(((T k).chain.b9 i).dD
        (x : (T k).aeb).val).2| ≤
      3 * ((T k).chain.b9 i).epsilon⁻¹ / 4 ∧
    delta / 48 ≤ H.baG T k i ∧
    (H.aAj T k).ball (x : (T k).aeb) (delta / 48) ⊆
      (Subtype.val : (T k).aeb → _) ⁻¹'
        ((T k).chain.b9 i).carrier ∧
    ∀ y ∈ (Subtype.val : (T k).aeb → _) ⁻¹'
        ((T k).chain.b9 i).carrier,
      |H.baG T k i ^ 2 * vp4 H T k y - 1| <
        (1 / 100 : ℝ)
theorem vl0
    {delta scale scalar : ℝ}
    (hdelta : 0 < delta) (jg : delta / 48 ≤ scale)
    (aHs : |scale ^ 2 * scalar - 1| < (1 / 100 : ℝ)) :
    scalar ≤ 2328 / delta ^ 2 := by
  have htop : scale ^ 2 * scalar < (101 / 100 : ℝ) := by
    have h := (abs_lt.mp aHs).2
    linarith
  have dlq : 0 < scale := by
    have : 0 < delta / 48 := by positivity
    exact lt_of_lt_of_le this jg
  have vp5 : delta ^ 2 / 2304 ≤ scale ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ delta / 48)
      dlq.le).mpr jg
    nlinarith only [hsq]
  have vp6 : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  by_cases hscalar : scalar ≤ 0
  · have htarget : 0 ≤ 2328 / delta ^ 2 := by positivity
    exact hscalar.trans htarget
  · have vp7 : 0 < scalar := lt_of_not_ge hscalar
    have hprod : (delta ^ 2 / 2304) * scalar ≤ scale ^ 2 * scalar :=
      mul_le_mul_of_nonneg_right vp5 vp7.le
    have cQ : (delta ^ 2 / 2304) * scalar < (101 / 100 : ℝ) :=
      hprod.trans_lt htop
    have hmul : scalar * delta ^ 2 < 2328 := by
      nlinarith only [cQ]
    have hlt : scalar < 2328 / delta ^ 2 := by
      apply (lt_div_iff₀ vp6).2
      simpa only [mul_comm] using hmul
    exact hlt.le
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 1600000 in
theorem vk8
    (H : adv E) (T : ∀ k, aqf (H.segment k))
    (A1 : ℝ) (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    [Nonempty U] (e : U → H.aJJ T A1 k)
    (he : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (S : zS (E (k + H.shift)).flow
      (E (k + H.shift)).time epsilon)
    (R : btv (C := (E (k + H.shift)).flow.slice
        (E (k + H.shift)).time)
      (U := ak9 S) (J := bfO)
      (a7Y S) (zS.bqX S))
    (w7 : ∀ x : U, (e x).val.val ∈ S.carrier)
    (tau : ℝ) (kB : 0 < tau)
    (ko : tau ≤ (E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ * S.scale ^ 2 / 4) :
    EqOn (((zS.bye S R
      ((E (k + H.shift)).flow.scalar
        ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩)
      (H.aez k) tau kB ko).metric 0).c7
        (aeT (fun _ : Unit => U) (fun _ => hU)
          (i := ()) (zS.fOH S U
            (fun x : U => (e x).val.val) w7)))
      ((H.apK T A1 k).c7
        (aeT (fun _ : Unit => U) (fun _ => hU) (i := ()) e)) U := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  let f := zS.fOH S U
    (fun x : U => (e x).val.val) w7
  have hf := zS.ifz S U hU
    (fun x : U => (e x).val.val)
    (H.jDc T A1 k U hU e he) w7
  intro z hz
  let x : U := ⟨z, hz⟩
  have hd₁ := cRn (fun _ : Unit => U) (fun _ => hU)
    (i := ()) x (hf.contMDiff x)
  have hd₂ := cRn (fun _ : Unit => U) (fun _ => hU)
    (i := ()) x (he.contMDiff x)
  ext v w
  change ((zS.bye S R _ _ tau kB ko).metric 0).inner
    (aeT (fun _ : Unit => U) (fun _ => hU) (i := ()) f x)
    (mfderiv (𝓡 3) (𝓡 3)
      (aeT (fun _ : Unit => U) (fun _ => hU) (i := ()) f) x v)
    (mfderiv (𝓡 3) (𝓡 3)
      (aeT (fun _ : Unit => U) (fun _ => hU) (i := ()) f) x w) = _
  change _ = (H.apK T A1 k).inner
    (aeT (fun _ : Unit => U) (fun _ => hU) (i := ()) e x)
    (mfderiv (𝓡 3) (𝓡 3)
      (aeT (fun _ : Unit => U) (fun _ => hU) (i := ()) e) x v)
    (mfderiv (𝓡 3) (𝓡 3)
      (aeT (fun _ : Unit => U) (fun _ => hU) (i := ()) e) x w)
  rw [a6H, a6H, hd₁, hd₂]
  exact H.vkO T A1 k U hU e he S R
    w7 tau kB ko x v w
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 1200000 in
theorem jDg
    (H : adv E) (T : ∀ k, aqf (H.segment k))
    (A1 : ℝ) (hA1 : 0 < A1) (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (_D0 : aO G.adP) (K : Set G.f9.carrier),
      IsCompact K → ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
        |(H.bCQ (phi (G.subsequence k))).aF
          (G.embedding k x).val.val| ≤ B := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 K hK
  let D (k : ℕ) : aO (H.apK T A1 (phi k)) :=
    Classical.choice (ctC (H.apK T A1 (phi k)))
  obtain ⟨B, hB, htail⟩ := G.u9n D D0 K hK
  refine ⟨B, hB, ?_⟩
  filter_upwards [htail] with k hk
  intro x hx
  rw [H.b57,
    ← H.gyL T A1 (phi (G.subsequence k)) (D (G.subsequence k))]
  exact hk x hx
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open PoincareMT.Proofs.nF.bFS
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 2400000 in
theorem vlq (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (L : d9 G.adP) (j : ℕ), L.carrier ⊆ G.exhaustion j →
      L.center = G.base → ∀ theta : ℝ, L.epsilon ≤ theta → theta < 1 / 2 →
        ∀ k ≥ j, ∃ V : cgp
          ((E (phi (G.subsequence k) + H.shift)).flow.metric
            (E (phi (G.subsequence k) + H.shift)).time) theta,
          V.center = ((T (phi (G.subsequence k))).list.node 0).2.center ∧
          V.scale = ((T (phi (G.subsequence k))).list.node 0).2.scale ∧
          V.connection = ((T (phi (G.subsequence k))).list.node 0).2.connection ∧
          V.carrier = (H.aD8 T A1 hA1 phi G k) ''
            L.region (-theta⁻¹) theta⁻¹ ∧
          V.lK = (H.aD8 T A1 hA1 phi G k) ''
            L.lK ∧
          ∀ z : e8, V.cO z =
            H.aD8 T A1 hA1 phi G k (L.cO z) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro L j ctX cIt theta lX kF k hjk
  let i := phi (G.subsequence k)
  let N := ((T i).list.node 0).2
  let e := H.aD8 T A1 hA1 phi G k
  let R := L.dbk theta lX kF
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  have hcap : R.carrier ⊆ e.symm.target := by
    change R.carrier ⊆ e.source
    rw [H.dnU]
    intro x hx
    exact hmono hjk (ctX hx.1)
  have hcenter : e R.center = N.center := by
    change e L.center = N.center
    rw [cIt, H.lp2]
    exact (T i).dnR.2.2.symm
  have hscalar : 0 < N.connection.aF (e.symm.symm R.center) := by
    change 0 < N.connection.aF (e R.center)
    rw [hcenter]
    exact N.aiy
  let V := fhb e.symm R hcap N.connection hscalar
  refine ⟨V, hcenter, ?_, rfl, rfl, rfl, fun _ => rfl⟩
  change (N.connection.aF (e R.center)) ^ (-1 / 2 : ℝ) = N.scale
  rw [hcenter]
  exact N.aye.symm
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  (H : adv E)
theorem vl8 (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (hcenter : N.center = (H.segment k).path (H.segment k).lower)
    (p : ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier) (r : ℝ) :
    (H.aBk k).ball p ((4 * max C 2)⁻¹ * r) =
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).ball p (N.scale * r) := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have aao : Real.sqrt Q * (N.scale * r) = (4 * max C 2)⁻¹ * r := by
    rw [← mul_assoc, H.fhq k N hcenter]
  have hball := M13.homothety_ball_image
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    (H.aBk k) (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
    (M13.aNS _ Q hQ) p (N.scale * r)
  rw [aao] at hball
  simpa using hball.symm
theorem vl9 (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (hepsilon : N.epsilon = epsilon)
    (hcenter : N.center = (H.segment k).path (H.segment k).lower)
    {p : ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier}
    (hp : p ∈ N.carrier)
    (ju : |(N.dD p).2| ≤ 7 * N.epsilon⁻¹ / 8) :
    Qd (closure ((H.aBk k).ball p
      ((4 * max C 2)⁻¹ * epsilon⁻¹ / 32))) ∧
      closure ((H.aBk k).ball p
        ((4 * max C 2)⁻¹ * epsilon⁻¹ / 32)) ⊆ N.carrier := by
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have xg : N.scale / 2 ≤ N.scale * Real.sqrt (1 - N.epsilon) := by
    nlinarith only [mul_le_mul_of_nonneg_left hroot N.iO.le]
  have aby : N.epsilon⁻¹ / 8 ≤ N.epsilon⁻¹ - |(N.dD p).2| := by
    linarith only [ju]
  have hbound := mul_le_mul xg aby
    (by positivity : 0 ≤ N.epsilon⁻¹ / 8)
    (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
  have z8 : N.scale * N.epsilon⁻¹ / 32 <
      (N.scale * Real.sqrt (1 - N.epsilon)) *
        (N.epsilon⁻¹ - |(N.dD p).2|) := by
    apply lt_of_lt_of_le _ hbound
    nlinarith only [mul_pos N.iO hA]
  have hball : (H.aBk k).ball p
      ((4 * max C 2)⁻¹ * epsilon⁻¹ / 32) =
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).ball p
        (N.scale * N.epsilon⁻¹ / 32) := by
    simpa only [hepsilon, mul_div_assoc] using
      H.vl8 k N hcenter p (N.epsilon⁻¹ / 32)
  rw [hball]
  exact N.vma hp z8
variable (T : ∀ k, aqf (H.segment k)) (A1 : ℝ)
theorem vmb (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (hepsilon : N.epsilon = epsilon)
    (hcenter : N.center = (H.segment k).path (H.segment k).lower)
    (jDm : N.carrier ⊆ (Subtype.val : (T k).aeb →
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier) ''
        (H.aJJ T A1 k : Set (T k).aeb))
    (x : H.aJJ T A1 k)
    (hx : (x : (T k).aeb).val ∈ N.carrier)
    (ju : |(N.dD (x : (T k).aeb).val).2| ≤
      7 * N.epsilon⁻¹ / 8) :
    x ∈ baB (H.apK T A1 k)
      ((4 * max C 2)⁻¹ * epsilon⁻¹ / 32) := by
  obtain ⟨hcompact, hclosure⟩ := H.vl9
    k N hepsilon hcenter hx ju
  have eHp := oPv
    (H.aBk k) (T k).aeb (H.aJJ T A1 k) x
    hcompact (hclosure.trans jDm)
  change IsCompact (closure ((H.apK T A1 k).ball x
    ((4 * max C 2)⁻¹ * epsilon⁻¹ / 32))) at eHp
  intro r hr
  apply eHp.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal hr.le)
theorem vmc (hA1 : 0 < A1) (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (hepsilon : N.epsilon = epsilon)
    (hcenter : N.center = (H.segment k).path (H.segment k).lower)
    (jDm : N.carrier ⊆ (Subtype.val : (T k).aeb →
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier) ''
        (H.aJJ T A1 k : Set (T k).aeb))
    (x : H.aJJ T A1 k)
    (hx : (x : (T k).aeb).val ∈ N.carrier)
    (ju : |(N.dD (x : (T k).aeb).val).2| ≤
      3 * N.epsilon⁻¹ / 4) :
    x ∈ aYY (H.apK T A1 k)
      (H.aAk T A1 hA1 k) ((4 * max C 2)⁻¹ * epsilon⁻¹ / 32) := by
  let f : H.aJJ T A1 k →
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier :=
    fun y => (y : (T k).aeb).val
  let O := N.region (-(7 * N.epsilon⁻¹ / 8)) (7 * N.epsilon⁻¹ / 8)
  let K := f ⁻¹' O
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hO : IsPreconnected O := N.dRx (by linarith) (by linarith)
  have hrange : O ⊆ range f := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := jDm hy.1
    exact ⟨⟨z, hz⟩, hzy⟩
  have hf : Topology.IsInducing f :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hK : IsPreconnected K := by
    apply hf.isPreconnected_image.mp
    change IsPreconnected (f '' (f ⁻¹' O))
    rw [image_preimage_eq_of_subset hrange]
    exact hO
  have hbase : H.aAk T A1 hA1 k ∈ K := by
    change f (H.aAk T A1 hA1 k) ∈ O
    have hb : f (H.aAk T A1 hA1 k) = N.center := hcenter.symm
    rw [hb]
    exact N.etg (by linarith only [hA]) (by positivity)
      N.aay
  have l7 : K ⊆ baB (H.apK T A1 k)
      ((4 * max C 2)⁻¹ * epsilon⁻¹ / 32) := by
    intro y hy
    exact H.vmb T A1 k N hepsilon hcenter jDm
      y hy.1 (abs_lt.mpr hy.2).le
  have hxK : x ∈ K := by
    change (x : (T k).aeb).val ∈ O
    refine ⟨hx, ?_, ?_⟩
    · linarith [(abs_le.mp ju).1]
    · linarith [(abs_le.mp ju).2]
  exact (hK.subset_connectedComponentIn hbase l7) hxK
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vkP (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1) (k : ℕ)
    (D : aO (H.apK T A1 k)) :
    D.aF (H.aAk T A1 hA1 k) = 16 * (max C 2) ^ 2 := by
  rw [H.gyL T A1 k D]
  change (E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (H.segment k).path (H.segment k).lower⟩ /
        (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ = _
  rw [(H.segment k).ctV]
  exact mul_div_cancel_right₀ _ (H.aez k).ne'
set_option maxHeartbeats 2400000 in
theorem vkQ (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ D₀ : aO G.adP,
      D₀.aF G.base = 16 * (max C 2) ^ 2 := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀
  let D (k : ℕ) : aO (H.apK T A1 (phi k)) :=
    Classical.choice (ctC (H.apK T A1 (phi k)))
  have abE := G.cRr D D₀ G.base
  have heq : (fun k => (D (G.subsequence k)).aF (G.embedding k G.base)) =
      (fun _ : ℕ => 16 * (max C 2) ^ 2) := by
    funext k
    rw [G.ay7]
    exact H.vkP T A1 hA1 (phi (G.subsequence k)) _
  rw [heq] at abE
  exact tendsto_nhds_unique abE tendsto_const_nhds
set_option maxHeartbeats 2400000 in
theorem vkR (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ D₀ : aO G.adP,
      0 < D₀.aF G.base ∧
        (D₀.aF G.base) ^ (-1 / 2 : ℝ) = (4 * max C 2)⁻¹ := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀
  rw [H.vkQ T A1 hA1 phi G D₀]
  have hC : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  refine ⟨by positivity, ?_⟩
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by positivity : 0 ≤ 16 * (max C 2) ^ 2), ← Real.sqrt_eq_rpow]
  rw [show 16 * (max C 2) ^ 2 = (4 * max C 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity : 0 ≤ 4 * max C 2)]
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 800000 in
theorem oUr
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ (A1 : ℝ) (hA1 : 0 < A1) (phi : ℕ → ℕ)
          (G : asG
            (fun k => H.apK T A1 (phi k))
            (fun k => H.aAk T A1 hA1 (phi k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          let i := fun k => phi (G.subsequence k)
          let Q := fun k => (E (i k + H.shift)).flow.scalar
            ⟨(E (i k + H.shift)).time, (E (i k + H.shift)).basepoint⟩
          ∀ (D₀ : aO G.adP) (q : G.f9.carrier),
            ∃ J : ∀ k, zS
                (E (i k + H.shift)).flow (E (i k + H.shift)).time epsilon,
              (∀ k, (J k).center = (G.embedding k q).val.val) ∧
              0 < (D₀.aF q)⁻¹ ∧
              Tendsto (fun k => Q k * (J k).scale ^ 2) atTop
                (𝓝 (D₀.aF q)⁻¹) ∧
              ∀ᶠ k in atTop,
                (D₀.aF q)⁻¹ / 2 ≤ Q k * (J k).scale ^ 2 ∧
                  Q k * (J k).scale ^ 2 ≤ 2 * (D₀.aF q)⁻¹ := by
  classical
  obtain ⟨b1j, aF8, aY0, aHH⟩ :=
    jC6 P
  obtain ⟨aLY, aja, _hRsmall, jG⟩ :=
    oT3.{u}
  refine ⟨min b1j aLY, lt_min aF8 aja,
    (min_le_left _ _).trans aY0, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 phi G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let i := fun k => phi (G.subsequence k)
  let Q := fun k => (E (i k + H.shift)).flow.scalar
    ⟨(E (i k + H.shift)).time, (E (i k + H.shift)).basepoint⟩
  dsimp only
  intro D₀ q
  have b1r : epsilon ≤ b1j := hepsilon.trans (min_le_left _ _)
  have dQm : epsilon ≤ aLY := hepsilon.trans (min_le_right _ _)
  have hZ8 : epsilon < 1 / 2 := (b1r.trans aY0).trans_lt (by norm_num)
  have ach (k : ℕ) : ∃ J : zS
      (E (i k + H.shift)).flow (E (i k + H.shift)).time epsilon,
      J.center = (G.embedding k q).val.val :=
    aHH (E (i k + H.shift)) (H.segment (i k)) (H.aez (i k))
      b1r (T (i k)) (G.embedding k q).val.val (G.embedding k q).val.property
  choose J hcenter using ach
  let D (k : ℕ) : aO (H.apK T A1 k) :=
    Classical.choice (ctC (H.apK T A1 k))
  have hR := G.cRr (fun k => D (phi k)) D₀ q
  have mo : 0 < D₀.aF q := by
    have hC : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact lt_of_lt_of_le (by positivity)
      (jG H T dQm A1 hA1 phi G D₀ q)
  have yQ : 0 < (D₀.aF q)⁻¹ := inv_pos.mpr mo
  have jg (k : ℕ) : Q k * (J k).scale ^ 2 =
      ((D (i k)).aF (G.embedding k q))⁻¹ :=
    H.vl4 T A1 (i k)
      (D (i k)) (G.embedding k q) (J k) (hcenter k) hZ8
  have hconv : Tendsto (fun k => Q k * (J k).scale ^ 2) atTop
      (𝓝 (D₀.aF q)⁻¹) := by
    simp_rw [jg]
    exact hR.inv₀ mo.ne'
  refine ⟨J, hcenter, yQ, hconv, ?_⟩
  have iJ := hconv.eventually (Ioo_mem_nhds (half_lt_self yQ)
    (by linarith : (D₀.aF q)⁻¹ < 2 * (D₀.aF q)⁻¹))
  filter_upwards [iJ] with k hk
  exact ⟨hk.1.le, hk.2.le⟩
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  (H : adv E)
  (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
  (phi : ℕ → ℕ)
  (G : asG
    (fun k => H.apK T A1 (phi k))
    (fun k => H.aAk T A1 hA1 (phi k))) (k : ℕ)
set_option maxHeartbeats 2400000 in
theorem vk1 :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (y : EuclideanSpace ℝ (Fin 3)),
      y ∈ (extChartAt (𝓡 3) q).target →
      (extChartAt (𝓡 3) q).symm y ∈ G.exhaustion k →
      (H.aBk (phi (G.subsequence k))).c7
          (H.aD8 T A1 hA1 phi G k ∘
            (extChartAt (𝓡 3) q).symm) y =
        (H.apK T A1 (phi (G.subsequence k))).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) y := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q y hy agz
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hy)
  have he := (G.aRj k ⟨(extChartAt (𝓡 3) q).symm y, agz⟩).contMDiffAt
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3)
      (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) y :=
    (he.comp y hc).mdifferentiableAt (by simp)
  symm
  convert H.vk2 T A1 (phi (G.subsequence k))
    (f := G.embedding k ∘ (extChartAt (𝓡 3) q).symm) (x := y) hf using 1
  ext v w
  rfl
theorem oUa :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (y : EuclideanSpace ℝ (Fin 3)),
      y ∈ (extChartAt (𝓡 3) q).target →
      (extChartAt (𝓡 3) q).symm y ∈ G.exhaustion k →
      (H.aBk (phi (G.subsequence k))).c7
          (H.aD8 T A1 hA1 phi G k ∘
            (extChartAt (𝓡 3) q).symm) =ᶠ[𝓝 y]
        (H.apK T A1 (phi (G.subsequence k))).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q y hy agz
  let c := extChartAt (𝓡 3) q
  have hU : IsOpen (c.target ∩ c.symm ⁻¹' G.exhaustion k) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 k)
  filter_upwards [hU.mem_nhds ⟨hy, agz⟩] with z hz
  exact H.vk1 T A1 hA1 phi G k q z hz.1 hz.2
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.aqf
variable {epsilon C A D0 D : ℝ}
  {E : amR.{u} epsilon C A D0 D}
  {S : a70 E}
theorem lpC (T : aqf S)
    (cQ : epsilon ≤ (1 / 10000 : ℝ)) (f : aZ → ℝ)
    (hf : Ql f) (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    (N : d9 (E.flow.metric E.time)) (oQ : N.epsilon = epsilon)
    (jg : N.scale ≤ (101 / 100 : ℝ) * (T.list.node 0).2.scale)
    {p : (E.flow.slice E.time).carrier} (hp : p ∈ N.lK)
    (hpT : p ∈ (T.aeb : Set _))
    (kH : p ∉ (T.list.node 0).2.avK f)
    (yP : Disjoint N.carrier
      (closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)))
    {x : (E.flow.slice E.time).carrier} (hx : x ∈ N.carrier)
    (ju : |(N.dD x).2| ≤ 3 * epsilon⁻¹ / 4) :
    ∃ gamma : ℝ → (E.flow.slice E.time).carrier,
      gamma 0 = p ∧ gamma 1 = x ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc (0 : ℝ) 1) ∧
      MapsTo gamma (Icc (0 : ℝ) 1) N.carrier ∧
      MapsTo gamma (Icc (0 : ℝ) 1) (T.aeb : Set _) ∧
      (E.flow.metric E.time).pathELength gamma 0 1 <
        ENNReal.ofReal ((151 / 200 : ℝ) * N.scale * epsilon⁻¹) := by
  have aYS : 0 < epsilon := oQ ▸ N.epsilon_pos
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr aYS
  obtain ⟨gamma, h0, h1, kN, hN, uj⟩ := N.vjS
    (by rwa [oQ]) hp hx (by rwa [oQ])
  rw [oQ] at uj
  have hroot : (99 / 100 : ℝ) ≤ Real.sqrt (1 - epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - epsilon)]
  have cmb := (T.list.node 0).2.iO
  have j4 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left jg (by norm_num : (0 : ℝ) ≤ 151 / 200)) hA.le
  have jG := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot cmb.le)
    (by positivity : 0 ≤ 27 * epsilon⁻¹ / 32)
  have o8 : (151 / 200 : ℝ) * N.scale * epsilon⁻¹ <
      ((T.list.node 0).2.scale * Real.sqrt (1 - epsilon)) * (27 * epsilon⁻¹ / 32) := by
    nlinarith only [j4, jG, mul_pos cmb hA]
  have hT := T.vjT (by linarith) f hf hbound
    kN (by rwa [h0]) (by rwa [h0])
    (fun t ht => Set.disjoint_left.mp yP (hN ht))
    (uj.trans_le (ENNReal.ofReal_le_ofReal o8.le))
  exact ⟨gamma, h0, h1, kN, hN, hT, uj⟩
theorem vjU (T : aqf S)
    (cQ : epsilon ≤ (1 / 10000 : ℝ)) (f : aZ → ℝ)
    (hf : Ql f) (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    (N : d9 (E.flow.metric E.time)) (oQ : N.epsilon = epsilon)
    (jg : N.scale ≤ (101 / 100 : ℝ) * (T.list.node 0).2.scale)
    (hcenter : N.center ∈ (T.aeb : Set _))
    (kH : N.center ∉ (T.list.node 0).2.avK f)
    (yP : Disjoint N.carrier
      (closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)))
    {x : (E.flow.slice E.time).carrier} (hx : x ∈ N.carrier)
    (ju : |(N.dD x).2| ≤ 3 * epsilon⁻¹ / 4) :
    ∃ gamma : ℝ → (E.flow.slice E.time).carrier,
      gamma 0 = N.center ∧ gamma 1 = x ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc (0 : ℝ) 1) ∧
      MapsTo gamma (Icc (0 : ℝ) 1) N.carrier ∧
      MapsTo gamma (Icc (0 : ℝ) 1) (T.aeb : Set _) ∧
      (E.flow.metric E.time).pathELength gamma 0 1 <
        ENNReal.ofReal ((151 / 200 : ℝ) * N.scale * epsilon⁻¹) :=
  T.lpC cQ f hf hbound N oQ jg
    N.aay hcenter kH yP hx ju
theorem oTR (T : aqf S)
    (cQ : epsilon ≤ (1 / 10000 : ℝ)) (f : aZ → ℝ)
    (hf : Ql f) (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    (N : d9 (E.flow.metric E.time)) (oQ : N.epsilon = epsilon)
    (jg : N.scale ≤ (101 / 100 : ℝ) * (T.list.node 0).2.scale)
    (hcenter : N.center ∈ (T.aeb : Set _))
    (kH : N.center ∉ (T.list.node 0).2.avK f)
    (yP : Disjoint N.carrier
      (closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier))) :
    N.cO '' (univ ×ˢ Icc (-(3 * epsilon⁻¹ / 4)) (3 * epsilon⁻¹ / 4)) ⊆
      (T.aeb : Set _) := by
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr (oQ ▸ N.epsilon_pos)
  rintro _ ⟨z, hz, rfl⟩
  have aVF : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [oQ]
    constructor <;> linarith [hz.2.1, hz.2.2]
  have ju : |(N.dD (N.cO z)).2| ≤
      3 * epsilon⁻¹ / 4 := by
    rw [N.b1l z aVF]
    exact abs_le.mpr hz.2
  obtain ⟨gamma, _, h1, _, _, hT, _⟩ := T.vjU
    cQ f hf hbound N oQ jg hcenter kH yP
    (N.btu z aVF) ju
  simpa only [h1] using hT (right_mem_Icc.mpr zero_le_one)
end PoincareMT.nF.aqf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 3200000 in
theorem voG
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (aBE : ℝ) (dRC : 0 < aBE)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T aBE (phi k))
      (fun k => H.aAk T aBE dRC (phi k))) (k : ℕ) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    let i := phi (G.subsequence k)
    let e := H.aD8 T aBE dRC phi G k
    ∀ x ∈ G.exhaustion k, ∀ v w : TangentSpace (𝓡 3) x,
      (H.apK T aBE i).inner (G.embedding k x)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x w) =
      (E (i + H.shift)).flow.scalar
          ⟨(E (i + H.shift)).time, (E (i + H.shift)).basepoint⟩ *
        ((E (i + H.shift)).flow.metric (E (i + H.shift)).time).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro i e x hx v w
  let i₁ : H.aJJ T aBE i → (T i).aeb := Subtype.val
  let i₂ : (T i).aeb →
      ((E (i + H.shift)).flow.slice (E (i + H.shift)).time).carrier := Subtype.val
  have h₁ := c0U (H.aJJ T aBE i)
  have h₂ := c0U (T i).aeb
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) (G.embedding k) x :=
    (G.fgD k).mdifferentiableAt (by simp) hx
  have he : (e : G.f9.carrier →
      ((E (i + H.shift)).flow.slice (E (i + H.shift)).time).carrier) =
        i₂ ∘ (i₁ ∘ G.embedding k) := by
    funext y
    exact H.lqh T aBE dRC phi G k y
  have hderiv (z : TangentSpace (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) e x z =
        mfderiv (𝓡 3) (𝓡 3) i₂ (i₁ (G.embedding k x))
          (mfderiv (𝓡 3) (𝓡 3) i₁ (G.embedding k x)
            (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x z)) := by
    have fO := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
      (f := G.embedding k) (g := i₁) x
      ((h₁ (G.embedding k x)).mdifferentiableAt (by simp)) hf z
    have kJ := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
      (f := i₁ ∘ G.embedding k) (g := i₂) x
      ((h₂ (i₁ (G.embedding k x))).mdifferentiableAt (by simp))
      (((h₁ (G.embedding k x)).mdifferentiableAt (by simp)).comp x hf) z
    have heD : mfderiv (𝓡 3) (𝓡 3) e x z =
        mfderiv (𝓡 3) (𝓡 3) (i₂ ∘ (i₁ ∘ G.embedding k)) x z :=
      congrArg (fun f : G.f9.carrier →
          ((E (i + H.shift)).flow.slice (E (i + H.shift)).time).carrier =>
        mfderiv (𝓡 3) (𝓡 3) f x z) he
    exact heD.trans (kJ.trans (congrArg
      (mfderiv (𝓡 3) (𝓡 3) i₂ (i₁ (G.embedding k x))) fO))
  let Q := (E (i + H.shift)).flow.scalar
    ⟨(E (i + H.shift)).time, (E (i + H.shift)).basepoint⟩
  let g₀ := (E (i + H.shift)).flow.metric (E (i + H.shift)).time
  let push (z : TangentSpace (𝓡 3) x) :=
    mfderiv (𝓡 3) (𝓡 3) i₂ (i₁ (G.embedding k x))
      (mfderiv (𝓡 3) (𝓡 3) i₁ (G.embedding k x)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x z))
  have d7 : (H.apK T aBE i).inner (G.embedding k x)
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v)
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x w) =
      Q * g₀.inner (i₂ (i₁ (G.embedding k x))) (push v) (push w) := by
    rfl
  have hpoint : i₂ (i₁ (G.embedding k x)) = e x := (congrFun he x).symm
  have hpair : g₀.inner (i₂ (i₁ (G.embedding k x))) (push v) (push w) =
      g₀.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
        (mfderiv (𝓡 3) (𝓡 3) e x w) :=
    (congrArg (fun p :
        ((E (i + H.shift)).flow.slice (E (i + H.shift)).time).carrier =>
      g₀.inner p (push v) (push w)) hpoint).trans
        (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => g₀.inner (e x) a b)
          (hderiv v).symm (hderiv w).symm)
  exact d7.trans (congrArg (fun r : ℝ => Q * r) hpair)
set_option maxHeartbeats 3200000 in
theorem vnj
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (aBE : ℝ) (dRC : 0 < aBE)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T aBE (phi k))
      (fun k => H.aAk T aBE dRC (phi k))) (k : ℕ) (delta : ℝ) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    let i := phi (G.subsequence k)
    let e := H.aD8 T aBE dRC phi G k
    let Q := (E (i + H.shift)).flow.scalar
      ⟨(E (i + H.shift)).time, (E (i + H.shift)).basepoint⟩
    ∀ K : Set G.f9.carrier, K ⊆ G.exhaustion k →
    (∀ x ∈ K, ∀ v : TangentSpace (𝓡 3) x,
      (1 + delta)⁻¹ * G.adP.inner x v v ≤
        (H.apK T aBE i).inner (G.embedding k x)
          (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v)
          (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v) ∧
      (H.apK T aBE i).inner (G.embedding k x)
          (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v)
          (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v) ≤
        (1 + delta) * G.adP.inner x v v) →
    ∀ x ∈ K, ∀ v : TangentSpace (𝓡 3) x,
      (1 + delta)⁻¹ * G.adP.inner x v v ≤
        Q * ((E (i + H.shift)).flow.metric (E (i + H.shift)).time).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v) ∧
      Q * ((E (i + H.shift)).flow.metric (E (i + H.shift)).time).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
        (1 + delta) * G.adP.inner x v v := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro i e Q K hK bkK x hx v
  have hh := bkK x hx v
  rw [H.voG T aBE dRC phi G k x (hK hx) v v] at hh
  exact hh
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
theorem vlE :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D0 D : ℝ}
        {E : amR.{u} epsilon C A D0 D}
        {S : a70 E} (T : aqf S),
        epsilon ≤ oB → ∀ (f : aZ → ℝ),
          ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
          (∀ q, |f q| < epsilon⁻¹ / 32) →
          ∀ (N : d9 (E.flow.metric E.time)), N.epsilon = epsilon →
            ∀ (hcenter : N.center ∈ (T.aeb : Set _)),
              N.center ∉ (T.list.node 0).2.avK f →
              Disjoint N.carrier
                (closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)) →
              Disjoint (range (fun q => (T.list.node 0).2.cO (q, f q)))
                N.lK →
              ∀ (i : ℕ), i < T.list.nodes.length →
                Disjoint (T.list.node (i : ℤ)).2.carrier (T.list.node 0).2.carrier →
                Disjoint (T.list.node (i : ℤ)).2.carrier N.carrier →
                ∀ (b p : T.aeb),
                  b.val ∈ range (fun q => (T.list.node 0).2.cO (q, f q)) →
                  p.val ∈ (T.list.node (i : ℤ)).2.carrier →
                  ∀ (K : Set T.aeb), IsPreconnected K → b ∈ K →
                    (⟨N.center, hcenter⟩ : T.aeb) ∈ K →
                    Disjoint (T.list.node (i : ℤ)).2.carrier
                      ((Subtype.val : T.aeb → _) '' K) →
                    (∀ y ∈ N.lK, y ∉ (T.list.node 0).2.avK f) ∧
                    ∃ height : T.aeb → ℝ, Ql height ∧
                      (∀ y : T.aeb, height y = 0 ↔ y.val ∈ N.lK) ∧
                      height b < 0 ∧ 0 < height p := by
  obtain ⟨oB, hpos, cQ, dRI⟩ :=
    voY.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A D0 D E S T hepsilon f hf hbound N oQ hcenter kH
    yP hSC i hi hP0 hPN b p hb hp K hK hbK hqK hPK
  let P := (T.list.node (i : ℤ)).2
  let S0 := range (fun q => (T.list.node 0).2.cO (q, f q))
  let F := (T.list.node 0).2.avK f
  have aaD : (i : ℤ) ∈ T.list.active := by
    change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    omega
  have hPT : P.carrier ⊆ (T.aeb : Set _) := by
    intro x hx
    rw [T.etD]
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩
  have hS : at2 (T.aeb : Set _) S0
      T.iG.cylinder.asu := T.oUM f hf hbound
  have hC := dRI T hepsilon f hbound N oQ hcenter kH yP
  have hCU : N.lK ⊆ (T.aeb : Set _) := by
    obtain ⟨I, _, hI, hzero, _⟩ := hC
    rw [← hzero]
    exact (hI 0 (left_mem_Icc.mpr zero_le_one)).2
  have hH : at2 (T.aeb : Set _) P.lK
      T.iG.cylinder.asu := by
    change at2 T.iG.carrier
      (T.list.node (i : ℤ)).2.lK T.iG.cylinder.asu
    have hiT : (i : ℤ) ∈ T.iG.chain.shape.active := by
      rw [T.ePY.1]
      exact aaD
    have hh := T.iG.bTb (i : ℤ) hiT
    simpa only [T.ePY.2] using hh
  obtain ⟨hF, _, xO⟩ := T.gyI f hf.continuous hbound
  have d8E : ∀ x ∈ F,
      connectedComponentIn ((T.aeb : Set _) \ S0) x = F := xO
  have hFU : F ⊆ (T.aeb : Set _) \ S0 := by
    intro x hx
    have hh : connectedComponentIn ((T.aeb : Set _) \ S0) x ⊆
        (T.aeb : Set _) \ S0 := connectedComponentIn_subset _ _
    rw [d8E x hx] at hh
    exact hh hx
  have aBf : N.lK ⊆ (T.aeb : Set _) \ S0 := by
    intro y hy
    exact ⟨hCU hy, fun hyS => Set.disjoint_left.mp hSC hyS hy⟩
  have lp0 : ∀ y ∈ N.lK, y ∉ F := by
    intro y hy hyF
    have hh := N.e9t.isPreconnected.subset_connectedComponentIn
      hy aBf
    rw [d8E y hyF] at hh
    exact kH (hh N.aay)
  have bfj : (T.list.node 0).2.epsilon = epsilon := by
    have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
    apply T.list.cgy
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr (oQ ▸ N.epsilon_pos)
  have hS0 : S0 ⊆ (T.list.node 0).2.carrier := by
    rintro _ ⟨z, rfl⟩
    apply (T.list.node 0).2.btu
    rw [bfj]
    have hh := abs_lt.mp (hbound z)
    constructor <;> linarith [hh.1, hh.2]
  have hCH : Disjoint N.lK P.lK := by
    apply Set.disjoint_left.mpr
    intro y hyN hyP
    exact Set.disjoint_left.mp hPN (P.abQ hyP)
      (N.abQ hyN)
  have eP8 : ∀ y ∈ P.lK, y ∉ S0 ∧ y ∉ F := by
    intro y hy
    have hnot : y ∉ (T.list.node 0).2.carrier :=
      fun hy0 => Set.disjoint_left.mp hP0 (P.abQ hy) hy0
    exact ⟨fun hyS => hnot (hS0 hyS), fun hyF => hnot hyF.1⟩
  have eP9 : P.carrier ⊆ range (Subtype.val : T.aeb → _) := by
    intro y hy
    exact ⟨⟨y, hPT hy⟩, rfl⟩
  have voZ : IsPreconnected {y : T.aeb | y.val ∈ P.carrier} :=
    P.aNT.isPreconnected.preimage_of_isOpenMap Subtype.val_injective
      T.aeb.isOpen.isOpenMap_subtype_val eP9
  let q : T.aeb := ⟨N.center, hcenter⟩
  let z : T.aeb :=
    ⟨P.center, hPT (P.abQ P.aay)⟩
  refine ⟨lp0, ?_⟩
  exact T.iG.cylinder.vo0 hS hC hH hF hFU d8E
    hSC hCH eP8 (b := b) (q := q) (z := z) (p := p)
    hb N.aay kH P.aay
    hK hbK hqK
    (fun y hy hyP => Set.disjoint_left.mp hPK (P.abQ hyP)
      ⟨y, hy, rfl⟩)
    voZ (P.abQ P.aay) hp
    (fun y hy hyN => Set.disjoint_left.mp hPN hy (N.abQ hyN))
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open iG PoincareMT.Proofs.nF.bvM
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  (H : adv E)
theorem vl2 (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    {a : ℝ} (hfloor : a ≤ (E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ * N.scale ^ 2)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : Qe ℝ (Fin 3)) :
    (a * (1 - N.epsilon)) * ‖v‖ ^ 2 ≤
      (H.aBk k).c7 (aqY N q s) 0 v v := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have hnonneg : 0 ≤ (1 - N.epsilon) * ‖v‖ ^ 2 :=
    mul_nonneg (by linarith [N.aiJ]) (sq_nonneg _)
  change _ ≤ RiemannianMetric.c7 (M13.ado _ Q hQ)
    (aqY N q s) 0 v v
  rw [ifj]
  change _ ≤ (Q * N.scale ^ 2) * bmL N q s 0 v v
  calc
    _ = a * ((1 - N.epsilon) * ‖v‖ ^ 2) := by ring
    _ ≤ (Q * N.scale ^ 2) * ((1 - N.epsilon) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hfloor hnonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (jCC N q hs v).1
      (mul_nonneg hQ.le (sq_nonneg _))
theorem vl1
    {ι : Type*} (k : ι → ℕ)
    (N : ∀ i, d9
      ((E (k i + H.shift)).flow.metric (E (k i + H.shift)).time))
    (oQ : ∀ i, (N i).epsilon = epsilon) (aYS : 0 < epsilon)
    (hZ9 : epsilon ≤ 1) {B : ℝ}
    (j4 : ∀ i, (E (k i + H.shift)).flow.scalar
      ⟨(E (k i + H.shift)).time, (E (k i + H.shift)).basepoint⟩ * (N i).scale ^ 2 ≤ B)
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (m : ℕ) (hm : m ≤ ⌊epsilon⁻¹⌋₊) :
    akd m
      (fun i => (H.aBk (k i)).c7
        (aqY (N i) (q i) (s i))) (fun _ => 0) := by
  have hj := gym
    N aYS hZ9 oQ m hm q s hs
  have hc (i : ι) : ContDiffAt ℝ ∞ (bmL (N i) (q i) (s i)) 0 := by
    apply (eti (N i) (q i) (s i)).contDiffAt
    apply (bTf (N i) (q i) (s i)).mem_nhds
    apply cgq
    simpa only [oQ i] using hs i
  let c := fun i => (E (k i + H.shift)).flow.scalar
    ⟨(E (k i + H.shift)).time, (E (k i + H.shift)).basepoint⟩ * (N i).scale ^ 2
  have hcb (i : ι) : ‖c i‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (H.aez (k i))
      (sq_pos_of_pos (N i).iO))]
    exact j4 i
  apply (hj.oRO hc c hcb).congr_germ
  intro i
  filter_upwards [] with x
  exact (ifj (N i) _
    (H.aez (k i)) (q i) (s i) x).symm
end PoincareMT.nF.adv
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
private local instance afei : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afej : Qf
    (Qe ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afek : Qi (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
variable
  (hbad : ∀ k, ¬ ajR (F k) (zG k)
    ((history k).history.forward (zG k) (ajo k) (ajD k))
    (F k).parameters.epsilon (F k).parameters.C)
  (b6Z :
    let seq := aDa F W history zG ajo
      ajD al4 alf
    ∀ j : ℕ, ∀ᶠ k in atTop,
    ∀ (C : l5.{u}) {cu8 : Set C.carrier}, IsOpen cu8 →
    ∀ {a : ℝ} (ha : a ∈ Ico (-((j : ℝ) + 1)) 0),
    ∀ E0 : rJ (F (G.subsequence k)) C (zG (G.subsequence k))
        (seq.scale (G.subsequence k)) (Icc a 0) cu8,
      (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ cu8,
        ((F (G.subsequence k)).connection
          (zG (G.subsequence k) + s / seq.scale (G.subsequence k))).aF
            (E0.forward s hs x) ≤ ((j : ℝ) + 1) * seq.scale (G.subsequence k)) →
      let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
      let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
      let a9j := zG (G.subsequence k) + a / seq.scale (G.subsequence k)
      ∀ (aAm : a9j ∈ (F (G.subsequence k)).lG),
      ∀ [Nonempty ((F (G.subsequence k)).slice a9j).carrier],
      ∀ (i : Fin ((F (G.subsequence k)).event a9j aAm).w6) (contact : C.carrier),
        contact ∈ cu8 →
        E0.forward a bottom contact ∈
          (((F (G.subsequence k)).event a9j aAm).caps i).carrier →
        (∀ x ∈ cu8, ((F (G.subsequence k)).metric a9j).edist
          (E0.forward a bottom contact) (E0.forward a bottom x) ≤
            ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (seq.scale (G.subsequence k)))) →
        ∀ y ∈ cu8,
          ((F (G.subsequence k)).connection
            (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))).aF
              (E0.forward 0 zero y) = seq.scale (G.subsequence k) →
          ajR (F (G.subsequence k))
            (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))
            (E0.forward 0 zero y) (F (G.subsequence k)).parameters.epsilon
            (F (G.subsequence k)).parameters.C)
include hbad b6Z in
theorem xya
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (controls : ddw V H)
    (p : ℕ → afC S.constants) (O : ∀ k, adG (F k))
    (hfinite : H ≠ ⊤)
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
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants) :
    ∃ rho : ℕ → ℕ, ∃ jD : StrictMono rho,
      ∃ T : ℝ, 0 < T ∧ H.toReal < T ∧
        cu5 (bJA V rho jD) T := by
  obtain ⟨sigma, oO, _gE, _DE, _hcomplete, _hoperator, dqF, fXH,
    _hn, psi, _hpsiSource, _htimes, cb1, _hBglobal, _hbound, hL, ahJ⟩ :=
    xyc F W history zG ajo
      ajD al4 alf G hbad b6Z P S B p O controls.cSP hfinite
      awR aPY bli hBase awX nO aCi auz aGp
  obtain ⟨T, hT, abo, rho, jD, _hrho, abC⟩ :=
    xyd F W history zG ajo ajD
      al4 alf G sigma dqF P S B controls hfinite oO fXH p O
      awR aPY (fun k => (bli k).2) hBase awX nO aCi
      auz aGp hbad psi (2 * max 1 (3 * cb1)) hL ahJ
      (fun j => (oO.comp fXH).tendsto_atTop.eventually (b6Z j))
  exact ⟨rho, jD, T, hT, abo, abC⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qf (Qe ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem ycV (Q : arM H)
    (K : aRs Q.extension) (e : av6 K)
    (Y : aKh (Q.extension.extended.metric T))
    {X : Set (Q.extension.extended.slice T).carrier}
    (hX : IsClosed X) (cW : Qd (frontier X)) (hXY : X ⊆ Y.carrier)
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X)
    (N : d9 (Q.extension.extended.metric T))
    (hepsilon : N.epsilon ≤ 1 / 200) (hNU : N.carrier ⊆ Y.iG.carrier) :
    ∃ (P : ae2 Y.iG.carrier) (side : Bool),
      P.asu = N.lK ∧ IsClosed (P.aN3 side (1 / 2)) ∧
      ∃ k : ℕ, Subtype.val '' e.tail k ⊆ P.aN3 side (1 / 2) := by
  have kZ : ∀ D : Set ℝ, Qd D →
      Qd ((Q.extension.extended.connection T).aF ⁻¹' D) := by
    simpa only [Q.bcI] using Q.fYN
  let Z := X \ Y.cap.carrier
  have b4N : IsClosed Z := hX.inter Y.cap.rO.isClosed_compl
  have iAE : Z ⊆ Y.iG.carrier := by
    intro x hx
    have hy := hXY hx.1
    rw [Y.aCZ_union] at hy
    exact hy.resolve_left hx.2
  have ycW : Qd (frontier Y.cap.carrier) :=
    (Y.cap.fZb (Q.extension.extended.connection T)
      kZ).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have cAi : Qd (frontier Z) := by
    apply (cW.union ycW).of_isClosed_subset isClosed_frontier
    intro x hx
    rcases frontier_inter_subset X Y.cap.carrierᶜ hx with hx | hx
    · exact Or.inl hx.1
    · exact Or.inr (by simpa only [frontier_compl] using hx.2)
  obtain ⟨m, hm⟩ := e.jWp kZ Y.cap
  let iG : auu (Q.extension.extended.metric T) Z :=
    { Y.iG with aCA := iAE }
  have dVi : Subtype.val '' e.tail (max n m) ⊆ Z := by
    intro x hx
    exact ⟨htail (image_mono (e.nested (le_max_left n m)) hx),
      fun hcap => disjoint_left.mp (hm (max n m) (le_max_right n m)) hx hcap⟩
  exact e.ycG iG b4N cAi
    (max n m) dVi N hepsilon hNU
theorem ycO (Q : arM H)
    (K : aRs Q.extension) (e : av6 K)
    (Y : aKh (Q.extension.extended.metric T))
    {X : Set (Q.extension.extended.slice T).carrier}
    (hX : IsClosed X) (cW : Qd (frontier X)) (hXY : X ⊆ Y.carrier)
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X)
    (N : d9 (Q.extension.extended.metric T))
    (hepsilon : N.epsilon ≤ 1 / 200) (hNU : N.carrier ⊆ Y.iG.carrier)
    (q : ℝ) (hq : 0 < q)
    (iAD : ∀ x ∈ N.lK, Q.arD x < 2 * q)
    (nW : ∃ x ∈ K.component, Q.arD x ≤ q) :
    ∃ (k : ℕ) (Z : Set (Q.extension.extended.slice T).carrier),
      IsClosed Z ∧ IsConnected Z ∧ Z ⊆ K.component ∧
      Subtype.val '' e.tail k ⊆ Z ∧ ¬ Qd Z ∧
      (∀ x ∈ Z, 4 * q ≤ Q.arD x) ∧
      (∃ x ∈ Z, Q.arD x = 4 * q) ∧ Qd (frontier Z) ∧
      (∀ x ∈ frontier Z, Q.arD x = 4 * q) ∧ Z ⊆ Y.iG.carrier := by
  obtain ⟨P, side, hP, hclosed, m, hm⟩ :=
    Q.ycV K e Y hX cW hXY n htail
      N hepsilon hNU
  have kF : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have fq : ∀ x ∈ frontier (P.aN3 side (1 / 2)),
      Q.arD x < 2 * q := by
    intro x hx
    apply iAD x
    rw [← hP]
    exact P.ycE Y.iG.rO side kF hclosed hx
  have bRW : ∃ x ∈ K.component, Q.arD x ≤ 4 * q := by
    obtain ⟨x, hx, h⟩ := nW
    exact ⟨x, hx, h.trans (by linarith)⟩
  obtain ⟨k, Z, b4N, eyj, hZK, dVi, ycX, eyf,
    ycY, cAi, ycZ⟩ := Q.pWl K e (4 * q) bRW
  have hdis : Disjoint Z (frontier (P.aN3 side (1 / 2))) := by
    apply disjoint_left.mpr
    intro x hx ag8
    have h1 := eyf x hx
    have h2 := fq x ag8
    linarith
  have yc0 : Z ⊆ interior (P.aN3 side (1 / 2)) := by
    apply Poincare.Topology.beV
      eyj.isPreconnected hdis
    obtain ⟨x, hx⟩ := (e.ec2 (max k m)).nonempty
    have hxZ := dVi (image_mono (e.nested (le_max_left k m)) hx)
    have hxS := hm (image_mono (e.nested (le_max_right k m)) hx)
    refine ⟨x, hxZ, ?_⟩
    by_contra hout
    exact disjoint_left.mp hdis hxZ ⟨subset_closure hxS, hout⟩
  refine ⟨k, Z, b4N, eyj, hZK, dVi, ycX, eyf,
    ycY, cAi, ycZ, ?_⟩
  intro x hx
  exact ((P.bDv side kF).mp (interior_subset (yc0 hx))).1
end PoincareMT.arM
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qf (Qe ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem l7C (Q : arM H)
    (A : aKf.{u}) (hA : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (X : Set (Q.extension.extended.slice T).carrier)
    (iG : auu (Q.extension.extended.metric T) X)
    (rho : ℝ) (jD : 0 < rho) (eyg : rho < H.r₀)
    (hconstant : 2 ≤ H.constant) (hclosed : IsClosed X)
    (xO : X ⊆ K.component)
    (cW : ∀ x ∈ frontier X, Q.arD x = rho⁻¹ ^ 2)
    (k : ℕ) (htail : Subtype.val '' e.tail k ⊆ X)
    (nW : ∃ x ∈ K.component, Q.arD x ≤ rho⁻¹ ^ 2) :
    ∃ horn : apt Q.extension (anJ * H.epsilon),
      horn.carrier ⊆ K.component ∧
      (∃ n : ℕ, Subtype.val '' e.tail n ⊆ horn.carrier) ∧
      Disjoint horn.carrier {x | Q.arD x ≤ rho⁻¹ ^ 2} ∧
      (∀ x ∈ horn.aa4, Q.arD x < 8 * H.constant * rho⁻¹ ^ 2) ∧
      cJ9 horn (rho / (2 * H.constant)) := by
  have hqpos : 0 < rho⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr jD)
  have hq : H.r₀⁻¹ ^ 2 < rho⁻¹ ^ 2 := by
    have hinv := (inv_lt_inv₀ H.cnQ jD).mpr eyg
    nlinarith [inv_pos.mpr H.cnQ, inv_pos.mpr jD]
  have hC : 1 ≤ H.constant := by linarith
  have oW : rho⁻¹ ^ 2 < 4 * H.constant * rho⁻¹ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hC hqpos.le]
  have bRW : ∃ x ∈ K.component,
      Q.arD x < 4 * H.constant * rho⁻¹ ^ 2 := by
    obtain ⟨x, hx, nW⟩ := nW
    exact ⟨x, hx, nW.trans_lt oW⟩
  obtain ⟨n, Z, b4N, gJP, cAi, hZX, dVi, eyf, cka,
    awx, hsource⟩ := Q.yb6
      (hA.trans A.b2j) K e X iG (rho⁻¹ ^ 2)
      hq hC hclosed xO cW k htail bRW
  obtain ⟨R⟩ := Q.l7z A hA K e Z gJP n dVi awx
  have hε : anJ * H.epsilon ≤ 1 / 200 :=
    hA.trans A.b2j
  have kF : anJ * H.epsilon < 1 / 2 := hε.trans_lt (by norm_num)
  have aeG (i : ℤ) (hi : i ∈ R.iG.chain.shape.active) :
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center ∈ Z ∧
        (R.iG.chain.b9 i).carrier = N.carrier ∧
        (R.iG.chain.b9 i).lK = N.lK ∧
        (N.atU kF).IsSeparating := by
    obtain ⟨P, hP, aap⟩ := R.iG.chain.selected i hi
    obtain ⟨N, rfl, hN⟩ := R.ayI hP
    exact ⟨N, hN, aap.aCZ, aap.amF,
      R.fPF _ ⟨N, rfl, hN⟩⟩
  have ycb : R.iG.carrier ⊆ X := by
    intro x hx
    rw [R.iG.aCZ_chain_union] at hx
    obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨N, hN, o7, _⟩ := aeG i hi
    exact interior_subset ((hsource N hN).1 (o7 ▸ hxi))
  have ycc : ∀ x ∈ R.iG.carrier,
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x := by
    intro x hx
    rw [R.iG.aCZ_chain_union] at hx
    obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨N, hN, o7, _⟩ := aeG i hi
    exact (hsource N hN).2 x (o7 ▸ hxi)
  have fZQ : ∀ x ∈ R.iG.carrier, rho⁻¹ ^ 2 < Q.arD x := by
    intro x hx
    rw [R.iG.aCZ_chain_union] at hx
    obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨N, hN, o7, _⟩ := aeG i hi
    have h := (N.iAq hε (o7 ▸ hxi)).1
    rw [← Q.bcI] at h
    have jXx := eyf N.center hN
    nlinarith [mul_le_mul_of_nonneg_right hC hqpos.le]
  obtain ⟨x, hx, bEx⟩ := cka
  have hxU := R.aCA hx
  rw [R.iG.aCZ_chain_union] at hxU
  obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp hxU
  obtain ⟨N, hN, o7, aaW, hsep⟩ := aeG i hi
  have hNU : N.carrier ⊆ R.iG.carrier := by
    intro y hy
    rw [R.iG.aCZ_chain_union]
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, o7.symm ▸ hy⟩
  have aj7 : ∀ y ∈ N.carrier, Q.arD y < 8 * H.constant * rho⁻¹ ^ 2 := by
    intro y hy
    have h := (R.iG.chain.b9 i).gJO
      (Q.extension.extended.connection T)
      ((R.iG.chain.aaX i hi).trans_le R.iG.aBZ)
      (o7.symm ▸ hy) hxi
    rw [← Q.bcI, bEx] at h
    nlinarith
  obtain ⟨horn, fq, cTB, m, hm⟩ :=
    e.l7x R.iG b4N cAi n dVi
      hε N hNU hsep ycc
  refine ⟨horn, cTB.trans (ycb.trans xO), ⟨m, hm⟩,
    disjoint_left.mpr (fun y hy nW => (fZQ y (cTB hy)).not_ge nW), ?_, ?_⟩
  · intro y hy
    exact aj7 y (N.abQ (fq ▸ hy))
  · intro y hy
    have h := aj7 y (N.abQ (fq ▸ hy))
    have cSy : 2 * H.constant ≤ H.constant ^ 2 := by nlinarith [H.an2]
    have hmul := mul_le_mul_of_nonneg_right cSy hqpos.le
    have hid : (rho / (2 * H.constant))⁻¹ ^ 2 =
        4 * H.constant ^ 2 * rho⁻¹ ^ 2 := by
      rw [inv_div, div_eq_mul_inv]
      ring
    rw [← Q.bcI, hid]
    linarith
end PoincareMT.arM
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qf (Qe ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qg M] [Qj M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {F : kW.{u}} {T : ℝ}
  {H : zX G T M}
  {L : bjx H} {N : btY H}
  {I : aGo F T}
theorem ybV
    (B : aGO H L N I)
    (horn : apt N.limit.extension (anJ * H.epsilon))
    (fq : cJ9 horn (I.rho / (2 * H.constant))) :
    ∃ b9 : aIR N.limit.extension (F.parameters.delta T),
      b9.center ∈ horn.carrier ∧ b9.carrier ⊆ horn.carrier ∧
      (N.limit.extension.extended.connection T).aF b9.center =
        (F.parameters.h T)⁻¹ ^ 2 ∧
      ∃ cut : bcK horn b9 I.rho,
        ∃ D : bk1 (b9.atU I.jXu),
          D.tail = cut.carrier := by
  obtain ⟨deep⟩ := B.pVb horn fq
  obtain ⟨b9, hcenter, o7, hscalar, ⟨cut⟩⟩ := deep.gIR
  have hδ : F.parameters.delta T ≤ 1 / 200 :=
    (I.gJG.trans_lt F.aj5.eUB).le
  have hε : 0 < anJ * H.epsilon :=
    mul_pos cf6 H.epsilon_pos
  rcases cut.ybW B.cKf hε B.eV3 hδ o7
      with ⟨D, hD⟩ | ⟨D, hD⟩
  · exact ⟨b9, hcenter, o7, hscalar, cut, D, hD⟩
  · exact ⟨b9.reversed, hcenter, o7, hscalar, cut.reversed, D, hD⟩
end PoincareMT.aGO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qf (Qe ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qg M] [Qj M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  (Q : arM H)
theorem yei {ι : Type v} {epsilon delta rho constant h : ℝ}
    (N : ι → aIR Q.extension delta)
    (horn : ι → apt Q.extension epsilon)
    (hdelta : delta ≤ 1 / 200) (kF : delta < 1 / 2)
    (foE : ∀ i, bcK (horn i) (N i) rho)
    (cuts : ∀ i, bk1 ((N i).atU kF))
    (htail : ∀ i, (cuts i).tail = (foE i).carrier)
    (jD : 0 < rho) (hconstant : 1 ≤ constant) (hh : 0 < h)
    (hhd : h ≤ rho * delta) (hhC : h ≤ rho / (2 * constant))
    (oW : ∀ i, (Q.extension.extended.connection T).aF (N i).center = h⁻¹ ^ 2)
    (fq : ∀ i x, x ∈ (horn i).aa4 →
      (Q.extension.extended.connection T).aF x < 32 * constant * rho⁻¹ ^ 2)
    (o7 : ∀ i, (N i).carrier ⊆ (horn i).carrier)
    (lP : ∀ i, (N i).center ∈
      boZ (Q.extension.extended.connection T) rho)
    (cTB : ∀ i, Disjoint (horn i).carrier
      {x | (Q.extension.extended.connection T).aF x ≤ rho⁻¹ ^ 2})
    (hcover : ∀ K : aRs Q.extension,
      (K.component ∩ {x | Q.arD x ≤ rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ i n, Subtype.val '' e.tail n ⊆ (cuts i).tail) :
    ∃ s : Finset ι,
      (s : Set ι).Pairwise (fun i j => Disjoint (N i).carrier (N j).carrier) ∧
      (s : Set ι).Pairwise (fun i j => Disjoint (cuts i).tail (cuts j).tail) ∧
      Qd (boZ (Q.extension.extended.connection T) rho \
        ⋃ i ∈ s, (cuts i).tail) ∧
      ∀ K : aRs Q.extension,
        (K.component ∩ {x | Q.arD x ≤ rho⁻¹ ^ 2}).Nonempty →
        ∀ e : av6 K, ∃ i ∈ s, ∃ n, Subtype.val '' e.tail n ⊆ (cuts i).tail := by
  classical
  have hcpos : 0 < constant := lt_of_lt_of_le zero_lt_one hconstant
  obtain ⟨selected, aeG, hdis, nZ⟩ := Q.ybF
    kF (sq_pos_of_pos (inv_pos.mpr hh)) (range N) (by
      rintro P ⟨i, rfl⟩
      simpa only [Q.bcI] using oW i)
  have hindex : ∀ P : selected, ∃ i, N i = P.val :=
    fun P => aeG P.val P.property
  choose index hindex using hindex
  let s : Finset ι := Finset.univ.image index
  have gGT : (s : Set ι).Pairwise fun i j => Disjoint (N i).carrier (N j).carrier := by
    intro i hi j hj hij
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hj
    rw [hindex P, hindex R]
    exact hdis P.property R.property (fun hPR => hij (congrArg index (Subtype.ext hPR)))
  have eKX : ∀ K : aRs Q.extension,
      (K.component ∩ {x | Q.arD x ≤ rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ i ∈ s, ∃ n, Subtype.val '' e.tail n ⊆ (cuts i).tail := by
    intro K hK e
    obtain ⟨i, n, hn⟩ := hcover K hK e
    obtain ⟨P, hP, hiP⟩ := nZ (N i) (mem_range_self i)
    let j := index ⟨P, hP⟩
    have hj : j ∈ s := Finset.mem_image.mpr ⟨⟨P, hP⟩, Finset.mem_univ _, rfl⟩
    have hij : ((N i).carrier ∩ (N j).carrier).Nonempty := by
      simpa only [j, hindex] using hiP
    obtain ⟨p, hp, hNp⟩ := lP i
    have edk : p ∈ connectedComponent (N i).center := by
      rw [← connectedComponent_eq hNp]
      exact mem_connectedComponent
    have hpC : p ∉ (cuts i).tail := fun hx =>
      disjoint_left.mp (foE i).ddK (htail i ▸ hx) hp
    have hpH : p ∉ (horn j).carrier := fun hx => disjoint_left.mp (cTB j) hx hp
    obtain ⟨m, _, hm⟩ := e.yej
      (horn j) (N i) (N j) hdelta kF (cuts i) (foE j)
      jD hcpos hh hhd hhC (oW i) (fq j) (o7 j) hij
      edk hpC hpH n hn
    exact ⟨j, hj, m, (htail j).symm ▸ hm⟩
  have nW : ∀ i ∈ s, Disjoint
      {x | (Q.extension.extended.connection T).aF x ≤ rho⁻¹ ^ 2}
      (closure (cuts i).tail) := by
    intro i _
    rw [(cuts i).fZO]
    apply disjoint_union_right.mpr
    constructor
    · rw [htail i]
      exact (foE i).ddK.symm
    · apply disjoint_left.mpr
      intro x hx aaW
      have jG := (((N i).atU kF).pWY
        (Q.extension.extended.connection T) hdelta ((N i).abQ aaW)).1
      change (Q.extension.extended.connection T).aF (N i).center / 2 ≤
        (Q.extension.extended.connection T).aF x at jG
      rw [oW i] at jG
      have avZ := alE.Terminal.pW9
        jD hcpos hh hdelta hhd hhC
      have hmul := mul_le_mul_of_nonneg_right hconstant (sq_nonneg rho⁻¹)
      change (Q.extension.extended.connection T).aF x ≤ rho⁻¹ ^ 2 at hx
      nlinarith [sq_pos_of_pos (inv_pos.mpr jD)]
  obtain ⟨t, hts, yek, yel, _⟩ := bk1.yeg
    (Q.extension.extended.connection T) rho (fun i => (N i).atU kF)
    cuts s gGT (fun i _ => lP i) nW
  have htend : ∀ K : aRs Q.extension,
      (K.component ∩ {x | Q.arD x ≤ rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ i ∈ t, ∃ n, Subtype.val '' e.tail n ⊆ (cuts i).tail := by
    intro K hK e
    obtain ⟨i, hi, n, hn⟩ := eKX K hK e
    obtain ⟨j, hj, hij⟩ := yel i hi
    exact ⟨j, hj, n, hn.trans hij⟩
  refine ⟨t, fun i hi j hj hij => gGT (hts hi) (hts hj) hij, yek, ?_, htend⟩
  apply Q.pW6 rho
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => (cuts i).foA)
  intro K hK e
  obtain ⟨i, hi, n, hn⟩ := htend K hK e
  exact ⟨n, fun x hx => mem_iUnion₂.mpr ⟨i, hi, hn hx⟩⟩
end PoincareMT.arM
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
section
variable (g9 : kD.{u})
include g9
namespace aho
theorem x6O :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qe ℝ (Fin 3)) M]
        [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        ∀ x : H.aej g9, 0 < (H.agV g9).aF x →
          (∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
            ∃ N : nJ (F.metric t), N.epsilon = H.epsilon ∧
              N.aan ≤ H.constant ∧ N.connection = F.connection t ∧
                H.reference.forward t ht x ∈ N.core) →
          ∃ N : nJ (H.awp g9),
            N.epsilon = anJ * H.epsilon ∧
            N.aan ≤ 2 * H.constant ∧ N.connection = H.agV g9 ∧
            x ∈ N.core := by
  obtain ⟨εP, hεP, cQ, hcap⟩ := x5d g9
  obtain ⟨εC, hεC, _, w7⟩ := pSH.{u}
  refine ⟨min εP εC, lt_min hεP hεC, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H hε x hx izO
  obtain ⟨A, hA, b0A, sA, _, l5V, w7⟩ :=
    w7 H g9 (hε.trans (min_le_right _ _)) x x.property
  let AΩ : Set (H.aej g9) := Subtype.val ⁻¹' A
  have hAΩ : Qd AΩ := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hA
    intro y hy
    exact ⟨⟨y, b0A hy⟩, rfl⟩
  have x6Q : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo sA T := Ioo_mem_nhdsLT l5V
  obtain ⟨t, ⟨ht, C, hCε, hCC, hCD, hxC⟩, aIB, x6R⟩ :=
    (izO.and_eventually (x6Q.and
      (hcap H (hε.trans (min_le_left _ _)) hAΩ x hx))).exists
  have a1K := (w7 t ht aIB.1.le).2 C hCC hCD hxC
  have hCA : H.reference.inverse t ht '' C.carrier ⊆ Subtype.val '' AΩ := by
    intro y hy
    have hyA := a1K (subset_closure hy)
    exact ⟨⟨y, b0A hyA⟩, hyA, rfl⟩
  exact x6R ht C hCε hCC hCD hCA hxC
theorem x6S :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qe ℝ (Fin 3)) M]
        [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        ∀ (hΩ : H.reference.anV.Nonempty) (x : H.aej g9),
          H.r₀⁻¹ ^ 2 < (H.agV g9).aF x →
          jVz (H.bA6 g9 hΩ)
            ((H.aQH g9).symm x)
            (anJ * H.epsilon) (2 * H.constant) := by
  obtain ⟨εS, hεS, cQ, ao3⟩ := x6T g9
  obtain ⟨εC, hεC, _, hcap⟩ := x6O g9
  refine ⟨min εS εC, lt_min hεS hεC, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H hε hΩ x hx
  rcases ao3 H (hε.trans (min_le_left _ _)) hΩ x hx with ae8 | izO
  · exact ae8
  obtain ⟨C, hCε, hCC, hCD, hxC⟩ := hcap H (hε.trans (min_le_right _ _)) x
    ((sq_nonneg _).trans_lt hx) izO
  obtain ⟨CT, x6U, x6V, x6W, x6X⟩ := aXs.x6Y
    (H.edb g9) ((H.aQH g9).symm x)
    (show ∃ N : nJ (H.awp g9),
      N.epsilon = anJ * H.epsilon ∧
      N.aan ≤ 2 * H.constant ∧ N.connection = H.agV g9 ∧
      H.aQH g9 ((H.aQH g9).symm x) ∈ N.core from
        ⟨C, hCε, hCC, hCD, by simpa only [Homeomorph.apply_symm_apply] using hxC⟩)
  exact aRg.cap CT x6U x6V x6W x6X
end aho
theorem x6Z : eVw.{u} := by
  obtain ⟨εL, hεL, _, abE⟩ :=
    aho.x60 g9
  obtain ⟨εC, hεC, _, ae8⟩ :=
    aho.x6S g9
  refine ⟨?_⟩
  intro A
  let ε₀ := min εL (min εC (A.l8 / anJ))
  have hε₀ : 0 < ε₀ := lt_min hεL
    (lt_min hεC (div_pos A.dn2 cf6))
  have pT3 : anJ * ε₀ ≤ A.l8 := by
    have h := (min_le_right εL (min εC (A.l8 / anJ))).trans
      (min_le_right εC (A.l8 / anJ))
    have hh := (le_div_iff₀ cf6).mp h
    simpa only [mul_comm] using hh
  refine ⟨ε₀, hε₀, pT3, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H hε
  apply abE A H (hε.trans (min_le_left _ _))
    ((mul_le_mul_of_nonneg_left hε cf6.le).trans pT3)
  intro hΩ x hx
  have hx' : H.r₀⁻¹ ^ 2 < (H.agV g9).aF
      (H.aQH g9 x) := by
    rw [H.jWV g9 x]
    exact hx
  have hcan := ae8 H
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hΩ
    (H.aQH g9 x) hx'
  simpa only [Homeomorph.symm_apply_apply] using hcan
end
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w9R
    (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ {g₀ : k5}
      (E : agj g₀)
      (t : ℕ → ℝ) (x : ℕ → cZ)
      (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
      (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
      (L : ab9 (afJ P E t x ht hR)
        (acV ⊤)) (j : ℕ),
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ N : nJ (L.limit.flow.metric 0), N.epsilon ≤ delta →
      N.connection = L.limit.flow.connection 0 →
      IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
      ∀ᶠ k in atTop, ∀ y ∈ N.vQ,
        let f : L.limit.rS.carrier → cZ := fun z =>
          ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        ∃ r : ℝ, 0 < r ∧
          aem (E.flow.metric (t (L.subsequence k)))
            (E.flow.connection (t (L.subsequence k)))
              ((E.flow.metric (t (L.subsequence k))).ball (f y) r) = r⁻¹ ^ 2 ∧
          closure ((E.flow.metric (t (L.subsequence k))).ball (f y) r) ⊆ f '' N.carrier ∧
          IsCompact (closure ((E.flow.metric (t (L.subsequence k))).ball (f y) r)) := by
  obtain ⟨delta, hdelta, fq⟩ := xaN P
  refine ⟨delta, hdelta, ?_⟩
  intro g₀ E t x ht hR L j
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro N cQH aeS hcompact hU
  let good (k : ℕ) (y : L.limit.carrier.carrier) : Prop :=
    let f : L.limit.carrier.carrier → cZ := fun z =>
      ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
    ∃ r : ℝ, 0 < r ∧
      aem (E.flow.metric (t (L.subsequence k)))
        (E.flow.connection (t (L.subsequence k)))
          ((E.flow.metric (t (L.subsequence k))).ball (f y) r) = r⁻¹ ^ 2 ∧
      closure ((E.flow.metric (t (L.subsequence k))).ball (f y) r) ⊆ f '' N.carrier ∧
      IsCompact (closure ((E.flow.metric (t (L.subsequence k))).ball (f y) r))
  have hlocal (y : N.vQ) : ∃ V : Set L.limit.carrier.carrier,
      IsOpen V ∧ y.1 ∈ V ∧ ∀ᶠ k in atTop, ∀ w ∈ V, good k w := by
    by_cases hy : y.1 ∈ N.core
    · obtain ⟨V, hV, hyV, r, a, b, hr, hra, hab, z, hz, mD, apj⟩ :=
        N.xaO hy
      exact ⟨V, hV, hyV, xaP
        P E t x ht hR L j N aeS hcompact hU V r a b hr hra hab z hz mD apj⟩
    · have lC9 : y.1 ∈ frontier N.vQ := by
        change y.1 ∈ closure N.vQ ∧ y.1 ∉ interior N.vQ
        exact ⟨subset_closure y.property, by rwa [← N.ar6]⟩
      have xaQ : y.1 ∈ N.aa4 := N.aFw ▸ lC9
      exact fq E t x ht hR L j N cQH hcompact hU y.1 xaQ
  choose V hV hmem adX using hlocal
  obtain ⟨s, hs⟩ := N.aCB.elim_finite_subcover V hV (fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩)
  have hfinite : ∀ᶠ k in atTop, ∀ y ∈ s, ∀ w ∈ V y, good k w :=
    (eventually_all_finset s).mpr (fun y _ => adX y)
  filter_upwards [hfinite] with k hk
  intro y hy
  obtain ⟨z, hz, hyV⟩ := mem_iUnion₂.mp (hs hy)
  exact hk z hz y hyV
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable {g : RiemannianMetric 3 cZ} (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hsec : D.ahW)
include D nY hsec
theorem itH {r : ℝ} (hr : 0 < r) :
    bGi g r ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (cnw g hr).le)
      (gGk D nY hsec hr)
  · exact (az8 g r).le
theorem ebQ (hcomplete : mC g)
    {r : ℝ} (hr : 0 < r) : 0 ≤ aCS g r :=
  pxR
    (fun _ hu => cnw g hu)
    (fun _ hu => ewC g hu)
    (fun _ hu => fme g hu)
    (fun u _ => bGj g u)
    (fun u _ => cTf g u)
    (gGj g hcomplete)
    (fun _ hu => itH D nY hsec hu) hr
theorem itG {r : ℝ} (hr : 0 < r) :
    aCS g r ≤ 1 := by
  let e (i : Fin 3) : cZ := EuclideanSpace.single i 1
  have h := hsec (r • e 2) (e 0) (e 1)
  rw [(eUj D nY hr).1] at h
  have xg := nonneg_of_mul_nonneg_right h (a1W g r)
  have hquot := div_nonneg xg (a1W g r).le
  rw [fWd g hr] at hquot
  have hnum : 0 ≤ 1 - aCS g r ^ 2 := by
    have h := mul_nonneg hquot (sq_nonneg (arC g r))
    simpa only [div_mul_cancel₀ _
      (sq_pos_of_pos (cnw g hr)).ne'] using h
  nlinarith
theorem lSY (hcomplete : mC g) :
    MonotoneOn (arC g) (Ioi 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun _ hu => (ewC g hu).continuousAt.continuousWithinAt)
    (fun _ hu => (ewC g (interior_subset hu)).hasDerivWithinAt)
    (fun u hu => mul_nonneg (cTf g u).le
      (ebQ D nY hsec hcomplete (interior_subset hu)))
theorem pAu {r : ℝ} (hr : 0 < r) :
    2 * (1 - aCS g r ^ 2) ≤
      D.aF (r • EuclideanSpace.single (2 : Fin 3) 1) *
        arC g r ^ 2 := by
  have hrad := div_nonneg (gGk D nY hsec hr)
    (az8 g r).le
  have hscalar := itB D nY hr
  have aTm : 2 * (1 - aCS g r ^ 2) / arC g r ^ 2 ≤
      D.aF (r • EuclideanSpace.single (2 : Fin 3) 1) := by
    rw [hscalar]
    calc
      _ = 2 * (cB5 g r / aEZ g r) := by
        rw [fWd g hr]
        ring
      _ ≤ 2 * (cB5 g r / aEZ g r) +
          4 * (a0W g r / ai8 g r) :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) hrad)
      _ = _ := by ring
  exact (div_le_iff₀ (sq_pos_of_pos (cnw g hr))).mp aTm
theorem xbM : AntitoneOn (aCS g) (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun _ hu => (fme g hu).continuousAt.continuousWithinAt)
    (fun _ hu => (fme g (interior_subset hu)).hasDerivWithinAt)
    (fun u hu => mul_nonpos_of_nonneg_of_nonpos (cTf g u).le
      (itH D nY hsec (interior_subset hu)))
theorem gGq {r : ℝ} (hr : 0 < r) :
    aCS g r * acJ g r ≤ arC g r := by
  let F (u : ℝ) := arC g u - aCS g r * acJ g u
  have hf : Ql (arC g) :=
    continuous_id.mul (dEG g).continuous.sqrt
  have hs : Ql (acJ g) :=
    continuous_iff_continuousAt.mpr (fun u => (bGj g u).continuousAt)
  have hF : Ql F := hf.sub (continuous_const.mul hs)
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt F
      (aUO g u * (aCS g u - aCS g r)) u := by
    convert! (ewC g hu).sub
      ((bGj g u).const_mul (aCS g r)) using 1
    dsimp only [aUO]
    ring
  have hmono : MonotoneOn F (Icc 0 r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) hF.continuousOn
      (fun u hu => by
        have hu' : u ∈ Ioo 0 r := by simpa only [interior_Icc] using hu
        exact (hd u hu'.1).hasDerivWithinAt)
      (fun u hu => by
        have hu' : u ∈ Ioo 0 r := by simpa only [interior_Icc] using hu
        exact mul_nonneg (cTf g u).le (sub_nonneg.mpr
          (xbM D nY hsec hu'.1 hr hu'.2.le)))
  have h := hmono ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
  dsimp only [F] at h
  simpa only [arC, zero_mul, aXq,
    mul_zero, sub_zero, sub_nonneg] using h
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.agj
theorem w29
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀)
    {A H : ℝ} (hA : 0 < A)
    (oR : ∀ t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
      H ≤ (E.flow.connection t).aF x →
      ∀ v : TangentSpace (𝓡 3) x, (E.flow.metric t).inner x v v = 1 →
        |mvfderiv (𝓡 3) (E.flow.connection t).aF x v| ≤
          A * (E.flow.connection t).aF x ^ (3 / 2 : ℝ))
    (x : cZ) :
    Tendsto (fun t => (E.flow.connection t).aF x) (𝓝[<] 1) atTop := by
  by_cases hx : x = 0
  · subst x
    exact E.w3a P hA oR
      (fun y hy => E.pxP P hy)
  · exact E.pxP P hx
end PoincareMT.agj
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT.rXd
theorem advW
    (N : aKf.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ N.l8 ∧
      ∀ F : kW.{u}, ayj F →
        anJ * F.parameters.epsilon ≤ oB →
        Nonempty (bIG F) := by
  obtain ⟨oB, hpos, hbound, z8⟩ := M38.exists_raw_local_surgery_topology_data N
  refine ⟨oB, hpos, hbound, ?_⟩
  intro F hF hepsilon
  apply z8 F hF
  exact (mul_le_mul_of_nonneg_right gIN
    F.parameters.epsilon_pos.le).trans hepsilon
end PoincareMT.rXd
namespace PoincareMT.qEt
scoped macro "M38.exists_raw_local_surgery_topology_data" : term =>
  `(PoincareMT.rXd.advW)
end PoincareMT.qEt
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
set_option maxHeartbeats 4000000 in
theorem ank.aaAj
    {E X κ : Type u} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] [MetricSpace X] [Fintype κ] [DecidableEq κ]
    {e : ι → Qa X V3} {f : X → E}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    {R : Set X} (hR : Qd R) (aZc : j3 e R)
    (hKR : g '' K.space ⊆ R)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space) (hSR : ∀ i, S i ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (u6 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    (O₀ : κ → Set X) (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (hQ₀ : Qd (R \ ⋃ i, O₀ i)) (aVX : j3 e (R \ ⋃ i, O₀ i))
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ j, oG e (B₀ j))
    (a3r : Pairwise fun j k => Disjoint (B₀ j) (B₀ k))
    (a7b : ∀ j, B₀ j ⊆ closure (O₀ j.1))
    (aJg : frontier (R \ ⋃ i, O₀ i) = frontier R ∪ ⋃ j, B₀ j)
    (hno : ank e f (R \ ⋃ i, O₀ i))
    (J : SimplicialComplex ℝ E) (hJK : J ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (hmark : ∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ J.space)
    (hfc : Ql f) (hRc : IsConnected R) :
    Fintype.card κ + 1 ≤ Module.finrank (ZMod 2) (a3x.homology R 1) +
      4 * Nat.card (K.acf 3) + J.vertices.ncard := by
  classical
  let : LocallyPathConnectedSpace (sphere (0 : V3) 1) := ftt.2
  obtain ⟨N,sN,hNK,hNR,coO,dFE,_,_,aF8,_,⟨B⟩,O,W,e0v,e0w,dgi,
      hO,hCR,hCC,aa9,hcenter,hNC,Sb,sSb,c3Z,_,cW⟩ :=
    hno.aaAk K hK g hg hgi Q hQ A hmap hA
      hR aZc hKR hf hreal S sS hS hSR hdis kO u6 alO arx O₀ W₀
      hQ₀ aVX hO₀ aYm a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg
  have hFg : ∀ z ∈ K.space, f (g z) = z := by
    intro z hz
    have hh := hreal (g z) (hKR ⟨z,hz,rfl⟩)
    exact hgi hh.1 hz hh.2
  let W' (i) : ((sphere (0 : V3) 1) × unitInterval) ≃ₜ closure (O i) :=
    ((sN i).parametrization.prodCongr (Homeomorph.refl unitInterval)).trans (W i)
  have hSO (i) : N i ⊆ O i := by
    intro x hx
    let z := (W i).symm ⟨x,hNC i hx⟩
    have hz : (W i z : X) = x := congrArg Subtype.val ((W i).apply_symm_apply _)
    have ht : (z.2 : ℝ) = 1/2 := (hcenter i z).mp (hz.symm ▸ hx)
    exact hz ▸ (aa9 i z).mpr (by rw [ht]; norm_num)
  exact B.aaz7 K J hK hJK hpure g hg
    (mapsTo_iff_image_subset.mpr hKR) f hfc (fun _ hx => (hreal _ hx).1)
    hFg (fun _ hx => (hreal _ hx).2) hf hmark N sN coO (iUnion_subset hNR)
    Q A hmap hA dFE aF8 O W' hO (fun i => (hCR i).trans interior_subset) hSO
    (fun i z => hcenter i ((sN i).parametrization z.1,z.2))
    (fun i z => aa9 i ((sN i).parametrization z.1,z.2))
    hCC rfl e0v e0w dgi Sb sSb c3Z cW hR aZc hRc
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem kqc.na6
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    {phi : C(H0, H0)} {N : Set X0} {u v a b alpha beta : ℝ}
    (pasted : kqc e d phi N u v a b alpha beta)
    (hu : 0 < u) (huv : u < v) (hv : v < p)
    (hab : a < b) (kJ : b < a + p)
    (aal : alpha < beta) (fO : beta < alpha + p)
    (geometry : cFe e N phi u v)
    (hinj : IsLocallyInjective (fun x : (⋃ side : Bool, frontier
      (N ∩ aau phi ⁻¹'
        AddCircle.nV p (if side then v else u) (if side then u + p else v))) =>
      q5 phi x)) :
    ∃ g : C(X0, X0),
      aa8 e d
        (⟨fun x : (univ : Set X0) => (⟨g x, mem_univ _⟩ : (univ : Set X0)),
          by fun_prop⟩ : C((univ : Set X0), (univ : Set X0))) ∧
      IsLocallyInjective (fun x : N => g x) ∧
      (∀ x ∉ N, g x = q5 phi x) ∧
      ∃ G : (q5 phi).HomotopyRel g (interior N)ᶜ,
        (∀ t x, x ∈ N → (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (G (t, x))).1.2 ∈ AddCircle.nV p a b) ∧
        ∀ t x, x ∈ ⋃ side : Bool, frontier (N ∩ aau phi ⁻¹'
          AddCircle.nV p (if side then v else u) (if side then u + p else v)) →
          G (t, x) = q5 phi x := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨n, P, H, g, oL, hcover, hdis, hP, adq, hg,
    oA, hinterior, hout, G, ab6a, a7m⟩ := pasted
  let T := fun side : Bool => N ∩ aau phi ⁻¹'
    AddCircle.nV p (if side then v else u) (if side then u + p else v)
  let B : Set X0 := ⋃ side : Bool, frontier (T side)
  let Box := fun side : Bool =>
    (Icc (if side then v else u) (if side then u + p else v) ×ˢ Icc a b) ×ˢ Icc alpha beta
  let Target := fun side : Bool => e5b
    (if side then v else u) (if side then u + p else v) a b alpha beta
  have hpos (side : Bool) : (if side then v else u) < (if side then u + p else v) := by
    cases side <;> dsimp <;> linarith
  have o8 (side : Bool) : (if side then u + p else v) < (if side then v else u) + p := by
    cases side <;> dsimp <;> linarith
  have epB (side : Bool) : Target side = cxq '' Box side :=
    naZ _ _ _ _ _ _
  have ab6b (side : Bool) : cxq '' frontier (Box side) =
      frontier (Target side) :=
    ab54 (hpos side).le hab.le aal.le
      (o8 side) kJ fO
  have hPT (i : Σ side : Bool, Fin (n side)) : P i ⊆ T i.1 :=
    (subset_iUnion (fun k => P ⟨i.1, k⟩) i.2).trans (hcover i.1).subset
  have hsep := naV hu huv hv geometry
  have hmark (i : Σ side : Bool, Fin (n side)) (x : P i) :
      (x : X0) ∈ B ↔ (x : X0) ∈ frontier (P i) := by
    constructor
    · intro hx
      obtain ⟨side, byb⟩ := mem_iUnion.mp hx
      by_cases hs : side = i.1
      · subst side
        exact (hP i).2.2.2.symm.subset ⟨x.property, byb⟩
      · rw [(hP i).2.1.closed.frontier_eq]
        refine ⟨x.property, ?_⟩
        intro hi
        have hint := interior_mono (hPT i) hi
        have hs' : i.1 = !side := Bool.eq_not_of_ne (Ne.symm hs)
        rw [hs'] at hint
        exact hsep side ((geometry.aHW side).1.closed.frontier_subset byb) hint
    · intro hx
      exact mem_iUnion.mpr ⟨i.1, ((hP i).2.2.2.subset hx).2⟩
  have ab6c (i : Σ side : Bool, Fin (n side)) (x : P i) :
      g x ∈ frontier (Target i.1) ↔ (x : X0) ∈ frontier (P i) := by
    have rsF : IsClosed (Box i.1) := (isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc
    have hreal : ((H i).symm x : E3) ∈ frontier (Box i.1) ↔
        (x : X0) ∈ frontier (P i) := by
      rw [rsF.frontier_eq, (hP i).2.1.closed.frontier_eq]
      have hm : ((H i).symm x : E3) ∈ Box i.1 := ((H i).symm x).property
      simp only [mem_sdiff, hm, x.property, true_and]
      exact not_congr (hinterior i x).symm
    rw [← ab6b i.1, oA i x]
    constructor
    · rintro ⟨z, hz, heq⟩
      have jU := kqd (o8 i.1) kJ fO
        (rsF.frontier_subset hz) ((H i).symm x).property heq
      exact hreal.mp (jU ▸ hz)
    · intro hx
      exact ⟨(H i).symm x, hreal.mpr hx, rfl⟩
  have fq : IsLocallyInjective (fun x : B => g x) := by
    have heq : (fun x : B => g x) = (fun x : B => q5 phi x) := by
      funext x
      exact (G.map_one_left x).symm.trans (a7m 1 x x.property)
    rw [heq]
    exact hinj
  have hlocal : IsLocallyInjective (fun x : N => g x) := by
    apply ab58 (B := B) P Sigma.fst Target
      (fun side => frontier (Target side)) g (fun i => (hP i).1.isClosed)
      (isClosed_iUnion_of_finite fun _ => isClosed_frontier) oL.symm.subset
    · intro i j hij hs
      rcases i with ⟨s, i⟩
      rcases j with ⟨t, j⟩
      dsimp at hs
      subst t
      exact hdis s (fun h => hij (by cases h; rfl))
    · intro i x hx
      rw [epB i.1, oA i ⟨x, hx⟩]
      exact ⟨(H i).symm ⟨x, hx⟩, ((H i).symm ⟨x, hx⟩).property, rfl⟩
    · intro i x hx
      exact (ab6c i ⟨x, hx⟩).trans (hmark i ⟨x, hx⟩).symm
    · intro i j hij
      simpa only [kqe, Bool.false_eq_true, if_false] using
        ab55 aal fO hab kJ
          (fun _ => huv) (fun _ => show v < u + p by linarith)
          (false, i) (false, j) (fun heq => hij (congrArg Prod.snd heq))
    · intro i x hx y hy heq
      apply congrArg (fun z : P i => (z : X0))
        ((H i).symm.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) ?_)
      apply Subtype.ext
      exact kqd (o8 i.1) kJ fO
        ((H i).symm ⟨x, hx⟩).property ((H i).symm ⟨y, hy⟩).property
        ((oA i ⟨x, hx⟩).symm.trans (heq.trans (oA i ⟨y, hy⟩)))
    · exact fq
  refine ⟨g, hg, hlocal, hout, G, ?_, a7m⟩
  intro t x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (oL.symm.subset hx)
  obtain ⟨z, hz, heq⟩ := ab6a i t ⟨x, hxi⟩
  rw [← heq]
  change (Q0 ((Q0).symm _)).2 ∈ _ ∧ (Q0 ((Q0).symm _)).1.2 ∈ _
  rw [(Q0).apply_symm_apply]
  exact ⟨⟨z.2, hz.2, rfl⟩, ⟨z.1.2, hz.1.2, rfl⟩⟩
theorem aa8.rst
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3} {g : C(X0, X0)}
    (hg : aa8 e d
      (⟨fun x : (univ : Set X0) => (⟨g x, mem_univ _⟩ : (univ : Set X0)),
        by fun_prop⟩ : C((univ : Set X0), (univ : Set X0)))) :
    aa8 e d (acD (Fin 0) (Fin 3) L0 (bda g)) := by
  have transfer {S T : Set X0} (hS : S = univ) (hT : T = univ)
      (f : C(S, T)) (hval : ∀ x : S, (f x : X0) = g x) : aa8 e d f := by
    subst S
    subst T
    convert hg using 1
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (hval x)
  apply transfer br7 br7
  intro x
  rw [dKb]
  rfl
theorem ab6d
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    {R : Set X0} {oF eta : C(H0, H0)} {a b alpha beta : ℝ}
    (jh : aa8 e d (acD (Fin 0) (Fin 3) L0 eta))
    (geometry : b3M e R oF a b)
    (ha : 0 < a) (hab : a < b) (hb : b < p)
    (na7 : ∀ side : Bool,
      let N := R ∩ wM oF ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      ∃ g : C(X0, X0),
        aa8 e d
          (⟨fun x : (univ : Set X0) => (⟨g x, mem_univ _⟩ : (univ : Set X0)),
            by fun_prop⟩ : C((univ : Set X0), (univ : Set X0))) ∧
        IsLocallyInjective (fun x : N => g x) ∧
        (∀ x ∈ N, (Q0 (g x)).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (g x)).1.2 ∈ AddCircle.nV p
            (if side then b else a) (if side then a + p else b)) ∧
        Nonempty ((q5 eta).HomotopyRel g (interior N)ᶜ) ∧
        EqOn g (q5 oF) (frontier N)) :
    ∃ g : C(X0, X0),
      aa8 e d
        (⟨fun x : (univ : Set X0) => (⟨g x, mem_univ _⟩ : (univ : Set X0)),
          by fun_prop⟩ : C((univ : Set X0), (univ : Set X0))) ∧
      IsLocallyInjective (fun x : R => g x) ∧
      (∀ x ∈ R, (Q0 (g x)).2 ∈ AddCircle.nV p alpha beta) ∧
      Nonempty ((q5 eta).HomotopyRel g (interior R)ᶜ) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let N := fun side : Bool => R ∩ wM oF ⁻¹'
    AddCircle.nV p (if side then b else a) (if side then a + p else b)
  choose g hg hinj hrange H nT using na7
  let JH (side : Bool) := Classical.choice (H side)
  have hcover : (⋃ side, N side) = R := by
    apply le_antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    have hm := (rsG p a b).symm.subset
      (mem_univ (wM oF x))
    exact hm.elim (fun h => mem_iUnion.mpr ⟨false, hx, h⟩)
      (fun h => mem_iUnion.mpr ⟨true, hx, h⟩)
  have czr (side) : IsClosed (N side) := (geometry.aHW side).1.closed
  have iYJ (side) : IsCompact (N side) :=
    a09.of_isClosed_subset (czr side) (subset_univ _)
  have hsep := rrf ha hab hb geometry
  have adq (i j : Bool) (hij : i ≠ j) : N i ∩ N j ⊆ frontier (N i) := by
    intro x hx
    rw [(czr i).frontier_eq]
    refine ⟨hx.1, ?_⟩
    have hi : i = !j := Bool.eq_not_of_ne hij
    rw [hi]
    exact hsep j hx.2
  let f : ∀ side, C(N side, X0) := fun side =>
    ⟨fun x => g side x, (g side).continuous.comp continuous_subtype_val⟩
  have hf (side) : aa8 e d
      (⟨fun x : N side => (⟨f side x, mem_univ _⟩ : (univ : Set X0)),
        by fun_prop⟩ : C(N side, (univ : Set X0))) := by
    by_cases hne : (N side).Nonempty
    · exact (hg side).rsH (geometry.aHW side).1
        (iYJ side) hne (subset_univ _)
    · refine ⟨(geometry.aHW side).1, (hg side).ciT, isOpen_univ, ?_⟩
      intro x
      exact False.elim (hne ⟨x, x.property⟩)
  let J : ∀ side, (⟨fun x : N side => q5 eta x,
      by fun_prop⟩ : C(N side, X0)).HomotopyRel (f side)
      ((Subtype.val : N side → X0) ⁻¹' frontier (N side)) := fun side =>
    { toFun := fun z => JH side (z.1, (z.2 : X0))
      continuous_toFun := (JH side).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun x => (JH side).map_zero_left x
      map_one_left := fun x => (JH side).map_one_left x
      prop' := fun t x hx => (JH side).prop t x hx.2 }
  obtain ⟨Gmap, a6r, na8, _, G, _⟩ := rsn
    (q5 eta) jh.rso N czr adq f hf J
  have kqf (side : Bool) (x : X0) (hx : x ∈ N side) : Gmap x = g side x :=
    na8 side ⟨x, hx⟩
  have hlocal (side : Bool) : IsLocallyInjective (fun x : N side => Gmap x) := by
    have heq : (fun x : N side => Gmap x) = (fun x : N side => g side x) :=
      funext (fun x => kqf side x x.property)
    rw [heq]
    exact hinj side
  have hmark : EqOn Gmap (q5 oF) (frontier (N false)) := by
    intro x hx
    exact (kqf false x ((czr false).frontier_subset hx)).trans (nT false hx)
  let phase : C(X0, C0) := ⟨fun x => (Q0 x).1.2, by fun_prop⟩
  have hopen : IsOpenMap phase := isOpenMap_snd.comp (isOpenMap_fst.comp (Q0).isOpenMap)
  have hq : phase.comp (q5 oF) = wM oF := by
    ext x
    exact (bnI oF x).symm
  have bYx : IsClosed R := hcover ▸ isClosed_iUnion_of_finite czr
  have hall := rsE
    (oF := oF) a6r.rst bYx phase hopen hab
    (show b < a + p by linarith)
  dsimp only at hall
  rw [hq, bRj] at hall
  have egs := hall (geometry.aHW false).1 hmark (fun side x hx => by
    change (Q0 (Gmap x)).1.2 ∈ _
    rw [kqf side x hx]
    exact (hrange side x hx).2) hlocal
  refine ⟨Gmap, a6r, egs, ?_, ?_⟩
  · intro x hx
    obtain ⟨side, hs⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    rw [kqf side x hs]
    exact (hrange side x hs).1
  · refine ⟨{ G.toHomotopy with prop' := ?_ }⟩
    intro t x hx
    apply G.prop t x
    intro hi
    obtain ⟨side, hs⟩ := mem_iUnion.mp hi
    exact hx (interior_mono inter_subset_left hs)
theorem d0p.ab5T
    {ι κ E : Type*} [Qb E]
    {e : ι → Qa X0 V3} {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)} {R : Set X0} {alpha beta : ℝ}
    (data : d0p e d phi R alpha beta)
    (hab : alpha < beta) (oT : beta < alpha + p)
    {K : Set E} (hK : Qd K) {r : ℝ} (hr : 0 ≤ r) (c0 : E × ℝ → X0)
    (hc0 : ContinuousOn c0 (K ×ˢ Icc (-r) r))
    (hi0 : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c0 z))
    (hzero : c0 '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, (Q0 (q5 phi (c0 (x, 0)))).1 = g x) :
    ∃ g : C(X0, X0),
      aa8 e d
        (⟨fun x : (univ : Set X0) => (⟨g x, mem_univ _⟩ : (univ : Set X0)),
          by fun_prop⟩ : C((univ : Set X0), (univ : Set X0))) ∧
      IsLocallyInjective (fun x : R => g x) ∧
      (∀ x ∈ R, (Q0 (g x)).2 ∈ AddCircle.nV p alpha beta) ∧
      Nonempty ((q5 phi).HomotopyRel g (interior R)ᶜ) := by
  obtain ⟨a, ha, b, hb, oF, eta, _, jh, _, ⟨d0q⟩, _, _, _, geometry, rP⟩ :=
    data.ab5O hd hab oT hK hr c0 hc0 hi0 hzero g hg ad7
  have i1d : a < b := by linarith [ha.2, hb.1]
  have fyt : b < a + p := by linarith [ha.1, hb.2]
  have na7 : ∀ side : Bool,
      let N := R ∩ wM oF ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      ∃ g : C(X0, X0),
        aa8 e d
          (⟨fun x : (univ : Set X0) => (⟨g x, mem_univ _⟩ : (univ : Set X0)),
            by fun_prop⟩ : C((univ : Set X0), (univ : Set X0))) ∧
        IsLocallyInjective (fun x : N => g x) ∧
        (∀ x ∈ N, (Q0 (g x)).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (g x)).1.2 ∈ AddCircle.nV p
            (if side then b else a) (if side then a + p else b)) ∧
        Nonempty ((q5 eta).HomotopyRel g (interior N)ᶜ) ∧
        EqOn g (q5 oF) (frontier N) := by
    intro side N
    obtain ⟨u, hu, v, hv, terminal, psi, _, _, _, apq,
      _, _, ⟨eEz⟩, nT, hunion, pasted⟩ := rP side
    have apj : cFe e N psi u v := by
      constructor
      · intro side
        dsimp only
        rw [apq]
        exact terminal.geometry.aHW side
      · intro theta lX
        rw [apq]
        exact terminal.geometry.groups theta lX
    have ab6e : (if side then b else a) < (if side then a + p else b) := by
      cases side <;> dsimp <;> linarith
    have ab6f : (if side then a + p else b) < (if side then b else a) + p := by
      cases side <;> dsimp <;> linarith
    obtain ⟨g, hg, hinj, _, kqg, dWN, _⟩ := pasted.na6
      (show 0 < u by linarith [hu.1]) (show u < v by linarith [hu.2, hv.1])
      (show v < p by linarith [hv.2]) ab6e ab6f hab oT apj hunion
    refine ⟨g, hg, hinj, ?_, ⟨eEz.trans kqg⟩, ?_⟩
    · intro x hx
      have h1 : kqg (1, x) = g x := kqg.map_one_left x
      exact Eq.mp (congrArg (fun y : X0 =>
        (Q0 y).2 ∈ AddCircle.nV p alpha beta ∧
        (Q0 y).1.2 ∈ AddCircle.nV p
          (if side then b else a) (if side then a + p else b)) h1) (dWN 1 x hx)
    · intro x hx
      exact (kqg.fst_eq_snd hx.2).symm.trans (nT hx)
  obtain ⟨g, hg, hinj, fO, ⟨G⟩⟩ := ab6d jh
    geometry (show 0 < a by linarith [ha.1]) i1d
      (show b < p by linarith [hb.2]) na7
  exact ⟨g, hg, hinj, fO, ⟨d0q.trans G⟩⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
def bzp (a : ℝ) : E →ᴬ[ℝ] E :=
  (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
    (a • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
@[simp] theorem gbn (a : ℝ) (p : E) : bzp a p=(p.1,a*p.2) := rfl
theorem acj8 {a : ℝ} (ha : 0 < a) :
    MapsTo (bzp a) (Rim ×ˢ I) (Rim ×ˢ Icc (-a) a) := by
  intro p hp
  rw [gbn]
  exact ⟨hp.1,by constructor <;> nlinarith [hp.2.1,hp.2.2]⟩
theorem acj9 {a : ℝ} (ha : 0 < a) :
    bzp a '' (Rim ×ˢ Ioo (-1 : ℝ) 1) = Rim ×ˢ Ioo (-a) a := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    rw [gbn]
    exact ⟨hq.1,by constructor <;> nlinarith [hq.2.1,hq.2.2]⟩
  · intro hp
    refine ⟨(p.1,p.2/a),⟨hp.1,?_,?_⟩,?_⟩
    · apply (lt_div_iff₀ ha).mpr
      linarith [hp.2.1]
    · apply (div_lt_iff₀ ha).mpr
      simpa using hp.2.2
    · simp [mul_div_cancel₀ _ ha.ne']
theorem reh
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Q : Set X} {j : V2 → X}
    {F : E → X} (hF : e5 e F (Rim ×ˢ I))
    (hi : InjOn F (Rim ×ˢ I)) (hQ : MapsTo F (Rim ×ˢ I) (frontier Q))
    (hc : ∀ z ∈ Rim, F (z,0)=j z)
    (ho : IsOpen ((Subtype.val : frontier Q → X) ⁻¹' (F '' (Rim ×ˢ Ioo (-1 : ℝ) 1))))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    e5 e (F ∘ bzp a) (Rim ×ˢ I) ∧
      InjOn (F ∘ bzp a) (Rim ×ˢ I) ∧
      MapsTo (F ∘ bzp a) (Rim ×ˢ I) (frontier Q) ∧
      (∀ z ∈ Rim, (F ∘ bzp a) (z,0)=j z) ∧
      IsOpen ((Subtype.val : frontier Q → X) ⁻¹'
        ((F ∘ bzp a) '' (Rim ×ˢ Ioo (-1 : ℝ) 1))) := by
  have hmap : MapsTo (bzp a) (Rim ×ˢ I) (Rim ×ˢ I) := by
    intro p hp
    have hh := acj8 ha hp
    exact ⟨hh.1,by constructor <;> linarith [hh.2.1,hh.2.2]⟩
  obtain ⟨K,hK,hKs⟩ := dvh (show (-1 : ℝ) < 1 by norm_num)
  have jg : fF (bzp a) K.space :=
    ⟨K,hK,rfl,K.wY (bzp a)⟩
  refine ⟨?_,?_,hQ.comp hmap,?_,?_⟩
  · have h := hF.afH K hK jg
      (fun _ hp => hmap (hKs.subset hp))
    simpa only [hKs,Function.comp_def] using h
  · intro p hp q hq heq
    have hh := hi (hmap hp) (hmap hq) heq
    simp only [gbn] at hh
    apply Prod.ext
    · have ht := congrArg Prod.fst hh
      exact ht
    · have ht := congrArg Prod.snd hh
      exact (mul_left_cancel₀ ha.ne') ht
  · intro z hz
    simpa using hc z hz
  · rw [image_comp,acj9 ha]
    exact Set.InjOn.rpZ (isCompact_sphere (0 : V2) 1)
      hi hF.continuousOn ho ha1
theorem acka
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set (ℝ × ℝ)} {f₀ f₁ : (ℝ × ℝ) → X}
    (U : af0 e R W S T C D f₀ f₁)
    (r δ a t₀ t₁ s t : ℝ) (side b o : Bool) :
    aIW U r δ t₀ t₁ side b (sign o*(a*s/2),t) =
      aIW U r (δ*a/2) t₀ t₁ side b (sign o*s,t) := by
  simp only [aIW,Function.comp_apply,cM5]
  apply congrArg (a2n U r (b,if side then !b else b))
  apply Prod.ext
  · ring
  · rfl
end PoincareMT.aY.dO.Annuli.aqN
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Topology
namespace PoincareMT.aY.dO.Annuli.cqa
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
local notation "I" => Icc (0 : ℝ) 1
theorem acn9
    {X : Type*} [Qb X] {R B D₀ D₁ : Set X}
    (hB : IsClosed B) (hBR : B ⊆ R)
    {k a : P2 × ℝ → X}
    (hi : InjOn k (Disk ×ˢ I)) (himage : k '' (Disk ×ˢ I) = B)
    (aT9 : EqOn k a (Rim ×ˢ I))
    (acR : k '' (Disk ×ˢ {(0 : ℝ)}) = D₀)
    (htop : ∀ p ∈ Disk ×ˢ I, k p ∈ D₁ ↔ p.2 = 1)
    (kH : ∀ p ∈ Disk ×ˢ I, k p ∈ a '' (Rim ×ˢ I) ↔ p.1 ∈ Rim)
    (fq : frontier B = a '' (Rim ×ˢ I) ∪ (D₀ ∪ D₁))
    (e5r : D₀ ⊆ frontier R) (e5s : D₁ ⊆ frontier R)
    (dhm : ∀ z ∈ Rim, ∀ t ∈ I, a (z, t) ∈ frontier R ↔ t = 0 ∨ t = 1)
    {z : P2} (hz : z ∈ Disk) {t : ℝ} (ht : t ∈ I) :
    k (z, t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hx
    have hxB : k (z, t) ∈ B := himage.subset ⟨(z, t), ⟨hz, ht⟩, rfl⟩
    have ag8 : k (z, t) ∈ frontier B := by
      exact ⟨hB.closure_eq.symm ▸ hxB,
        fun h => hx.2 (interior_mono hBR h)⟩
    rcases fq.subset ag8 with ha | hd | hd
    · have hzr := (kH _ ⟨hz, ht⟩).mp ha
      exact (dhm z hzr t ht).mp ((aT9 ⟨hzr, ht⟩) ▸ hx)
    · obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, hws⟩ := acR.symm.subset hd
      have hs0 : s = 0 := hs
      subst s
      exact Or.inl (congrArg Prod.snd (hi ⟨hz, ht⟩ ⟨hw, by norm_num⟩ hws.symm))
    · exact Or.inr ((htop _ ⟨hz, ht⟩).mp hd)
  · rintro (rfl | rfl)
    · exact e5r (acR.subset ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩)
    · exact e5s ((htop _ ⟨hz, ht⟩).mpr rfl)
end PoincareMT.aY.dO.Annuli.cqa
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open aht aht.aAr aqN aef bgt
open bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem ryR
    {E X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qd R) (he : j3 e R)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {r w : ℝ} (hw : 0 < w) (hr1 : r < 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w / ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w / ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (hopen : ∀ b v, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P b).map '' (Disk ×ˢ Ioo (-v) v))))
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (i2l : K.aiu = 0)
    (H : K.space ≃ₜ connectedComponentIn (frontier R) (U.map ((0,0),t)))
    (a : E → X) (ha : e5 e a K.space)
    (axv : ∀ x : K.space, a x = (H x : X)) :
    ∃ B L : SimplicialComplex ℝ E, B.faces.Finite ∧ L ≤ B ∧
      c8 P2 B.space L.space ∧
      e5 e a B.space ∧ InjOn a B.space ∧
      a '' B.space = connectedComponentIn (frontier R) (U.map ((0,0),t)) \
        b3R U r P t ∧
      a '' L.space = ⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {(t : ℝ)}) := by
  classical
  have hclosed (b : Bool) : (P b).wR ⊆ (P b).map '' (Disk ×ˢ J) := by
    apply image_mono
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have aKY := hdis.mono (hclosed false) (hclosed true)
  obtain ⟨M,N,hM,hMK,hNM,hNs,_,i2m⟩ :=
    acnc U hR he lV hw hr1.le
      P F ρ hρ hρr hwρ hmark amI ahi aKY t ht K hK H a ha axv
  obtain ⟨b3d,cWH,acnh⟩ := hMK.acni hK hM hpure k9 abz
  have fY4 (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨u,_,hu,hsu⟩ := hpure s hs
    exact (Finset.card_le_card hsu).trans_eq hu
  have acnj (s : Finset E) (hs : s ∈ M.faces) : s.card ≤ 3 := by
    obtain ⟨u,_,hu,hsu⟩ := b3d s hs
    exact (Finset.card_le_card hsu).trans_eq hu
  have acnk : M.aiu = 0 :=
    (M.gS9 K hM hK acnj fY4 hMK.aaN).trans i2l
  let Z := connectedComponentIn (frontier R) (U.map ((0,0),t))
  let O : Set Z := (Subtype.val : Z → X) ⁻¹' b3R U r P t
  let H' : M.space ≃ₜ Z := (Homeomorph.setCongr hMK.aaN).trans H
  have haM : e5 e a M.space := hMK.aaN.symm ▸ ha
  have haMv (x : M.space) : a x = (H' x : X) := axv ⟨x,hMK.aaN.subset x.property⟩
  have fko : N.space = M.space ∩ a ⁻¹'
      (⋃ i, range (fun z => a0g U P r i (z,t))) := by
    rw [hMK.aaN]
    exact hNs
  obtain ⟨hO,hclosure,hinterior,afW,_⟩ := acnm
    U hR he hw hr1 P F ρ hρ hρr hwρ hmark amI ahi hdis hopen aDj t ht
  have himage : (Subtype.val : Z → X) '' Oᶜ = Z \ b3R U r P t := by
    ext x
    exact ⟨fun ⟨z,hz,heq⟩ => heq ▸ ⟨z.property,hz⟩,
      fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
  have hconn := acnn U hR he hw hr1 P F ρ hρ hρr hwρ
    hmark amI ahi hdis hopen aDj t ht
  rw [← himage] at hconn
  have c7w : IsConnected Oᶜ :=
    ⟨Set.image_nonempty.mp hconn.nonempty,IsInducing.subtypeVal.isPreconnected_image.mp hconn.isPreconnected⟩
  obtain ⟨c,γ,hc,hci,_,hγ,hcA⟩ := ryS U hR he hw hr1.le
    P F ρ hρ hρr hwρ hmark amI ahi aKY t ht
  have hcZ : MapsTo c Rim Z := fun z hz => (hγ ⟨z,hz⟩) ▸ (γ ⟨z,hz⟩).property
  obtain ⟨hball,hapl,hai,aM5,dhm,_⟩ := acm4 lV
    M N hM hNM b3d cWH acnh acnk i2m H' a haM haMv O hO c7w
    fko hclosure (by rw [hclosure]; exact hinterior)
    (by rw [hclosure]; exact afW) c hc hci hcZ hcA
  exact ⟨M.auK N,N ⊓ M.auK N,
    M.gSJ N hM,inf_le_right,hball,hapl,hai,
    aM5.trans himage,dhm⟩
end PoincareMT.aY.dO.Annuli.bw8
end
