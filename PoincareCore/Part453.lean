/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Metrizable.Uniformity
import PoincareCore.Part452
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => IsCompact
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => MeasurableSpace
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
variable {n m : ℕ} {M : Type*} [Qc M] [CompactSpace M] [T2Space M]
  [Qe (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "T" => a6B
theorem ugT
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
    (hB : Continuous B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hsymm : ∀ q v w, B q v w = B q w v) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : Q.charts.Point) (v : E),
      v ∈ range (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : Qf (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ W : ah9 (n := (n + 1) + 1) e axK
          (anB Q q0 ∘ ad9) (anB Q q1 ∘ agM)
          H0 H1 (c9 / circumference) degree,
        A.annulus.anI B modulus ≤ W.annulus.anI B s) :
    ∃ U : aW → Q.charts.Point,
      ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 U pJ ∧
      EqOn U A.annulus.map S ∧
      (∀ y ∈ Icc (0 : ℝ) 1,
        U (g8 c9 y) = U (g8 0 y)) ∧
      (∀ x ∈ Icc (0 : ℝ) c9,
        U (g8 x 0) = anB Q q0 (ad9 (A.arz x))) ∧
      ∀ x ∈ Icc (0 : ℝ) c9,
        U (g8 x 1) = anB Q q1 (agM (A.aBB x)) := by
  let c0 := (anB Q q0 ∘ ad9) ∘ A.arz
  let c1 := (anB Q q1 ∘ agM) ∘ A.aBB
  let f := csJ A.annulus.map c0 c1
  have hf := ovt P Q time ad9 agM
    axj aTx hp0 hp1 a5p bku q0 q1 he hei yA bb9 A hA hH0 hH1
    dyF eMO g LC B hB hb hsymm hpos hC atg hdiag hmod ai4
  obtain ⟨V, hV, dxw, hV0, hV1, -⟩ :=
    ovy P Q time ad9 agM
      axj aTx hp0 hp1 a5p bku q0 q1 he hei yA bb9 A hH0 hH1
      dyF eMO g LC B hB hb hsymm hpos hC atg hdiag hmod ai4
  have hfint : EqOn f A.annulus.map S := by
    intro p hp
    have hc := (aZJ p).mp hp
    exact h6X _ _ _ ⟨hc.2.2.1, hc.2.2.2⟩
  have dAp : f =ᵐ[volume.restrict S] A.annulus.map :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hp => hfint hp
  have alH : f ∘ T =ᵐ[volume.restrict S] A.annulus.map ∘ T :=
    eq5.quasiMeasurePreserving.ae dAp
  have hVf : V =ᵐ[volume.restrict S] f ∘ T := dxw.trans alH.symm
  have hleft := ovE hf.continuousOn hV.continuousOn hVf
  have hright := ovF hf.continuousOn hV.continuousOn hVf
  have hc0 : Function.Periodic c0 c9 := by
    intro x
    change anB Q q0 (ad9 (A.arz (x + c9))) =
      anB Q q0 (ad9 (A.arz x))
    rw [A.cQr, hp0]
  have hc1 : Function.Periodic c1 c9 := by
    intro x
    change anB Q q1 (agM (A.aBB (x + c9))) =
      anB Q q1 (agM (A.aBB x))
    rw [A.cQs, hp1]
  refine ⟨cZV f V,
    ovG hf hV hleft hright, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hc := (aZJ p).mp hp
    exact (juL f V ⟨hc.1, hc.2.1⟩).trans (hfint hp)
  · intro y _
    exact (h6Y f V y).2.trans
      (h6Y f V y).1.symm
  · exact ovH f V c0 hc0 0
      (k7O _ _ _) hV0
  · exact ovH f V c1 hc1 1
      (ovI _ _ _) hV1
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Strip" => Set.preimage (fun p : Plane => p 1) (Ioo (0 : ℝ) 1)
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qe (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem ugs
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (hc0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 c0)
    (hc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 c1) {eps : ℝ} (oQ : 0 < eps) :
    ∃ r : ℝ, 0 < r ∧ ∃ aie ajd : aZI,
      ContDiff ℝ 1 aie.map ∧ ContDiff ℝ 1 ajd.map ∧
      StrictMono aie.map ∧ StrictMono ajd.map ∧
      (∀ x : ℝ, 0 < deriv aie.map x) ∧ (∀ x : ℝ, 0 < deriv ajd.map x) ∧
      ∃ B : agw g (c0 ∘ aie.map) (c1 ∘ ajd.map),
        ContMDiffOn (𝓡 2) (𝓡 n) 1 B.map Strip ∧
        IntegrableOn (fun p => (r * xZ g B.map p 0 0 +
          r⁻¹ * xZ g B.map p 1 1) / 2) pJ ∧
        cav g B r < A.area + eps := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qb ℝ (Fin n)) M
  let : R1Space M := T2Space.r1Space
  let : RegularSpace M := RegularSpace.of_hasBasis
    isCompact_isClosed_basis_nhds (fun _ _ ⟨_, _, h⟩ => h)
  let : T3Space M := ⟨⟩
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qb ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨G, hG, hG0, hG1, -, hGA⟩ :=
    ukM A hc0 hc1 (half_pos oQ)
  have hO : IsOpen {p : Plane | p ≠ 0} := isOpen_ne
  have hKO : a2T ⁻¹' Ici (0 : ℝ) ⊆ {p : Plane | p ≠ 0} := by
    intro p hp
    have hnorm := ((dPU p).mp hp).1
    exact norm_pos_iff.mp (zero_lt_one.trans_le hnorm)
  have hzero : (fun x => G (afM (1, x / c9))) = c0 := funext hG0
  have hone : (fun x => G (afM (2, x / c9))) = c1 := funext hG1
  have guq := ukN
    g G hO hKO hG (eps / 2) (half_pos oQ)
  rw [hzero, hone] at guq
  obtain ⟨r, hr, aie, ajd, hs0, hs1, hm0, hm1, hd0, hd1, B, hB, hBI, hBE⟩ := guq
  exact ⟨r, hr, aie, ajd, hs0, hs1, hm0, hm1, hd0, hd1, B, hB, hBI, by linarith⟩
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
private theorem oGR
    (F : Qa Plane d6)
    (b c : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (aGe : convexHull ℝ (range c) ⊆ convexHull ℝ (range b)) :
    (F '' convexHull ℝ (range c)) ∩ (F '' frontier (convexHull ℝ (range b))) ⊆
      F '' frontier (convexHull ℝ (range c)) := by
  rintro x ⟨⟨z, hz, hzx⟩, ⟨w, hw, hwx⟩⟩
  have c0c : w ∈ F.source :=
    hsource (((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset hw)
  have hzw := F.injOn (hsource (aGe hz)) c0c (hzx.trans hwx.symm)
  refine ⟨z, ⟨subset_closure hz, ?_⟩, hzx⟩
  intro hzi
  exact (hzw.symm ▸ hw).2 (interior_mono aGe hzi)
private theorem oGS
    (F : Qa Plane d6)
    (b c : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (aGe : convexHull ℝ (range c) ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    ∃ k : Fin 3,
      (F '' convexHull ℝ (range c)) ∩
          (F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) ⊆
        F '' affineSegment ℝ (c (k.succAbove 0)) (c (k.succAbove 1)) := by
  have kH : ∀ k : Fin 3, 0 ≤ b.coord i (c k) := by
    intro k
    have h := aGe (subset_convexHull ℝ _ (mem_range_self k))
    rw [b.convexHull_eq_nonneg_coord] at h
    exact h i
  have hzero : affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) ⊆
      {z | b.coord i z = 0} := by
    rw [affineSegment_eq_segment, segment_eq_image_lineMap]
    rintro z ⟨t, _, rfl⟩
    rw [mem_ofPred_eq, AffineMap.apply_lineMap]
    simp only [b.coord_apply_ne (Ne.symm (Fin.succAbove_ne i 0)),
      b.coord_apply_ne (Ne.symm (Fin.succAbove_ne i 1)), AffineMap.lineMap_same_apply]
  obtain ⟨k, hk⟩ := lfO c (b.coord i) (b.surjective_coord i)
    (Or.inl kH)
  refine ⟨k, ?_⟩
  rintro x ⟨⟨z, hz, hzx⟩, ⟨w, hw, hwx⟩⟩
  have hzw := F.injOn (hsource (aGe hz))
    (hsource (Euler.fe1 b i hw)) (hzx.trans hwx.symm)
  exact ⟨z, hk ⟨hz, hzero (hzw.symm ▸ hw)⟩, hzx⟩
private theorem oGT
    (F : Qa Plane d6)
    (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    {a d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) '' uIcc a d ⊆
      F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
  rw [image_comp, ← Euler.b9v]
  apply image_mono (image_mono ?_)
  exact fun _ ht => ⟨(le_min ha.1 hd.1).trans ht.1, ht.2.trans (max_le ha.2 hd.2)⟩
theorem jxR
    (F G : Qa Plane d6)
    (b c d e : AffineBasis (Fin 3) ℝ Plane)
    (hF : convexHull ℝ (range b) ⊆ F.source)
    (hG : convexHull ℝ (range c) ⊆ G.source)
    (hd : convexHull ℝ (range d) ⊆ convexHull ℝ (range b))
    (he : convexHull ℝ (range e) ⊆ convexHull ℝ (range c))
    (aXV : aqX F G b c) :
    aqX F G d e := by
  have hFd : F '' convexHull ℝ (range d) ⊆ F '' convexHull ℝ (range b) := image_mono hd
  have hGe : G '' convexHull ℝ (range e) ⊆ G '' convexHull ℝ (range c) := image_mono he
  have uLz := ((finite_range d).isCompact_convexHull ℝ).image_of_continuousOn
    (F.continuousOn.mono (hd.trans hF))
  have uLA := ((finite_range e).isCompact_convexHull ℝ).image_of_continuousOn
    (G.continuousOn.mono (he.trans hG))
  cases aXV with
  | disjoint h =>
    exact aqX.disjoint (h.mono hFd hGe)
  | point q hqF hqG hq =>
    by_cases hne : ((F '' convexHull ℝ (range d)) ∩ (G '' convexHull ℝ (range e))).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hxq := mem_singleton_iff.mp (hq ⟨hFd hx.1, hGe hx.2⟩)
      apply aqX.point q
      · exact oGR F b d hF hd ⟨hxq ▸ hx.1, hqF⟩
      · exact oGR G c e hG he ⟨hxq ▸ hx.2, hqG⟩
      · exact fun z hz => hq ⟨hFd hz.1, hGe hz.2⟩
    · exact aqX.disjoint
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne))
  | dAT i j a s a' s' ha hs ha' hs' oGU oGV =>
    let H := (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c))
    let A := (F '' convexHull ℝ (range d)) ∩ H
    let B := (G '' convexHull ℝ (range e)) ∩ H
    have cZe : Qd H :=
      (((finite_range b).isCompact_convexHull ℝ).image_of_continuousOn
        (F.continuousOn.mono hF)).inter
        (((finite_range c).isCompact_convexHull ℝ).image_of_continuousOn
          (G.continuousOn.mono hG))
    have lfP : H ⊆ F '' affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
      dsimp only [H]
      rw [oGU]
      exact oGT F b i ha hs
    have uLB : H ⊆ G '' affineSegment ℝ (c (j.succAbove 0)) (c (j.succAbove 1)) := by
      dsimp only [H]
      rw [oGV]
      exact oGT G c j ha' hs'
    have lfM : IsPreconnected A := by
      dsimp only [A, H]
      rw [oGU]
      exact oGQ F b d hF hd i ha hs
    have lfN : IsPreconnected B := by
      dsimp only [B, H]
      rw [oGV]
      exact oGQ G c e hG he j ha' hs'
    have bLc : (F '' convexHull ℝ (range d)) ∩ (G '' convexHull ℝ (range e)) = A ∩ B := by
      ext x
      constructor
      · intro hx
        have hxH : x ∈ H := ⟨hFd hx.1, hGe hx.2⟩
        exact ⟨⟨hx.1, hxH⟩, ⟨hx.2, hxH⟩⟩
      · exact fun hx => ⟨hx.1.1, hx.2.1⟩
    have hconnected : IsPreconnected ((F '' convexHull ℝ (range d)) ∩
        (G '' convexHull ℝ (range e))) := by
      rw [bLc]
      exact uLy F b hF i
        (uLz.inter cZe) (uLA.inter cZe)
        lfM lfN (inter_subset_right.trans lfP)
        (inter_subset_right.trans lfP)
    obtain ⟨k, hk⟩ := oGS F b d hF hd i
    obtain ⟨l, hl⟩ := oGS G c e hG he j
    apply aqX.jxS F G d e
      (hd.trans hF) (he.trans hG) hconnected k l
    · exact fun x hx => hk ⟨hx.1, lfP ⟨hFd hx.1, hGe hx.2⟩⟩
    · exact fun x hx => hl ⟨hx.2, uLB ⟨hFd hx.1, hGe hx.2⟩⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory MeasureTheory.Measure InnerProductGeometry
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem uIq
    (g : RiemannianMetric 2 d6) (q : d6) :
    ∃ L : d6 ≃ₗ[ℝ] ℂ,
      ∀ v w : d6, angle (L v) (L w) = g.agT q v w := by
  let : Bundle.RiemannianBundle (Qf (𝓡 2) : d6 → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qf (𝓡 2) q) = 2 :=
    finrank_euclideanSpace_fin
  let b := (g.orthonormalBasis q).reindex (finCongr hd)
  let E := b.repr.trans Complex.orthonormalBasisOneI.repr.symm
  refine ⟨E.toLinearEquiv, ?_⟩
  intro v w
  exact (E.toLinearIsometry.angle_map v w).trans
    (jl4 g q v w).symm
theorem lcn
    {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 d6) (q : d6)
    (x y : I → d6) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hangle : ∀ i, g.agT q (x i) (y i) ∈ Ioo (0 : ℝ) Real.pi)
    (asY : ∀ᵐ w : d6, ∃! i, ∃ a c : ℝ,
      0 < a ∧ 0 < c ∧ w = a • x i + c • y i) :
    (∑ i, g.agT q (x i) (y i)) = 2 * Real.pi := by
  obtain ⟨L, oFK⟩ := uIq g q
  let E : d6 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let T : ℂ ≃L[ℝ] ℂ := L.symm.toContinuousLinearEquiv.trans E.toContinuousLinearEquiv
  have hT : QuasiMeasurePreserving T volume volume :=
    LinearMap.quasiMeasurePreserving volume T.toLinearEquiv.toLinearMap
      T.toLinearEquiv.isUnit_det'.ne_zero
  have bs7 : QuasiMeasurePreserving (fun z : ℂ => L.symm z) volume volume := by
    have hE : MeasurePreserving E.symm volume volume :=
      Complex.orthonormalBasisOneI.measurePreserving_repr
    have h := hE.quasiMeasurePreserving.comp hT
    have hfun : E.symm ∘ T = fun z : ℂ => L.symm z := by
      funext z
      exact E.symm_apply_apply (L.symm z)
    rw [hfun] at h
    convert h using 1
  have hcone (z : ℂ) (i : I) :
      (∃ a c : ℝ, 0 < a ∧ 0 < c ∧ L.symm z = a • x i + c • y i) ↔
      ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • L (x i) + c • L (y i) := by
    constructor
    · rintro ⟨a, c, ha, hc, heq⟩
      refine ⟨a, c, ha, hc, ?_⟩
      have h := congrArg L heq
      simpa only [L.apply_symm_apply, map_add, map_smul] using h
    · rintro ⟨a, c, ha, hc, heq⟩
      refine ⟨a, c, ha, hc, ?_⟩
      rw [heq, map_add, map_smul, map_smul, L.symm_apply_apply, L.symm_apply_apply]
  have bKX : ∀ᵐ z : ℂ, ∃! i, ∃ a c : ℝ,
      0 < a ∧ 0 < c ∧ z = a • L (x i) + c • L (y i) := by
    filter_upwards [bs7.ae asY] with z hz
    simpa only [hcone] using hz
  have hsum := uIr (fun i => L (x i)) (fun i => L (y i))
    (fun i h => hx i (L.injective (h.trans L.map_zero.symm)))
    (fun i h => hy i (L.injective (h.trans L.map_zero.symm)))
    (fun i => by simpa only [oFK] using hangle i) bKX
  simpa only [oFK] using hsum
theorem uIs
    {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 d6)
    (F : I → Qa d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (cW : ∀ i j, i ≠ j →
      (F i '' convexHull ℝ (range (b i))) ∩ (F j '' convexHull ℝ (range (b j))) ⊆
        frontier (F i '' convexHull ℝ (range (b i))))
    (q : d6) (agu : ∀ i, F i (b i 0) = q)
    (hq : q ∈ interior (⋃ i, F i '' convexHull ℝ (range (b i)))) :
    (∑ i, au8 g (F i) (b i) 0) = 2 * Real.pi := by
  let x (i : I) : d6 := anp (F i) (b i) 0 1
  let y (i : I) : d6 := anp (F i) (b i) 0 2
  have hangle (i : I) : g.agT q (x i) (y i) =
      au8 g (F i) (b i) 0 := by
    change g.agT q (x i) (y i) = g.agT (F i (b i 0)) (x i) (y i)
    exact congrArg (fun p : d6 => g.agT p (x i) (y i)) (agu i).symm
  have hmem (i : I) : q ∈ F i '' convexHull ℝ (range (b i)) :=
    ⟨b i 0, subset_convexHull ℝ _ (mem_range_self 0), agu i⟩
  have hcone (i : I) (w : d6) :
      (∀ k, (b i).coord k ((F i).symm q) = 0 →
        0 < fderiv ℝ (fun z => (b i).coord k ((F i).symm z)) q w) ↔
      ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i := by
    have h := lcG (F i) (b i) (hF i) (hFi i)
      (hsource i) w
    rw [agu] at h
    simpa only [x, y, bzY _ _ (hF i) (hsource i),
      mfderiv_eq_fderiv, TangentSpace] using h
  have asY : ∀ᵐ w : d6, ∃! i, ∃ a c : ℝ,
      0 < a ∧ 0 < c ∧ w = a • x i + c • y i := by
    filter_upwards [uIt F b hF hFi hsource cW hq]
      with w hw
    simpa only [hmem, true_and, hcone] using hw
  have hsum := lcn g q x y
    (fun i => cPg (F i) (b i) (hF i) (hFi i) (hsource i)
      (by decide : (0 : Fin 3) ≠ 1))
    (fun i => cPg (F i) (b i) (hF i) (hFi i) (hsource i)
      (by decide : (0 : Fin 3) ≠ 2))
    (fun i => by
      rw [hangle]
      exact jlm g (F i) (b i) (hF i) (hFi i) (hsource i) 0)
    asY
  simpa only [hangle] using hsum
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
open PoincareMT.Topology.Surface
namespace PoincareMT
structure bWH where
  frame : (ℝ × ℝ) ≃L[ℝ] d6
  graph : ℝ → ℝ
  left : ℝ
  right : ℝ
  left_direction : ℝ × ℝ
  right_direction : ℝ × ℝ
  cfV : ℝ
  cfW : ℝ
  rE : ajc
    (m8.trans frame).toHomeomorph.toOpenPartialHomeomorph
    graph left right left_direction.1 left_direction.2 right_direction.1 right_direction.2
    cfV cfW
namespace bWH
def bx6 {gamma : ℝ → d6} {a b : ℝ} {U : Set d6}
    (E : bWG gamma a b U) (i : Fin E.count) :
    bWH where
  frame := (E.frame i).symm
  graph := E.graph i
  left := E.parameter i (E.cut i.castSucc)
  right := E.parameter i (E.cut i.succ)
  left_direction := E.frame i (E.direction (E.cut i.castSucc))
  right_direction := E.frame i (E.direction (E.cut i.succ))
  cfV := E.length
  cfW := E.length
  rE := E.rE i
def iaB {gamma : Bool → ℝ → d6} {T b : Bool → ℝ}
    {U : Set d6} (P : daz gamma T b U) (e : Bool) :
    bWH where
  frame := P.frame e
  graph := P.graph e
  left := P.left e
  right := P.right e
  left_direction := (P.frame e).symm P.direction
  right_direction := (P.frame e).symm P.direction
  cfV := if e then P.d68 else P.cfV
  cfW := if e then P.cfW else P.d68
  rE := P.rE e
end bWH
namespace bWM
variable {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
  {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
  {C : bFA gamma sigma T S U}
  (D : bWM C b)
abbrev bPf := (Σ e : Bool, Fin (D.joined.chain e).count) ⊕ (Bool ⊕ Fin D.third.count)
def awF : D.bPf → bWH
  | .inl ⟨e, i⟩ => .bx6 (D.joined.chain e) i
  | .inr (.inl e) => .iaB D.joined.patch e
  | .inr (.inr i) => .bx6 D.third i
theorem fLN : (⋃ i, (D.awF i).rE.carrier) =
    ffh D.joined.chain D.joined.patch ∪
      ⋃ i, (D.third.rE i).carrier := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rcases i with ⟨e, i⟩ | (e | i)
    · exact Or.inl (mem_iUnion.mpr ⟨e, Or.inl (mem_iUnion.mpr ⟨i, hi⟩)⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨e, Or.inr hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  · rintro (hp | hp)
    · obtain ⟨e, hp⟩ := mem_iUnion.mp hp
      rcases hp with hp | hp
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨.inl ⟨e, i⟩, hi⟩
      · exact mem_iUnion.mpr ⟨.inr (.inl e), hp⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨.inr (.inr i), hi⟩
theorem iav (i : D.bPf) : (D.awF i).rE.carrier ⊆ D.carrier := by
  intro p hp
  have h : p ∈ ⋃ i, (D.awF i).rE.carrier := mem_iUnion.mpr ⟨i, hp⟩
  rw [D.fLN] at h
  rcases h with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
theorem iax
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) (i : D.bPf) :
    (D.awF i).rE.akz ⊆ frontier U := by
  have kN (e : Bool) : gamma e '' Icc 0 (T e) ⊆ frontier U := by
    rw [cW]
    cases e
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
  rcases i with ⟨e, i⟩ | (e | i)
  · apply ((D.joined.chain e).gv3 i).trans
    apply Subset.trans _ (kN e)
    apply image_mono
    apply Icc_subset_Icc
    · cases e
      · exact (C.radius_pos false).le
      · exact (D.joined.aJb true).1.le
    · cases e
      · exact (D.joined.aJb false).2.le
      · exact sub_le_self _ (C.radius_pos true).le
  · change (D.joined.patch.rE e).akz ⊆ _
    rw [D.joined.patch.dAN]
    cases e
    · exact (image_mono (Icc_subset_Icc (D.joined.aJb false).1.le le_rfl)).trans
        (kN false)
    · exact (image_mono (Icc_subset_Icc le_rfl (D.joined.aJb true).2.le)).trans
        (kN true)
  · apply (D.third.gv3 i).trans
    have kL : (fun t => sigma (if D.reversed then S - t else t)) '' Icc 0 S =
        sigma '' Icc 0 S := by
      cases D.reversed
      · rfl
      · change (sigma ∘ fun t => S - t) '' Icc 0 S = _
        rw [image_comp, image_const_sub_Icc]
        simp only [sub_self, sub_zero]
    apply Subset.trans (image_mono (Icc_subset_Icc (C.radius_pos _).le
      (sub_le_self _ (C.radius_pos _).le)))
    rw [kL, cW]
    exact subset_union_right
end bWM
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aFB.Positive.cJb
variable {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qh M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {delta D R epsilon C : ℝ}
  {G : a9e K S delta D R} (H : cJb G epsilon)
  (cQ : epsilon ≤ 1 / 200) (hC : 0 < C) (B : pa8 H C)
noncomputable def dTc : nJ (K.flow.metric 0) := by
  classical
  let radius : M → ℝ := B.gCP.choose
  let kappa : ℝ := B.gCP.choose_spec.choose
  have ahJ := B.gCP.choose_spec.choose_spec
  let p : akp := Classical.choice inferInstance
  exact {
    epsilon := epsilon
    epsilon_pos := H.epsilon_pos
    aBZ := cQ
    aan := C
    axN := hC
    carrier := H.carrier
    rO := H.rO
    vQ := closure G.inside
    aCB := G.gCN
    core := G.inside
    aA1 := G.fg4.nonempty
    ar6 := G.bF3.symm
    puncture := p
    aqJ := .euclidean
    aIN := Classical.choice (H.v8d p)
    connection := K.flow.connection 0
    j9 := H.a5K
    afa := H.pbg
    aoh := H.eSd
    baK := H.pbh
    al8 := H.al8
    aa4 := H.source.lK
    tZ := H.boundary
    aA0 := H.lC6
    aEz := H.aoY
    bq1 := H.pbi
    ar5 := H.aa4.symm
    a87 := H.a87
    aUy := H.aUy
    aoY := H.v8e
    aFw := H.aFw
    bdR := fun _ hx => H.bdR hx
    ahx := B.ahx
    aPT := B.aPT
    aKj := B.aKj
    aUB := B.aUB
    ajj := radius
    aOC := fun x hx => (ahJ.2 x hx).1
    a28 := fun x hx => (ahJ.2 x hx).2.1
    aZP := fun x hx => (ahJ.2 x hx).2.2.1
    boL := fun x hx => (ahJ.2 x hx).2.2.2.1
    bkV := ⟨kappa, ahJ.1, fun x hx => (ahJ.2 x hx).2.2.2.2⟩
    aND := B.aND
    aUC := B.aUC }
@[simp] theorem ae4Y : (H.dTc cQ hC B).epsilon = epsilon := rfl
@[simp] theorem ae4Z : (H.dTc cQ hC B).aan = C := rfl
@[simp] theorem ae40 : (H.dTc cQ hC B).carrier = H.carrier := rfl
@[simp] theorem ae41 : (H.dTc cQ hC B).core = G.inside := rfl
@[simp] theorem ae42 :
    (H.dTc cQ hC B).vQ = closure G.inside := rfl
@[simp] theorem ae43 :
    (H.dTc cQ hC B).connection = K.flow.connection 0 := rfl
@[simp] theorem ae44 :
    (H.dTc cQ hC B).j9 = H.a5K := rfl
@[simp] theorem ae45 :
    (H.dTc cQ hC B).tZ = H.boundary := rfl
@[simp] theorem ae46 :
    (H.dTc cQ hC B).aa4 = H.source.lK := rfl
@[simp] theorem ae47 :
    (H.dTc cQ hC B).aqJ = .euclidean := rfl
end PoincareMT.aFB.Positive.cJb
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem lqV
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) {k : ℕ} {i : ℤ}
    (hi : i ∈ (T k).chain.shape.active) :
    ((T k).chain.b9 i).carrier ⊆ (T k).aeb := by
  intro x hx
  change x ∈ (T k).iG.carrier
  rw [(T k).aCZ]
  change x ∈ ⋃ j : {j // j ∈ (T k).chain.shape.active},
    ((T k).chain.b9 j.1).carrier
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
theorem voM
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) {k : ℕ} {i : ℤ}
    (hi : i ∈ (T k).chain.shape.active) {v : ℝ}
    (hlocal : MapsTo (H.segment k).path
      (Icc (min v ((T k).list.node i).1) (max v ((T k).list.node i).1))
      ((T k).chain.b9 i).carrier) :
    MapsTo (H.segment k).path
      (Icc (min (H.segment k).lower v) (max (H.segment k).lower v))
      (T k).aeb := by
  have hiL : i ∈ (T k).list.active := by
    rw [(T k).fOP] at hi
    exact hi
  have ht := (T k).list.dRB hiL
  intro t ht'
  have hcover :
      uIcc (H.segment k).lower v ⊆
        uIcc (H.segment k).lower ((T k).list.node i).1 ∪
          uIcc ((T k).list.node i).1 v := uIcc_subset_uIcc_union_uIcc
  rcases hcover ht' with hleft | hright
  · rw [uIcc_of_le ht.1] at hleft
    exact (T k).cmc ⟨hleft.1, hleft.2.trans ht.2⟩
  · apply lqV H T hi
    apply hlocal
    change t ∈ Icc (min ((T k).list.node i).1 v)
      (max ((T k).list.node i).1 v) at hright
    simpa only [min_comm, max_comm] using hright
private theorem voN (hepsilon : epsilon ≤ (1 / 1000 : ℝ)) :
    Real.sqrt (1 + epsilon) * Real.sqrt 2 * (Real.pi + 1) ≤ (8 : ℝ) := by
  have hroot : Real.sqrt (1 + epsilon) ≤ (101 / 100 : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have htwo : Real.sqrt 2 ≤ (3 / 2 : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have ad7 := mul_le_mul hroot htwo (Real.sqrt_nonneg 2) (by norm_num)
  have hpi : Real.pi + 1 ≤ (5 : ℝ) := by linarith [Real.pi_le_four]
  have hbound := mul_le_mul ad7 hpi (by positivity) (by norm_num)
  exact hbound.trans (by norm_num)
theorem vlV
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ)
    (W : lqU H T k) (hepsilon : epsilon ≤ (1 / 1000 : ℝ))
    {i : ℤ} (hi : i ∈ (T k).chain.shape.active)
    (x : (T k).aeb)
    (hx : x.val ∈ ((T k).chain.b9 i).carrier) :
    ∃ v ∈ Icc (0 : ℝ) 1, ∃ hv : (H.segment k).path v ∈ (T k).aeb,
      MapsTo (H.segment k).path
        (Icc (min (H.segment k).lower v) (max (H.segment k).lower v))
        (T k).aeb ∧
      (H.aAj T k).edist x ⟨(H.segment k).path v, hv⟩ ≤
        ENNReal.ofReal (8 * H.baG T k i) := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  let g := (E (k + H.shift)).flow.metric (E (k + H.shift)).time
  let N := (T k).chain.b9 i
  have cak : N = ((T k).list.node i).2 := by
    dsimp only [N]
    rw [(T k).ePW]
    exact (T k).list.etE i
  obtain ⟨v, hv, hvN, _hlevel, c, _hc, d, _hd, _hvcd, _hpathcd,
    hlocal, hdist⟩ := W.eP7 i hi x.val hx
  have hvT := lqV H T hi hvN
  let y : (T k).aeb := ⟨(H.segment k).path v, hvT⟩
  have aJE : (H.aAj T k).edist x y ≤
      ENNReal.ofReal (H.baG T k i * Real.sqrt (1 + epsilon) *
        Real.sqrt 2 * (Real.pi + 1)) := by
    calc
      _ ≤ adk (H.aBk k) N.carrier x.val y.val := by
        rw [aAj, a2Z]
        exact dnx (g := H.aBk k)
          (lqV H T hi)
      _ = ENNReal.ofReal (Real.sqrt Q) * adk g N.carrier x.val y.val :=
        H.ifS k N.carrier x.val y.val
      _ ≤ ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal
          (N.scale * Real.sqrt (1 + epsilon) * Real.sqrt 2 * (Real.pi + 1)) :=
        by simpa only [mul_comm] using
          (mul_le_mul_left hdist (ENNReal.ofReal (Real.sqrt Q)))
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
        congr 1
        dsimp only [baG, Q, N] at cak ⊢
        rw [cak]
        ring
  have aUe : H.baG T k i * Real.sqrt (1 + epsilon) *
      Real.sqrt 2 * (Real.pi + 1) ≤ 8 * H.baG T k i := by
    have h := mul_le_mul_of_nonneg_left (voN hepsilon)
      (H.gyB T k i).le
    nlinarith only [h]
  refine ⟨v, hv, hvT, voM H T hi hlocal, ?_⟩
  exact aJE.trans (ENNReal.ofReal_le_ofReal aUe)
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  (H : adv E) (T : ∀ k, aqf (H.segment k))
  (aBE : ℝ)
def aJJ (k : ℕ) : TopologicalSpace.Opens (T k).aeb := by
  let g := H.aAj T k
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : (T k).aeb → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qb ℝ (Fin 3))
      (Qf (𝓡 3) : (T k).aeb → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace (T k).aeb :=
    EMetricSpace.ofRiemannianMetric (𝓡 3) (T k).aeb
  refine ⟨g.ball (H.aGj T k) aBE, ?_⟩
  change IsOpen {x | edist (H.aGj T k) x < ENNReal.ofReal aBE}
  exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
@[simp] theorem ae3b (k : ℕ) :
    (H.aJJ T aBE k : Set (T k).aeb) =
      (H.aAj T k).ball (H.aGj T k) aBE := rfl
def apK (k : ℕ) : RiemannianMetric 3 (H.aJJ T aBE k) :=
  ag0 (H.aAj T k) (H.aJJ T aBE k)
def aAk (hA : 0 < aBE) (k : ℕ) : H.aJJ T aBE k := by
  refine ⟨H.aGj T k, ?_⟩
  change (H.aAj T k).edist (H.aGj T k) (H.aGj T k) <
    ENNReal.ofReal aBE
  simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
    ENNReal.ofReal_pos.mpr hA
@[simp] theorem ae3c (hA : 0 < aBE) (k : ℕ) :
    (H.aAk T aBE hA k : (T k).aeb) = H.aGj T k := rfl
theorem oTU (hA : 0 < aBE) (k : ℕ) :
    ConnectedSpace (H.aJJ T aBE k) := by
  apply Subtype.connectedSpace
  refine ⟨⟨H.aGj T k, (H.aAk T aBE hA k).property⟩, ?_⟩
  exact (H.aAj T k).isPreconnected_ball (H.aGj T k) aBE
theorem oTV (hA : 0 < aBE) (k : ℕ)
    {r : ℝ} (hr : r ≤ aBE) :
    (H.apK T aBE k).ball (H.aAk T aBE hA k) r =
      (Subtype.val : H.aJJ T aBE k → (T k).aeb) ⁻¹'
        (H.aAj T k).ball (H.aGj T k) r := by
  apply fgC
  intro x hx
  exact hx.trans_le (ENNReal.ofReal_le_ofReal hr)
theorem vj3 (hA : 0 < aBE) (k : ℕ)
    (q : H.aJJ T aBE k) :
    (H.apK T aBE k).edist (H.aAk T aBE hA k) q =
      (H.aAj T k).edist (H.aGj T k) (q : (T k).aeb) := by
  apply le_antisymm
  · by_contra hnot
    have hlt : (H.aAj T k).edist (H.aGj T k) (q : (T k).aeb) <
        (H.apK T aBE k).edist (H.aAk T aBE hA k) q :=
      lt_of_not_ge hnot
    have hq : (H.aAj T k).edist (H.aGj T k) (q : (T k).aeb) <
        ENNReal.ofReal aBE := q.property
    obtain ⟨r, hdr, hr⟩ := exists_between (lt_min hlt hq)
    have hrA : r < ENNReal.ofReal aBE := hr.trans_le (min_le_right _ _)
    have oTW : r ≠ ⊤ := ne_top_of_lt (hrA.trans_le le_top)
    have vj4 : r.toReal < aBE := ENNReal.toReal_lt_of_lt_ofReal hrA
    have aV6 : (q : (T k).aeb) ∈
        (H.aAj T k).ball (H.aGj T k) r.toReal := by
      change (H.aAj T k).edist (H.aGj T k) (q : (T k).aeb) <
        ENNReal.ofReal r.toReal
      simpa only [ENNReal.ofReal_toReal oTW] using hdr
    have b8V : q ∈ (H.apK T aBE k).ball
        (H.aAk T aBE hA k) r.toReal := by
      rw [H.oTV T aBE hA k vj4.le]
      exact aV6
    change (H.apK T aBE k).edist
      (H.aAk T aBE hA k) q < ENNReal.ofReal r.toReal at b8V
    rw [ENNReal.ofReal_toReal oTW] at b8V
    exact (not_lt_of_ge (hr.trans_le (min_le_left _ _)).le) b8V
  · rw [apK, a2Z]
    exact RiemannianMetric.bqQ (H.aAj T k)
      (H.aJJ T aBE k) (H.aGj T k) (q : (T k).aeb)
theorem vj5 (hA : 0 < aBE)
    (hbase : (4 * max C 2)⁻¹ * epsilon⁻¹ / 8 ≤ aBE) (k : ℕ) :
    H.aAk T aBE hA k ∈ baB (H.apK T aBE k)
      (((4 * max C 2)⁻¹ * epsilon⁻¹ / 8) / 2) := by
  let : PreconnectedSpace (T k).aeb := (T k).preconnected
  let lpG : ℝ := (4 * max C 2)⁻¹ * epsilon⁻¹ / 8
  have oQ : 0 < epsilon :=
    (H.segment k).byi ▸ (H.segment k).cover.epsilon_pos
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have dbp : 0 < lpG := by
    dsimp only [lpG]
    positivity
  intro r hr
  by_cases hr0 : r ≤ 0
  · have hempty : (H.apK T aBE k).ball
        (H.aAk T aBE hA k) r = ∅ := by
      ext q
      simp only [RiemannianMetric.ball, mem_ofPred_eq,
        ENNReal.ofReal_eq_zero.mpr hr0, not_lt_zero, mem_empty_iff_false]
    rw [hempty, closure_empty]
    exact isCompact_empty
  have hrr : r < lpG := hr.trans (half_lt_self dbp)
  have hrA : r < aBE := hrr.trans_le hbase
  have hball : (H.aAj T k).ball (H.aGj T k) r ⊆
      (H.aJJ T aBE k : Set (T k).aeb) := by
    intro q hq
    exact hq.trans_le (ENNReal.ofReal_le_ofReal hrA.le)
  have hclosed : IsClosed {q : (T k).aeb |
      ((H.aAj T k).edist (H.aGj T k) q).toReal ≤ r} :=
    isClosed_le ((H.aAj T k).aSv (H.aGj T k))
      continuous_const
  have vj6 : closure ((H.aAj T k).ball (H.aGj T k) r) ⊆
      {q | ((H.aAj T k).edist (H.aGj T k) q).toReal ≤ r} := by
    apply closure_minimal ?_ hclosed
    intro q hq
    exact (ENNReal.toReal_lt_of_lt_ofReal hq).le
  have hclosure : closure ((H.aAj T k).ball (H.aGj T k) r) ⊆
      (H.aJJ T aBE k : Set (T k).aeb) := by
    intro q hq
    have vj7 : ((H.aAj T k).edist (H.aGj T k) q).toReal ≤ r :=
      vj6 hq
    have hqr : ((H.aAj T k).edist (H.aGj T k) q).toReal < aBE :=
      vj7.trans_lt hrA
    change (H.aAj T k).edist (H.aGj T k) q < ENNReal.ofReal aBE
    rw [← ENNReal.ofReal_toReal (H.ePX T k _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hA).mpr hqr
  change IsCompact (closure ((ag0 (H.aAj T k)
    (H.aJJ T aBE k)).ball (H.aAk T aBE hA k) r))
  rw [gxM (H.aAj T k)
    (H.aJJ T aBE k) (H.aAk T aBE hA k) hball]
  apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (H.vjY T k r hrr)
  intro q hq
  exact ⟨⟨q, hclosure hq⟩, rfl⟩
theorem vj8 (k : ℕ) :
    (H.apK T aBE k).e6 univ =
      (H.aAj T k).e6 (H.aJJ T aBE k : Set _) :=
  llT (H.aAj T k)
    (H.aJJ T aBE k)
theorem oTX :
    ∃ V : ℝ, 0 < V ∧ ∀ k,
      (H.apK T aBE k).e6 univ ≤ ENNReal.ofReal V := by
  obtain ⟨V, hV, hbound⟩ := H.vj9 T
  refine ⟨V, hV, ?_⟩
  intro k
  rw [H.vj8 T aBE k]
  exact (measure_mono (subset_univ _)).trans (hbound k)
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.aqf
variable {epsilon C A D₀ D : ℝ}
  {E : amR.{u} epsilon C A D₀ D}
  {S : a70 E}
def gyH (T : aqf S) (theta : ℝ) : Set (E.flow.slice E.time).carrier :=
  ⋃ i ∈ Finset.range T.list.nodes.length,
    (T.list.node (i : ℤ)).2.cO ''
      (univ ×ˢ Icc (-(theta * epsilon⁻¹)) (theta * epsilon⁻¹))
theorem vkl (T : aqf S) {theta : ℝ}
    (lX : theta < 1) :
    Qd (T.gyH theta) ∧ T.gyH theta ⊆ T.aeb := by
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr (S.byi ▸ S.cover.epsilon_pos)
  have oT : theta * epsilon⁻¹ < epsilon⁻¹ := by nlinarith only [lX, hA]
  have aaD (i : ℕ) (hi : i ∈ Finset.range T.list.nodes.length) :
      (i : ℤ) ∈ T.list.active := by
    change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    have := Finset.mem_range.mp hi
    omega
  constructor
  · apply (Finset.range T.list.nodes.length).isCompact_biUnion
    intro i hi
    apply (T.list.node (i : ℤ)).2.cIn
    · rw [T.list.cgy (aaD i hi)]
      linarith only [oT]
    · rw [T.list.cgy (aaD i hi)]
      exact oT
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    have hxN : x ∈ (T.list.node (i : ℤ)).2.carrier := by
      apply (T.list.node (i : ℤ)).2.ctQ _ _ hx
      · rw [T.list.cgy (aaD i hi)]
        linarith only [oT]
      · rw [T.list.cgy (aaD i hi)]
        exact oT
    rw [T.etD]
    exact mem_iUnion₂.mpr ⟨i, hi, hxN⟩
theorem oT2 (T : aqf S)
    (hepsilon : epsilon ≤ (1 / 1000 : ℝ)) {theta : ℝ}
    (lX : (3 / 4 : ℝ) ≤ theta) :
    (T.aeb : Set _) ⊆ T.gyH theta ∪
      (T.list.node 0).2.region (-epsilon⁻¹) (-(theta * epsilon⁻¹)) ∪
      (T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.region
        (theta * epsilon⁻¹) epsilon⁻¹ := by
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr (S.byi ▸ S.cover.epsilon_pos)
  have oT : 3 * epsilon⁻¹ / 4 ≤ theta * epsilon⁻¹ := by
    nlinarith only [mul_le_mul_of_nonneg_right lX hA.le]
  have aaD (i : ℕ) (hi : i < T.list.nodes.length) :
      (i : ℤ) ∈ T.list.active := by
    change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    omega
  have lP (i : ℕ) (hi : i < T.list.nodes.length)
      {x : (E.flow.slice E.time).carrier} (hx : x ∈ (T.list.node (i : ℤ)).2.carrier)
      (hlo : -(theta * epsilon⁻¹) ≤ ((T.list.node (i : ℤ)).2.dD x).2)
      (hhi : ((T.list.node (i : ℤ)).2.dD x).2 ≤ theta * epsilon⁻¹) :
      x ∈ T.gyH theta :=
    mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi,
      (T.list.node (i : ℤ)).2.dD x, ⟨mem_univ _, hlo, hhi⟩,
      (T.list.node (i : ℤ)).2.aif hx⟩
  intro x hx
  rw [T.etD] at hx
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  have hi' : i < T.list.nodes.length := Finset.mem_range.mp hi
  have oQ := T.list.cgy (aaD i hi')
  have jU := ((T.list.node (i : ℤ)).2.aa3 x hx).2
  by_cases hlo : -(theta * epsilon⁻¹) ≤
      ((T.list.node (i : ℤ)).2.dD x).2
  · by_cases hhi : ((T.list.node (i : ℤ)).2.dD x).2 ≤ theta * epsilon⁻¹
    · exact Or.inl (Or.inl (lP i hi' hx hlo hhi))
    · have tW := lt_of_not_ge hhi
      by_cases hlast : i = T.list.nodes.length - 1
      · apply Or.inr
        subst i
        exact ⟨hx, tW, by simpa only [oQ] using jU.2⟩
      · have hnext : i + 1 < T.list.nodes.length := by omega
        have hindex : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
        obtain ⟨_, _, jC9, _⟩ := T.list.ePV (aaD i hi')
          (by simpa only [hindex] using aaD (i + 1) hnext)
        have cQ : (T.list.node (i : ℤ)).2.epsilon ≤ 1 / 1000 := by
          rw [oQ]
          exact hepsilon
        have htail : x ∈ (T.list.node (i : ℤ)).2.region
            ((T.list.node (i : ℤ)).2.epsilon⁻¹ / 2)
            (T.list.node (i : ℤ)).2.epsilon⁻¹ := by
          refine ⟨hx, ?_, jU.2⟩
          rw [oQ]
          linarith only [tW, oT, hA]
        have w7 := jC9.lpJ cQ htail
        rw [← hindex] at w7
        have vko := T.list.cgy (aaD (i + 1) hnext)
        rw [vko] at w7
        exact Or.inl (Or.inl (lP (i + 1) hnext w7.1
          (by linarith only [w7.2.1, oT])
          (by linarith only [w7.2.2, oT])))
  · have nW := lt_of_not_ge hlo
    by_cases hzero : i = 0
    · apply Or.inl ∘ Or.inr
      subst i
      have bfj : (T.list.node 0).2.epsilon = epsilon := by
        simpa only [Nat.cast_zero] using oQ
      exact ⟨hx, by simpa only [Nat.cast_zero, bfj] using jU.1, nW⟩
    · have aeH : i - 1 < T.list.nodes.length := by omega
      have hindex : ((i - 1 : ℕ) : ℤ) + 1 = (i : ℤ) := by omega
      obtain ⟨_, _, jC9, _⟩ := T.list.ePV (aaD (i - 1) aeH)
        (by simpa only [hindex] using aaD i hi')
      rw [hindex] at jC9
      have htail : x ∈ (T.list.node (i : ℤ)).2.region
          (-(T.list.node (i : ℤ)).2.epsilon⁻¹)
          (-(T.list.node (i : ℤ)).2.epsilon⁻¹ / 2) := by
        refine ⟨hx, jU.1, ?_⟩
        rw [oQ]
        linarith only [nW, oT, hA]
      have w7 := jC9.vkp htail
      rw [T.list.cgy (aaD (i - 1) aeH)] at w7
      exact Or.inl (Or.inl (lP (i - 1) aeH w7.1
        (by linarith only [w7.2.1, oT])
        (by linarith only [w7.2.2, oT])))
end PoincareMT.nF.aqf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vkt :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E)
        (T : ∀ k, aqf (H.segment k)), epsilon ≤ l8 →
        ∀ᶠ k in atTop, ∀ x : (T k).aeb,
          x ∈ (H.aAj T k).ball (H.aGj T k)
            ((7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹) →
          (H.bCP T k).aF x ≤ 64 * (max C 2) ^ 2 := by
  obtain ⟨avU, aAO, _, cmf⟩ := vkr.{u}
  obtain ⟨aLY, aja, _, hratio⟩ := vku.{u}
  let l8 := min avU (min aLY (1 / 1000))
  refine ⟨l8, lt_min aAO (lt_min aja (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro epsilon C A E H T cQ
  have hεS : epsilon ≤ avU := cQ.trans (min_le_left _ _)
  have hεR : epsilon ≤ aLY :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε : epsilon ≤ 1 / 1000 :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [cmf H T hεS] with k hk
  intro x hx
  let g := (E (k + H.shift)).flow.metric (E (k + H.shift)).time
  let c := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hc : 0 < c := H.aez k
  let N := ((T k).list.node 0).2
  let Q := ((T k).list.node 1).2
  obtain ⟨fOV, _, asM, _, hcenter, hQε, lZ, jg, _⟩ :=
    (T k).d8u hk
  have hNε : N.epsilon = epsilon := by
    change ((T k).list.node 0).2.epsilon = epsilon
    rw [← fOV, (T k).iG.chain.aaX 0 asM.1, (T k).aaX]
  have vkv : adk (H.aBk k) (T k).iG.carrier
      N.center x.val < ENNReal.ofReal
        ((7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹) := by
    change (H.aAj T k).edist (H.aGj T k) x < _ at hx
    rw [adv.aAj, a2Z] at hx
    rw [show N.center = (H.segment k).path (H.segment k).lower from hcenter]
    exact hx
  have vkw : adk g (T k).iG.carrier N.center x.val <
      ENNReal.ofReal ((7 / 4 : ℝ) * N.scale * epsilon⁻¹) := by
    obtain ⟨L, ⟨γ, hγ, h0, h1, hγT, rfl⟩, uj⟩ := sInf_lt_iff.mp vkv
    have cmb : Real.sqrt c * N.scale = (4 * max C 2)⁻¹ :=
      H.fhq k N hcenter
    have aao : (7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹ =
        Real.sqrt c * ((7 / 4 : ℝ) * N.scale * epsilon⁻¹) := by
      rw [← cmb]
      ring
    have hhom := M13.dkN g (H.aBk k)
      (Diffeomorph.refl (𝓡 3) _ ∞) c hc
      (M13.aNS g c hc) γ 0 1 hγ
    change (H.aBk k).pathELength γ 0 1 =
      ENNReal.ofReal (Real.sqrt c) * g.pathELength γ 0 1 at hhom
    rw [hhom, aao, ENNReal.ofReal_mul (Real.sqrt_nonneg c)] at uj
    have tO : g.pathELength γ 0 1 <
        ENNReal.ofReal ((7 / 4 : ℝ) * N.scale * epsilon⁻¹) :=
      (ENNReal.mul_right_strictMono
        (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
        ENNReal.ofReal_ne_top).lt_iff_lt.mp uj
    have hle : adk g (T k).iG.carrier N.center x.val ≤
        g.pathELength γ 0 1 := sInf_le ⟨γ, hγ, h0, h1, hγT, rfl⟩
    exact hle.trans_lt tO
  have htwo : x.val ∈ N.carrier ∪ Q.carrier := by
    have h := vkx (T k).iG asM Q
      (by rw [(T k).aaX]; exact hε) hQε
      (by simpa only [fOV] using jg.1)
      (by simpa only [fOV] using lZ)
      (by simpa only [fOV, (T k).aaX] using vkw)
    simpa only [fOV] using h
  have hscalar := hratio ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier
    g ((E (k + H.shift)).flow.connection (E (k + H.shift)).time) N Q
    (by rw [hNε]; exact hεR)
    (hQε.trans ((T k).aaX.trans hNε.symm)) jg.1 x.val htwo
  change (E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, x.val⟩ ≤
    4 * (E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, N.center⟩ at hscalar
  rw [hcenter, (H.segment k).ctV] at hscalar
  rw [H.etH, H.b57]
  apply (div_le_iff₀ hc).mpr
  nlinarith only [hscalar]
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
theorem vkd :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)), epsilon ≤ l8 →
        ∀ k (x : ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier),
          x ∈ (T k).aeb →
            (0.99 : ℝ) * (16 * (max C 2) ^ 2) <
              (H.bCQ k).aF x := by
  obtain ⟨l8, hpos, cQ, lZ⟩ :=
    iG.fhs.{u} (delta := 1 / 100) (by norm_num)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon k x hx
  change x ∈ ((T k).aeb : Set _) at hx
  rw [(T k).etD] at hx
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  have aaD : (i : ℤ) ∈ (T k).list.active := by
    change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ ((T k).list.nodes.length : ℤ) - 1
    have := Finset.mem_range.mp hi
    omega
  let N := ((T k).list.node (i : ℤ)).2
  let D := (E (k + H.shift)).flow.connection (E (k + H.shift)).time
  have b1r : N.epsilon ≤ l8 := by
    rw [(T k).list.cgy aaD]
    exact hepsilon
  have yJ := (abs_lt.mp (lZ _ _ D N b1r x hx)).1
  have hcenter := iG.c0X N D
  have hratio : (0.99 : ℝ) * D.aF N.center < D.aF x := by
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos N.iO)).mp
    nlinarith only [yJ, hcenter]
  have sW := ((H.segment k).gyC ((T k).list.node (i : ℤ)).1
    ((T k).list.dRB aaD)).1
  rw [(T k).list.fhp aaD] at sW
  have z8 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left sW (by norm_num : (0 : ℝ) ≤ 0.99)) hratio
  rw [H.b57]
  apply (lt_div_iff₀ (H.aez k)).mpr
  simpa only [D, uO.scalar, mul_assoc] using z8
theorem oTY :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)), epsilon ≤ l8 →
        ∀ k (N : d9
          ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)),
          N.center ∈ (T k).aeb →
            Real.sqrt ((E (k + H.shift)).flow.scalar
              ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) * N.scale <
                (1.01 : ℝ) * (4 * max C 2)⁻¹ := by
  obtain ⟨l8, hpos, cQ, jG⟩ := vkd.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon k N hcenter
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  let r := Real.sqrt Q * N.scale
  have hQ : 0 < Q := H.aez k
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr hQ) N.iO
  have hB : 0 < 4 * max C 2 := by
    have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right C 2)
    positivity
  have hnorm : r ^ 2 * (H.bCQ k).aF N.center = 1 := by
    rw [H.b57]
    change r ^ 2 * ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, N.center⟩ / Q) = 1
    calc
      _ = N.scale ^ 2 * (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, N.center⟩ := by
        dsimp only [r]
        rw [mul_pow, Real.sq_sqrt hQ.le]
        field_simp
      _ = 1 := iG.c0X N
        ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
  have hbound := mul_lt_mul_of_pos_left (jG H T hepsilon k N.center hcenter)
    (sq_pos_of_pos hr)
  rw [hnorm] at hbound
  have aek : (0.99 : ℝ) * (r * (4 * max C 2)) ^ 2 < 1 := by
    nlinarith only [hbound]
  have ad7 : r * (4 * max C 2) < (1.01 : ℝ) := by
    by_contra h
    have abo := le_of_not_gt h
    have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1.01) abo
    nlinarith only [aek, hsq]
  change r < (1.01 : ℝ) * (4 * max C 2)⁻¹
  rw [← div_eq_mul_inv]
  exact (lt_div_iff₀ hB).mpr ad7
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
theorem aqf.vkh
    {epsilon C A D₀ D : ℝ}
    {E : amR.{u} epsilon C A D₀ D}
    {S : a70 E} (T : aqf S) :
    T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ) =
        T.list.nodes.getLast T.list.nonempty ∧
      S.path S.upper ∈
        (T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier := by
  have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
  have hlast : ((T.list.nodes.length - 1 : ℕ) : ℤ) ∈ T.list.active := by
    change 0 ≤ ((T.list.nodes.length - 1 : ℕ) : ℤ) ∧
      ((T.list.nodes.length - 1 : ℕ) : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    omega
  have heq : T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ) =
      T.list.nodes.getLast T.list.nonempty := by
    rw [T.list.fhr hlast]
    simpa only [Int.toNat_natCast] using (List.getLast_eq_getElem T.list.nonempty).symm
  refine ⟨heq, ?_⟩
  rw [heq]
  exact T.list.terminal (right_mem_Icc.mpr
    ((T.list.vertex _ (List.getLast_mem T.list.nonempty)).1.2))
namespace adv
theorem oT0 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)), epsilon ≤ l8 →
        ∀ B : ℝ, ∀ᶠ k in atTop,
          ∀ x ∈ ((T k).list.node (((T k).list.nodes.length - 1 : ℕ) : ℤ)).2.carrier,
            B < (H.bCQ k).aF x := by
  obtain ⟨l8, hpos, cQ, hratio⟩ := iG.cIg.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon B
  filter_upwards [H.lpF.eventually
    (eventually_gt_atTop (2 * B))] with k hk
  intro x hx
  have hlen : 0 < (T k).list.nodes.length := List.length_pos_iff.mpr (T k).list.nonempty
  have hlast : (((T k).list.nodes.length - 1 : ℕ) : ℤ) ∈ (T k).list.active := by
    change 0 ≤ (((T k).list.nodes.length - 1 : ℕ) : ℤ) ∧
      (((T k).list.nodes.length - 1 : ℕ) : ℤ) ≤ ((T k).list.nodes.length : ℤ) - 1
    omega
  let N := ((T k).list.node (((T k).list.nodes.length - 1 : ℕ) : ℤ)).2
  have b1r : N.epsilon ≤ l8 :=
    ((T k).list.cgy hlast).trans_le hepsilon
  have z8 := hratio _ _ ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
    N b1r ((H.segment k).path (H.segment k).upper) (T k).vkh.2 x hx
  have aiA : (H.bCQ k).aF
      ((H.segment k).path (H.segment k).upper) ≤
        2 * (H.bCQ k).aF x := by
    rw [H.b57, H.b57, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right z8 (H.aez k).le
  linarith only [hk, aiA]
theorem oT1 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)), epsilon ≤ l8 →
        ∀ (phi : ℕ → ℕ), StrictMono phi →
        ∀ (J : ∀ k, d9
          ((E (phi k + H.shift)).flow.metric (E (phi k + H.shift)).time)),
          (∀ k, (J k).epsilon = epsilon) → ∀ B : ℝ,
          (∀ᶠ k in atTop, (H.bCQ (phi k)).aF
            (J k).center ≤ B) →
          ∀ᶠ k in atTop, Disjoint (J k).carrier
            (closure (((T (phi k)).list.node
              (((T (phi k)).list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)) := by
  obtain ⟨byq, aIi, dL7, yP⟩ :=
    oT0.{u}
  obtain ⟨aLY, aja, _, hratio⟩ := iG.cIg.{u}
  refine ⟨min byq aLY, lt_min aIi aja,
    (min_le_left _ _).trans dL7, ?_⟩
  intro epsilon C A E H T hepsilon phi jw J vki B hcenter
  have tW := jw.tendsto_atTop.eventually
    (yP H T (hepsilon.trans (min_le_left _ _)) (2 * B))
  filter_upwards [tW, hcenter] with k hk vkj
  apply Disjoint.closure_right _ (J k).rO
  apply disjoint_left.mpr
  intro x hxJ vkk
  have oQ : (J k).epsilon ≤ aLY := by
    rw [vki]
    exact hepsilon.trans (min_le_right _ _)
  have z8 := hratio _ _
    ((E (phi k + H.shift)).flow.connection (E (phi k + H.shift)).time)
    (J k) oQ x hxJ (J k).center
    ((J k).abQ (J k).aay)
  have aiA : (H.bCQ (phi k)).aF x ≤
      2 * (H.bCQ (phi k)).aF (J k).center := by
    rw [H.b57, H.b57, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right z8 (H.aez (phi k)).le
  have hpoint := hk x vkk
  linarith only [hpoint, aiA, vkj]
end adv
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.aqf
variable {epsilon C A D₀ D : ℝ}
  {E : amR.{u} epsilon C A D₀ D}
  {S : a70 E}
theorem lqj (T : aqf S) :
    IsLeast T.iG.chain.shape.active 0 := by
  have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
  rw [T.ePY.1]
  refine ⟨?_, fun _ hi => hi.1⟩
  change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
  constructor <;> omega
theorem gyI (T : aqf S)
    (f : aZ → ℝ) (hf : Continuous f)
    (hbound : ∀ q, |f q| < epsilon⁻¹ / 32) :
    IsConnected ((T.list.node 0).2.avK f) ∧
      frontier ((T.list.node 0).2.avK f) ∩ T.iG.carrier =
        range (fun q => (T.list.node 0).2.cO (q, f q)) ∧
      ∀ x ∈ (T.list.node 0).2.avK f,
        connectedComponentIn
          (T.iG.carrier \ range (fun q => (T.list.node 0).2.cO (q, f q))) x =
            (T.list.node 0).2.avK f := by
  have asM := T.lqj
  have ach : T.iG.chain.b9 0 = (T.list.node 0).2 :=
    congrFun T.ePY.2 0
  have oQ : (T.list.node 0).2.epsilon = epsilon := by
    rw [← ach, T.iG.chain.aaX 0 asM.1, T.aaX]
  have aYS : 0 < epsilon := oQ ▸ (T.list.node 0).2.epsilon_pos
  have hA := inv_pos.mpr aYS
  have hdom (q : aZ) : f q ∈
      Ioo (-(T.list.node 0).2.epsilon⁻¹) (T.list.node 0).2.epsilon⁻¹ := by
    rw [oQ]
    have h := abs_lt.mp (hbound q)
    constructor <;> linarith [h.1, h.2]
  have oUN (q : aZ) : f q ∈
      Ioo (-(T.iG.chain.b9 0).epsilon⁻¹) (T.iG.chain.b9 0).epsilon⁻¹ := by
    rw [ach]
    exact hdom q
  have hc : epsilon⁻¹ / 16 < T.iG.epsilon⁻¹ := by rw [T.aaX]; linarith
  have j4 (q : aZ) : f q ≤ epsilon⁻¹ / 16 := by
    linarith [(abs_lt.mp (hbound q)).2]
  refine ⟨(T.list.node 0).2.eP2 f hf hdom, ?_, ?_⟩
  · simpa only [ach] using
      T.iG.vmF asM f hf oUN hc j4
  · intro x hx
    have if5 : x ∈ (T.iG.chain.b9 0).avK f := by rwa [ach]
    simpa only [ach] using
      T.iG.vmG asM f hf oUN hc j4 if5
end PoincareMT.nF.aqf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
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
private local instance afjh : Qc G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afji : Qe
    (Qb ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afjj : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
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
    ∀ E : rJ (F (G.subsequence k)) C (zG (G.subsequence k))
        (seq.scale (G.subsequence k)) (Icc a 0) cu8,
      (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ cu8,
        ((F (G.subsequence k)).connection
          (zG (G.subsequence k) + s / seq.scale (G.subsequence k))).aF
            (E.forward s hs x) ≤ ((j : ℝ) + 1) * seq.scale (G.subsequence k)) →
      let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
      let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
      let a9j := zG (G.subsequence k) + a / seq.scale (G.subsequence k)
      ∀ (aAm : a9j ∈ (F (G.subsequence k)).lG),
      ∀ [Nonempty ((F (G.subsequence k)).slice a9j).carrier],
      ∀ (i : Fin ((F (G.subsequence k)).event a9j aAm).w6) (contact : C.carrier),
        contact ∈ cu8 →
        E.forward a bottom contact ∈
          (((F (G.subsequence k)).event a9j aAm).caps i).carrier →
        (∀ x ∈ cu8, ((F (G.subsequence k)).metric a9j).edist
          (E.forward a bottom contact) (E.forward a bottom x) ≤
            ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (seq.scale (G.subsequence k)))) →
        ∀ y ∈ cu8,
          ((F (G.subsequence k)).connection
            (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))).aF
              (E.forward 0 zero y) = seq.scale (G.subsequence k) →
          ajR (F (G.subsequence k))
            (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))
            (E.forward 0 zero y) (F (G.subsequence k)).parameters.epsilon
            (F (G.subsequence k)).parameters.C)
include hbad b6Z in
theorem xPH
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
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants) :
    ∃ d K : ℕ → ℝ, (∀ j, 0 < d j) ∧ (∀ j, 0 < K j) ∧
      (∀ j, -H.toReal + d j / 4 ∈ acV H) ∧
      ∃ A : ∀ j, ℕ → bY 3 (U j) (Icc (-(H.toReal + d j / 2)) 0),
        ∀ j, ∀ᶠ k : ℕ in atTop,
          ∃ hI : Icc (-H.toReal + d j / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
            G.exhaustion.space j ⊆ G.exhaustion.space k ∧
            ∃ (b : ℝ) (hb : b < -(H.toReal + d j / 2)),
              ∃ e : rJ (F (G.subsequence k)) G.limit.rS
                  (zG (G.subsequence k)) ((V).scale (G.subsequence k))
                  (Icc b 0) (G.exhaustion.space j),
                (∀ s (hs : s ∈ Icc (-H.toReal + d j / 4) 0) (hs' : s ∈ Icc b 0),
                  ∀ x ∈ G.exhaustion.space j,
                    e.forward s hs' x = (history (G.subsequence k)).history.forward
                      (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                      (bei G k s (hI hs))
                      ((G.embedding k).forward s (hI hs) x)) ∧
                (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
                  |((F (G.subsequence k)).connection (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).iQ (e.forward s hs x)| ≤
                      K j * (V).scale (G.subsequence k)) ∧
                (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U j,
                  |((A j k).connection s).iQ x| ≤ K j) ∧
                (∀ s (hs : s ∈ Icc (-(H.toReal + d j / 2)) 0) (x : U j),
                  ∀ v w : Qf (𝓡 3) x,
                    ((A j k).metric s).inner x v w = e.abL s
                      ⟨hb.le.trans hs.1, hs.2⟩ x.val
                      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                      (mfderiv (𝓡 3) (𝓡 3)
                        (Subtype.val : U j → G.limit.rS.carrier) x w)) ∧
                ∀ s (_hs : s ∈ Icc (-(H.toReal + d j / 2)) 0)
                  (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : U j),
                  ∀ v w : Qf (𝓡 3) x,
                    ((A j k).metric s).inner x v w =
                      (G.embedding k).abL s hs' x.val
                        (mfderiv (𝓡 3) (𝓡 3)
                          (Subtype.val : U j → G.limit.rS.carrier) x v)
                        (mfderiv (𝓡 3) (𝓡 3)
                          (Subtype.val : U j → G.limit.rS.carrier) x w) := by
  classical
  obtain ⟨B0, _hB0, bz3⟩ := G.limit.c2X {0}
    isCompact_singleton (singleton_subset_iff.mpr G.limit.zero_mem)
  have yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0 :=
    fun x => (le_abs_self _).trans (bz3 0 (mem_singleton 0) x)
  choose d L D hd _hdsmall _hL _hD hc _hcneg search using fun m =>
    xOE F W history zG
      ajo ajD al4 alf G hbad b6Z P S B p O hH hfinite
      awR aPY bli hBase awX nO aCi auz aGp
      yP m
  let K := fun m => 13 * max (4 * L m) 1
  have hK : ∀ m, 0 < K m := fun m => mul_pos (by norm_num)
    (lt_of_lt_of_le (by norm_num) (le_max_right (4 * L m) 1))
  have atN (m : ℕ) : ∀ᶠ k : ℕ in atTop,
      ∃ hI : Icc (-H.toReal + d m / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
        G.exhaustion.space m ⊆ G.exhaustion.space k ∧
        ∃ (b : ℝ) (_hb : b < -(H.toReal + d m / 2)),
          ∃ e : rJ (F (G.subsequence k)) G.limit.rS
              (zG (G.subsequence k)) ((V).scale (G.subsequence k))
              (Icc b 0) (G.exhaustion.space m),
            (∀ s (hs : s ∈ Icc (-H.toReal + d m / 4) 0) (hs' : s ∈ Icc b 0),
              ∀ x ∈ G.exhaustion.space m,
                e.forward s hs' x = (history (G.subsequence k)).history.forward
                  (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                  (bei G k s (hI hs))
                  ((G.embedding k).forward s (hI hs) x)) ∧
            ∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space m,
              |((F (G.subsequence k)).connection
                (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).iQ
                  (e.forward s hs x)| ≤ K m * (V).scale (G.subsequence k) := by
    filter_upwards [search m 1 zero_lt_one] with k hk
    obtain ⟨hI, oD, b, _hb, e, hmap, _hmetric, hbounds, _hdistance, hstrict⟩ := hk
    exact ⟨hI, oD, b, hstrict, e, hmap,
      fun s hs x hx => (hbounds s hs x hx).2.1⟩
  choose A adD using fun m => xPO F W history zG
    ajo ajD al4 alf G P m (hd m) (hc m) (atN m)
  exact ⟨d, K, hd, hK, hc, A, adD⟩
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
private local instance afgX : Qc G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afgY : Qe
    (Qb ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afgZ : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
variable (sigma dqF : ℕ → ℕ)
local notation "X" => G.limit.rS.carrier
local notation "qIndex" => (fun k => sigma (dqF k))
local notation "n" => (fun k => G.subsequence (sigma (dqF k)))
local notation "Q" => (fun k => aew.scale
  (aDa F W history zG ajo ajD al4 alf)
  (G.subsequence (sigma (dqF k))))
local notation "c" => (-H.toReal)
local notation "g" => (G.limit.flow.metric 0)
theorem xOt
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (controls : ddw V H) (hfinite : H ≠ ⊤)
    (oO : StrictMono sigma) (fXH : StrictMono dqF)
    (p : ℕ → afC S.constants) (O : ∀ k, adG (F k))
    (awR : ∀ k, (F k).n5 = S.setup.n5)
    (aPY : ∀ k, (F k).aj5 = S.constants)
    (hC : ∀ k, (F k).parameters.C = S.setup.C)
    (hBase : ∀ k, zG k ∈ Ico (wO (p k).i) (O k).H)
    (awX : ∀ k, ai7 (F k))
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (aGp : ∀ k, ∀ t ∈ abg (O k) ∩
        Ico (wO ((p k).i - 1)) (O k).H,
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    (hbad : ∀ k, ¬ ajR (F k) (zG k)
      ((history k).history.forward (zG k) (ajo k) (ajD k))
      (F k).parameters.epsilon (F k).parameters.C)
    (psi : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) X
      ((F (n k)).slice (zG (n k) + c / Q k)).carrier ∞)
    (L : ℝ) (hL : 1 ≤ L)
    (ahJ : ∀ R : ℝ, 0 < R →
      let U := (g).ball G.limit.base R
      ∀ᶠ k : ℕ in atTop, U ⊆ G.exhaustion.space (qIndex k) ∧
        ∃ e0 : rJ (F (n k)) G.limit.rS
            (zG (n k)) (Q k) (Icc c 0) U,
          EqOn (psi k) (e0.forward c ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩) U ∧
          (∀ s (hs : s ∈ Icc c 0) (hsG : s ∈ Icc (-G.exhaustion.time (qIndex k)) 0),
            ∀ x ∈ U, e0.forward s hs x = (history (n k)).history.forward
              (zG (n k) + s / Q k)
              (bei G (qIndex k) s hsG)
              ((G.embedding (qIndex k)).forward s hsG x)) ∧
          (∀ s (hs : s ∈ Icc c 0) (hsG : s ∈ Icc (-G.exhaustion.time (qIndex k)) 0),
            ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
              e0.abL s hs x v w = (G.embedding (qIndex k)).abL s hsG x v w) ∧
          (∀ x ∈ U,
            ((F (n k)).connection (zG (n k) + c / Q k)).aF
              (e0.forward c ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩ x) ≤ L * Q k) ∧
          (∀ x ∈ U, ∀ v : TangentSpace (𝓡 3) x,
            e0.abL 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ x v v ≤
              2 * (g).inner x v v) ∧
          ((⟨zG (n k) + 0 / Q k,
              e0.forward 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ G.limit.base⟩ :
              Σ t, ((F (n k)).slice t).carrier) =
            ⟨zG (n k), (history (n k)).history.forward
              (zG (n k)) (ajo (n k)) (ajD (n k))⟩))
    (b6Z : ∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ (C0 : l5.{u}) {U0 : Set C0.carrier}, IsOpen U0 →
      ∀ {a : ℝ} (ha : a ∈ Ico (-((j : ℝ) + 1)) 0),
      ∀ e : rJ (F (n k)) C0 (zG (n k)) (Q k) (Icc a 0) U0,
        (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U0,
          ((F (n k)).connection (zG (n k) + s / Q k)).aF
            (e.forward s hs x) ≤ ((j : ℝ) + 1) * Q k) →
        let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
        let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
        let a9j := zG (n k) + a / Q k
        ∀ (aAm : a9j ∈ (F (n k)).lG),
        ∀ [Nonempty ((F (n k)).slice a9j).carrier],
        ∀ (i : Fin ((F (n k)).event a9j aAm).w6) (contact : C0.carrier),
          contact ∈ U0 →
          e.forward a bottom contact ∈ (((F (n k)).event a9j aAm).caps i).carrier →
          (∀ x ∈ U0, ((F (n k)).metric a9j).edist
            (e.forward a bottom contact) (e.forward a bottom x) ≤
              ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (Q k))) →
          ∀ y ∈ U0,
            ((F (n k)).connection (zG (n k) + 0 / Q k)).aF
              (e.forward 0 zero y) = Q k →
            ajR (F (n k)) (zG (n k) + 0 / Q k)
              (e.forward 0 zero y) (F (n k)).parameters.epsilon (F (n k)).parameters.C) :
    ∃ d Bold : ℝ, 0 < d ∧ d ≤ H.toReal / 4 ∧
      64 * aTJ S B * L * (4 * d) ≤ 1 ∧ 0 ≤ Bold ∧
      let a8B := max (13 * max (4 * L) 1) Bold
      ∀ R : ℝ, 0 < R → ∀ err : ℝ, 0 < err →
        let U := (g).ball G.limit.base R
        ∀ᶠ k : ℕ in atTop,
          ∃ b, ∃ hb : b ∈ Icc (-(H.toReal + 4 * d)) c,
            ∃ E : rJ (F (n k)) G.limit.rS
                (zG (n k)) (Q k) (Icc b 0) U,
              U ⊆ G.exhaustion.space (qIndex k) ∧
              (∀ hzero : (0 : ℝ) ∈ Icc b 0, ∀ x ∈ U,
                E.forward 0 hzero x = (history (n k)).history.forward
                  (zG (n k) + 0 / Q k)
                  (bei G (qIndex k) 0
                    ⟨neg_nonpos.mpr (G.exhaustion.af7 (qIndex k)).le, le_rfl⟩)
                  ((G.embedding (qIndex k)).forward 0
                    ⟨neg_nonpos.mpr (G.exhaustion.af7 (qIndex k)).le, le_rfl⟩ x)) ∧
              (∀ hc : c ∈ Icc b 0, EqOn (psi k) (E.forward c hc) U) ∧
              (∀ s (_hs0 : s ∈ Icc c 0) (hsE : s ∈ Icc b 0)
                (hsG : s ∈ Icc (-G.exhaustion.time (qIndex k)) 0),
                ∀ x ∈ U, E.forward s hsE x = (history (n k)).history.forward
                  (zG (n k) + s / Q k)
                  (bei G (qIndex k) s hsG)
                  ((G.embedding (qIndex k)).forward s hsG x)) ∧
              (∀ s (_hs0 : s ∈ Icc c 0) (hsE : s ∈ Icc b 0)
                (hsG : s ∈ Icc (-G.exhaustion.time (qIndex k)) 0),
                ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
                  E.abL s hsE x v w =
                    (G.embedding (qIndex k)).abL s hsG x v w) ∧
              (∀ hc : c ∈ Icc b 0, ∀ x ∈ U,
                ((F (n k)).connection (zG (n k) + c / Q k)).aF
                  (E.forward c hc x) ≤ L * Q k) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
                |((F (n k)).connection (zG (n k) + s / Q k)).iQ
                  (E.forward s hs x)| ≤ a8B * Q k ∧
                ((F (n k)).connection (zG (n k) + s / Q k)).agn
                  (E.forward s hs x) ≤ err * Q k) ∧
              (∀ x ∈ U, ∀ v : TangentSpace (𝓡 3) x,
                E.abL 0 ⟨hb.2.trans (neg_nonpos.mpr ENNReal.toReal_nonneg), le_rfl⟩
                  x v v ≤ 2 * (g).inner x v v) ∧
              ((⟨zG (n k) + 0 / Q k,
                  E.forward 0 ⟨hb.2.trans (neg_nonpos.mpr ENNReal.toReal_nonneg), le_rfl⟩
                    G.limit.base⟩ : Σ t, ((F (n k)).slice t).carrier) =
                ⟨zG (n k), (history (n k)).history.forward
                  (zG (n k)) (ajo (n k)) (ajD (n k))⟩) ∧
              b < -(H.toReal + 2 * d) := by
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  have hT : 0 < H.toReal := ENNReal.toReal_pos controls.cSP.ne' hfinite
  let iyc := aTJ S B
  have afg0 : 0 < iyc := dqy S B
  have alq : 0 < L := zero_lt_one.trans_le hL
  let d := min (H.toReal / 4) (1 / (256 * iyc * L))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdT : d ≤ H.toReal / 4 := min_le_left _ _
  have b5b : d ≤ 1 / (256 * iyc * L) := min_le_right _ _
  have tO : 64 * aTJ S B * L * (4 * d) ≤ 1 := by
    have hprod : 0 < 256 * iyc * L := by positivity
    have h := (le_div_iff₀ hprod).mp b5b
    change 64 * iyc * L * (4 * d) ≤ 1
    nlinarith only [h]
  let bXW := H.toReal - d
  have b2t : 0 < bXW := by dsimp only [bXW]; linarith only [hT, hdT]
  have xOu : ENNReal.ofReal bXW < H := by
    apply (ENNReal.ofReal_lt_iff_lt_toReal b2t.le hfinite).mpr
    dsimp only [bXW]
    linarith only [hd]
  obtain ⟨Bold, jVj, xOv⟩ := controls.cylinders bXW b2t xOu
  let a8B := max (13 * max (4 * L) 1) Bold
  have eHf : 0 ≤ a8B := jVj.trans (le_max_right _ _)
  let window := H.toReal + 4 * d
  have ko : 0 ≤ window := by dsimp only [window]; positivity
  have a9Y : c < 0 := neg_neg_of_pos hT
  have hc2 : c + 2 * d ≤ 0 := by linarith only [hT, hdT]
  have l2a : c ≤ -bXW := by dsimp only [bXW]; linarith only [hd]
  have adr : -window ≤ c - 4 * d := by dsimp only [window]; linarith
  have hn : StrictMono n := G.ahP.comp (oO.comp fXH)
  have ecO := (V).bts.comp hn.tendsto_atTop
  have hQ (k : ℕ) : 0 < Q k := (V).aez (n k)
  let exC : ∀ k, (0 : ℝ) ∈ Icc (-G.exhaustion.time (qIndex k)) 0 :=
    fun k => ⟨neg_nonpos.mpr (G.exhaustion.af7 (qIndex k)).le, le_rfl⟩
  let gID : (0 : ℝ) ∈ Icc c 0 := ⟨a9Y.le, le_rfl⟩
  let pOa : c ∈ Icc c 0 := ⟨le_rfl, a9Y.le⟩
  refine ⟨d, Bold, hd, hdT, tO, jVj, ?_⟩
  change ∀ R : ℝ, 0 < R → ∀ err : ℝ, 0 < err → _
  intro R hR
  let U := (g).ball G.limit.base R
  have hU : IsOpen U := M04.bcl g G.limit.base R
  have ddI : G.limit.base ∈ U := by
    change (g).edist G.limit.base G.limit.base < ENNReal.ofReal R
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hR
  let Retain : ∀ k b, rJ (F (n k)) G.limit.rS
      (zG (n k)) (Q k) (Icc b 0) U → Prop := fun k b E =>
    U ⊆ G.exhaustion.space (qIndex k) ∧
    (∀ hzero : (0 : ℝ) ∈ Icc b 0, ∀ x ∈ U,
      E.forward 0 hzero x = (history (n k)).history.forward
        (zG (n k) + 0 / Q k)
        (bei G (qIndex k) 0 (exC k))
        ((G.embedding (qIndex k)).forward 0 (exC k) x)) ∧
    (∀ hc : c ∈ Icc b 0, EqOn (psi k) (E.forward c hc) U) ∧
    (∀ s (_hs0 : s ∈ Icc c 0) (hsE : s ∈ Icc b 0)
      (hsG : s ∈ Icc (-G.exhaustion.time (qIndex k)) 0),
      ∀ x ∈ U, E.forward s hsE x = (history (n k)).history.forward
        (zG (n k) + s / Q k) (bei G (qIndex k) s hsG)
        ((G.embedding (qIndex k)).forward s hsG x)) ∧
    (∀ s (_hs0 : s ∈ Icc c 0) (hsE : s ∈ Icc b 0)
      (hsG : s ∈ Icc (-G.exhaustion.time (qIndex k)) 0),
      ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
        E.abL s hsE x v w = (G.embedding (qIndex k)).abL s hsG x v w) ∧
    ∀ hc : c ∈ Icc b 0, ∀ x ∈ U,
      ((F (n k)).connection (zG (n k) + c / Q k)).aF
        (E.forward c hc x) ≤ L * Q k
  have ecA : ∀ err : ℝ, 0 < err → ∀ᶠ k : ℕ in atTop,
      ∃ b, ∃ hb : b ∈ Icc (c - 4 * d) c,
        ∃ E : rJ (F (n k)) G.limit.rS
            (zG (n k)) (Q k) (Icc b 0) U,
          Retain k b E ∧
          (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
            |((F (n k)).connection (zG (n k) + s / Q k)).iQ
              (E.forward s hs x)| ≤ a8B * Q k ∧
            ((F (n k)).connection (zG (n k) + s / Q k)).agn
              (E.forward s hs x) ≤ err * Q k) ∧
          (∀ x ∈ U, ∀ v : TangentSpace (𝓡 3) x,
            E.abL 0 ⟨hb.2.trans a9Y.le, le_rfl⟩ x v v ≤ 2 * (g).inner x v v) ∧
          ((⟨zG (n k) + 0 / Q k,
              E.forward 0 ⟨hb.2.trans a9Y.le, le_rfl⟩ G.limit.base⟩ :
              Σ t, ((F (n k)).slice t).carrier) =
            ⟨zG (n k), (history (n k)).history.forward
              (zG (n k)) (ajo (n k)) (ajD (n k))⟩) ∧
          (b < c - 2 * d ∨
            ∃ aAm : zG (n k) + b / Q k ∈ (F (n k)).lG,
              ∀ [Nonempty ((F (n k)).slice (zG (n k) + b / Q k)).carrier],
                ∃ i : Fin ((F (n k)).event (zG (n k) + b / Q k) aAm).w6,
                  Set.Nonempty (E.forward b ⟨le_rfl, hb.2.trans a9Y.le⟩ '' U ∩
                    (((F (n k)).event (zG (n k) + b / Q k) aAm).caps i).carrier)) := by
    intro err zL
    have dcT := hn.tendsto_atTop.eventually
      (xOv (2 * R) (mul_pos two_pos hR) err zL)
    filter_upwards [ahJ R hR, dcT,
      ecO.eventually (eventually_ge_atTop (64 * (window + 1))),
      ecO.eventually (eventually_ge_atTop B.bo6),
      ecO.eventually (eventually_ge_atTop (bP8 (4 * L) err))]
      with k hk dcT jg abo gIE
    obtain ⟨hsource, e0, aad, hmap, hinner, hscalar, fYE, hpoint⟩ := hk
    obtain ⟨Ck⟩ := dcT
    have baf : ∀ x ∈ U, ∀ v : TangentSpace (𝓡 3) x,
        (G.embedding (qIndex k)).abL 0 (exC k) x v v ≤
          2 * (g).inner x v v := by
      intro x hx v
      rw [← hinner 0 gID (exC k) x hx v v]
      exact fYE x hx v
    have jzg := xNM F W history zG
      ajo ajD al4 alf G (qIndex k) b2t hR l2a hsource e0
      (hmap 0 gID (exC k)) baf Ck
    have aFd : ∀ s (hs : s ∈ Icc (c + d) 0), ∀ x ∈ U,
        |((F (n k)).connection (zG (n k) + s / Q k)).iQ
          (e0.forward s ⟨by linarith only [hs.1, hd], hs.2⟩ x)| ≤ Bold * Q k ∧
        ((F (n k)).connection (zG (n k) + s / Q k)).agn
          (e0.forward s ⟨by linarith only [hs.1, hd], hs.2⟩ x) ≤ err * Q k := by
      intro s hs x hx
      have cva : s ∈ Icc (-bXW) 0 := by
        dsimp only [bXW]
        exact ⟨by linarith only [hs.1], hs.2⟩
      exact jzg s cva x hx
    have aya : apl (F (n k))
        (abg (O (n k)) ∩ Iio (zG (n k))) (nO (n k)) :=
      fun t ht => auz (n k) t ⟨ht.1.1, ht.2⟩
    have search := xOx S B (p (n k)) (O (n k))
      (awR (n k)) (aPY (n k)) (hC (n k)) (hBase (n k)) ko jg abo
      (aCi (n k)) (awX (n k)) aya (aGp (n k)) P.towI
      («Q» := Q k) (shift := 0) («c» := c) (d := d) (L := L) (Bold := Bold) (eta := err)
      (C := G.limit.rS) (U := U)
    rw [zero_div, add_zero, zero_add] at search
    obtain ⟨b, hb, E, aMu, hbound, hstop⟩ := search e0 le_rfl hd hc2 adr hL tO
      hU ⟨G.limit.base, ddI⟩ hscalar zL gIE aFd
    have jVk (s : ℝ) (hs : s ∈ Icc c 0) (hsE : s ∈ Icc b 0)
        (x : X) (v w : TangentSpace (𝓡 3) x) :
        E.abL s hsE x v w = e0.abL s hs x v w := by
      have hfun : E.forward s hsE = e0.forward s hs := funext (aMu s hs hsE)
      unfold rJ.abL
      rw [hfun]
    have alI : Retain k b E := by
      refine ⟨hsource, ?_, ?_, ?_, ?_, ?_⟩
      · intro hz x hx
        exact (aMu 0 gID hz x).trans (hmap 0 gID (exC k) x hx)
      · intro hc x hx
        exact (aad hx).trans (aMu c pOa hc x).symm
      · intro s hs0 hsE hsG x hx
        exact (aMu s hs0 hsE x).trans (hmap s hs0 hsG x hx)
      · intro s hs0 hsE hsG x hx v w
        exact (jVk s hs0 hsE x v w).trans (hinner s hs0 hsG x hx v w)
      · intro hc x hx
        rw [aMu c pOa hc x]
        exact hscalar x hx
    refine ⟨b, hb, E, alI, hbound, ?_, ?_, ?_⟩
    · intro x hx v
      rw [jVk 0 gID _ x v v]
      exact fYE x hx v
    · rw [aMu 0 gID _ G.limit.base]
      exact hpoint
    · exact hstop.elim Or.inl (fun hcap => Or.inr hcap.2)
  let D := 2 * Real.sqrt (2 * Real.exp (6 * a8B * window)) * R
  have hD : 0 < D := by dsimp only [D]; positivity
  have l2b (k : ℕ) : ((F (n k)).connection (zG (n k))).aF
      ((history (n k)).history.forward (zG (n k)) (ajo (n k)) (ajD (n k))) =
        (V).scale (n k) := (history (n k)).aBH _ _ _
  have atN := xOy (C := G.limit.rS)
    n zG (V).scale g G.limit.base R P
    hQ hR a9Y hd ko adr eHf (D := D) rfl hD (fun k => awX (n k))
    (fun k => (history (n k)).history.forward
      (zG (n k)) (ajo (n k)) (ajD (n k)))
    (fun k => hbad (n k)) l2b Retain ecA (by
      intro j
      filter_upwards [b6Z j] with k hk
      intro a ha E hscalar aAm inst i contact kS hcap hdist y hy hnorm
      exact hk G.limit.rS hU ha E hscalar aAm i contact kS hcap
        hdist y hy hnorm)
  intro err zL
  filter_upwards [atN err zL] with k hk
  obtain ⟨b, hb, E, alI, hbound, fYE, hpoint, atN⟩ := hk
  obtain ⟨hsource, hzero, aad, hmap, hinner, hscalar⟩ := alI
  have hb' : b ∈ Icc (-(H.toReal + 4 * d)) c :=
    ⟨by linarith only [hb.1], hb.2⟩
  exact ⟨b, hb', E, hsource, hzero, aad, hmap, hinner, hscalar,
    hbound, fYE, hpoint, by linarith only [atN]⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.av6
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T} {K : aRs E}
theorem l7x (e : av6 K)
    {X : Set (E.extended.slice T).carrier}
    (iG : auu (E.extended.metric T) X)
    (hX : IsClosed X) (cW : Qd (frontier X))
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X)
    (hepsilon : epsilon ≤ 1 / 200) (N : aIR E epsilon)
    (hNU : N.carrier ⊆ iG.carrier)
    (hsep : (N.atU (hepsilon.trans_lt (by norm_num))).IsSeparating)
    (awx : ∀ x ∈ iG.carrier, ∃ P : aIR E epsilon, P.center = x) :
    ∃ horn : apt E epsilon,
      horn.aa4 = N.lK ∧ horn.carrier ⊆ iG.carrier ∧
      ∃ k : ℕ, Subtype.val '' e.tail k ⊆ horn.carrier := by
  have l4W : epsilon < 1 / 2 := hepsilon.trans_lt (by norm_num)
  obtain ⟨side, a, k, ha, _, _, hclosed, _, dqu⟩ :=
    e.l7y hX cW iG n htail
  let dTp : auu (E.extended.metric T) (Subtype.val '' e.tail n) :=
    { iG with aCA := htail.trans iG.aCA }
  obtain ⟨dmN, hdir⟩ := e.izf n dTp
  have ao6 : dmN = side := by
    obtain ⟨j, _, hj⟩ := hdir a ha
    obtain ⟨x, hx⟩ := (e.ec2 (max j k)).nonempty
    have fO := ((iG.cylinder.a3d dmN ha).mp
      (hj _ (le_max_left _ _) hx)).2
    have kJ := ((iG.cylinder.a3d side ha).mp
      (dqu _ (le_max_right _ _) hx)).2
    cases dmN <;> cases side <;> first | rfl | exact False.elim (lt_asymm fO kJ)
  subst dmN
  have hUeq : iG.carrier = (iG.chain.aeA : Set (E.extended.slice T).carrier) :=
    iG.aCZ_chain_union
  have hP : ∃ P : ae2 iG.carrier, P.asu = N.lK := by
    rw [hUeq]
    exact iG.chain.pWb (N.atU l4W)
      iG.aBZ hepsilon (hUeq ▸ hNU) hsep
  obtain ⟨P, gJa⟩ := hP
  obtain ⟨bcM, a98, b, hb, izp⟩ :=
    iG.cylinder.pWa P side ha hclosed
  have kF : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨r, hr, hsmooth⟩ := P.pSj bcM kF
  have hzero (q : aZ) :
      P.c25 bcM (1 / 2) (q, 0) = P.coordinate (q, 1 / 2) := by
    cases bcM <;> simp [ae2.c25, ae2.cb6]
  have fq : P.c25 bcM (1 / 2) ''
      (univ ×ˢ ({0} : Set ℝ)) = P.asu := by
    ext y
    constructor
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht : t = 0 := ht
      subst t
      exact ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, (hzero q).symm⟩
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht : t = 1 / 2 := ht
      subst t
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, hzero q⟩
  have fJO : P.aN3 bcM (1 / 2) ⊆ iG.carrier :=
    fun _ hx => ((P.bDv bcM kF).mp hx).1
  let horn : apt E epsilon := {
    carrier := P.aN3 bcM (1 / 2)
    coordinate := P.jWr bcM kF
    parameterization := P.c25 bcM (1 / 2)
    aLn := P.pR6 bcM kF
    collar := r
    bm3 := hr
    chV := hsmooth
    ecQ := P.pSi iG.rO bcM kF
    proper := fun L hL => P.pR7 bcM kF a98 hL
    aa4 := N.lK
    cKb := gJa.symm.trans fq.symm
    tZ := ⟨N, rfl⟩
    cKc := fun x hx => awx x (fJO hx) }
  obtain ⟨l, _, hl⟩ := hdir b hb
  exact ⟨horn, rfl, fJO, l, (hl l le_rfl).trans izp⟩
end PoincareMT.av6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem ycM (D : nJ g)
    (Y : aKh g) (hD : D.vQ ⊆ Y.carrier) :
    (D.vQ ∩ Y.cap.carrier).Nonempty := by
  by_contra hnone
  apply D.ycH Y.iG Y.iG.aBZ
  intro x hx
  exact (Y.aCZ_union ▸ hD hx).resolve_left
    (fun h => hnone ⟨x, hx, h⟩)
theorem ycA (D : nJ g)
    (Y : aKh g) (hD : D.vQ ⊆ Y.carrier)
    {x : M} (hx : x ∈ D.core \ Y.cap.carrier) :
    (frontier Y.cap.carrier ∩ D.core).Nonempty :=
  Y.cap.pWE D hx
    (D.ycM Y hD)
theorem ycB
    (C D : nJ g)
    (amp : ¬ Qd (connectedComponent C.tZ.center))
    (kS : (frontier C.carrier ∩ D.core).Nonempty)
    (hnot : ¬ C.carrier ⊆ D.carrier) :
    (D.aa4 ∩ C.carrier).Nonempty ∧ ¬ D.aa4 ⊆ C.carrier := by
  have nZ : (D.aa4 ∩ C.carrier).Nonempty := by
    by_contra hnone
    have hdis : Disjoint C.carrier D.aa4 :=
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnone)).symm
    exact hnot ((D.pWF
      C.aNT.isPreconnected hdis kS).trans D.aWy)
  refine ⟨nZ, ?_⟩
  intro hsub
  have bcj : (frontier C.carrier ∩ D.vQ).Nonempty := by
    obtain ⟨x, hx, hxD⟩ := kS
    exact ⟨x, hx, D.aUF hxD⟩
  obtain ⟨heq, hcompact⟩ := C.pWG D hsub bcj
  exact amp (heq ▸ hcompact)
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qe (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qh M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ycQ (C : nJ g)
    {U : Set M} (htail : ∃ s ∈ Ioo 0 C.epsilon⁻¹,
      C.j9.region s C.epsilon⁻¹ ⊆ U) :
    ∃ K : Set M, Qd K ∧ K ⊆ C.carrier ∧
      frontier K ⊆ U ∧ C.carrier \ K ⊆ U := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qb ℝ (Fin 3)) M
  obtain ⟨L, hL, lP, hLC⟩ := exists_compact_between C.aCB
    C.rO C.a3e
  obtain ⟨s, hs, htail⟩ := htail
  obtain ⟨b, hsb, hb⟩ := exists_between hs.2
  let K := L ∪ (C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) b))
  have hK : Qd K := hL.union (C.l7q hb).1
  have hKC : K ⊆ C.carrier := union_subset hLC (C.l7q hb).2
  have wD : C.j9.region (-C.epsilon⁻¹) b ⊆ interior K :=
    (C.j9.a5F _ _).subset_interior_iff.mpr
      (fun _ hx => Or.inr (Or.inr (subset_closure hx)))
  have cQ {x : M} (hx : x ∈ C.carrier) (hxi : x ∉ interior K) : x ∈ U := by
    have j6 : x ∈ C.j9.carrier :=
      (C.b1R ▸ hx).resolve_left
        (fun hc => hxi (interior_mono subset_union_left (lP hc)))
    have jU := (C.j9.aa3 x j6).2
    rw [C.afa] at jU
    have hlo : b ≤ (C.j9.dD x).2 := le_of_not_gt
      (fun h => hxi (wD ⟨j6, jU.1, h⟩))
    exact htail ⟨j6, hsb.trans_le hlo, jU.2⟩
  exact ⟨K, hK, hKC,
    fun x hx => cQ (hKC (hK.isClosed.frontier_subset hx)) hx.2,
    fun x hx => cQ hx.1 (fun hi => hx.2 (interior_subset hi))⟩
theorem ycR (C : nJ g)
    {X : Set M} (iG : auu g X)
    (hC : C.epsilon ≤ 1 / 200) (ajU : iG.epsilon ≤ 1 / 200)
    (htail : ∃ s ∈ Ioo 0 C.epsilon⁻¹,
      C.j9.region s C.epsilon⁻¹ ⊆ iG.carrier) :
    ∃ (K : Set M) (side : Bool) (a : ℝ),
      Qd K ∧ K ⊆ C.carrier ∧ a ∈ Ioo (0 : ℝ) 1 ∧
        iG.cylinder.tail side a ⊆ K ∧ C.carrier \ K ⊆ iG.carrier := by
  obtain ⟨K, hK, hKC, cW, hrest⟩ := C.ycQ htail
  obtain ⟨a, ha, hneg, hpos, abC, agG⟩ :=
    iG.cylinder.cSx
      (hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset) cW
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  have hb01 : 1 - a ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ha.1, ha.2]
  have kH {V : Set M} (hV : IsPreconnected V) (kO : Disjoint V (frontier K)) :
      V ⊆ interior K ∨ V ⊆ Kᶜ := by
    apply hV.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inl ((mem_interior_iff_notMem_frontier hxK).mpr
        (fun hf => disjoint_left.mp kO hx hf))
    · exact Or.inr hxK
  rcases kH (iG.cylinder.bJe false ha01).isPreconnected hneg with hn | hn
  · exact ⟨K, false, a, hK, hKC, ha01, hn.trans interior_subset, hrest⟩
  rcases kH (iG.cylinder.bJe true hb01).isPreconnected hpos with hp | hp
  · exact ⟨K, true, 1 - a, hK, hKC, hb01, hp.trans interior_subset, hrest⟩
  have crW : iG.carrier ∩ K ⊆
      iG.cylinder.coordinate '' (univ ×ˢ Icc a (1 - a)) := by
    intro x hx
    exact agG ⟨hx.1, fun h => h.elim (fun h => hn h hx.2) (fun h => hp h hx.2)⟩
  have hclosure : closure (iG.carrier ∩ K) ⊆ iG.carrier :=
    (closure_minimal crW abC.isClosed).trans
      (iG.cylinder.eSt ha.1 hb01.2)
  have kO : Disjoint C.carrier (frontier iG.carrier) := by
    refine disjoint_left.mpr ?_
    intro x hxC hxF
    have hxnot : x ∉ iG.carrier := (iG.rO.frontier_eq ▸ hxF).2
    have hxK : x ∈ K := by
      by_contra hnK
      exact hxnot (hrest ⟨hxC, hnK⟩)
    have hxi : x ∈ interior K := (mem_interior_iff_notMem_frontier hxK).mpr
      (fun h => hxnot (cW h))
    apply hxnot
    apply hclosure
    apply mem_closure_iff.mpr
    intro V hV hxV
    obtain ⟨y, hy, edi⟩ := mem_closure_iff.mp (frontier_subset_closure hxF)
      (V ∩ interior K) (hV.inter isOpen_interior) ⟨hxV, hxi⟩
    exact ⟨y, hy.1, edi, interior_subset hy.2⟩
  have nZ : (C.carrier ∩ interior iG.carrier).Nonempty := by
    obtain ⟨s, hs, hst⟩ := htail
    obtain ⟨x, hx⟩ := (C.j9.aXh
      (by rw [C.afa]; linarith [hs.1, inv_pos.mpr C.epsilon_pos])
      (by rw [C.afa]) hs.2).nonempty
    exact ⟨x, C.aoh hx.1, iG.rO.interior_eq.symm ▸ hst hx⟩
  exact False.elim (C.pWn iG hC ajU
    ((Poincare.Topology.beV
      C.aNT.isPreconnected kO nZ).trans interior_subset))
end PoincareMT.nJ
namespace PoincareMT.av6
universe u
variable {G : uO.{u}} {T : ℝ}
  {E : awo G T} {K : aRs E}
theorem ycS (e : av6 K)
    (kZ : ∀ D : Set ℝ, Qd D →
      Qd ((E.extended.connection T).aF ⁻¹' D))
    (Y : aKh (E.extended.metric T))
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ Y.carrier) :
    ∃ (L : Set (E.extended.slice T).carrier) (a : ℝ),
      Qd L ∧ L ⊆ Y.cap.carrier ∧ a ∈ Ioo (0 : ℝ) 1 ∧
      Y.iG.cylinder.tail Y.aJb_side a ⊆ L ∧
      Y.cap.carrier \ L ⊆ Y.iG.carrier := by
  obtain ⟨L, side, a, hL, hLC, ha, hsub, hrest⟩ :=
    Y.cap.ycR Y.iG Y.cap.aBZ
      Y.iG.aBZ Y.aJb.cl8
  have heq : side = Y.aJb_side := by
    by_contra hn
    have kH : side = !Y.aJb_side := by
      cases side <;> cases h : Y.aJb_side <;> simp_all
    obtain ⟨k, _, hk⟩ := e.pV6 kZ Y n htail a ha
    exact e.ec3 k hL
      ((hk k le_rfl).trans (kH ▸ hsub))
  exact ⟨L, a, hL, hLC, ha, heq ▸ hsub, hrest⟩
theorem x9F (e : av6 K)
    (kZ : ∀ D : Set ℝ, Qd D →
      Qd ((E.extended.connection T).aF ⁻¹' D))
    (Y : aKh (E.extended.metric T))
    {X : Set (E.extended.slice T).carrier} (hX : IsClosed X)
    (cW : Qd (frontier X)) (hXY : X ⊆ Y.carrier)
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X) :
    Y.carrier = K.component := by
  let Z := X \ Y.cap.carrier
  have b4N : IsClosed Z := hX.inter Y.cap.rO.isClosed_compl
  have iAE : Z ⊆ Y.iG.carrier := by
    intro x hx
    exact (Y.aCZ_union ▸ hXY hx.1).resolve_left hx.2
  have hcap : Qd (closure Y.cap.carrier) :=
    Y.cap.fZb (E.extended.connection T) kZ
  have cAi : Qd (frontier Z) := by
    apply (cW.union hcap).of_isClosed_subset isClosed_frontier
    intro x hx
    rcases frontier_inter_subset X Y.cap.carrierᶜ hx with hx | hx
    · exact Or.inl hx.1
    · exact Or.inr (frontier_subset_closure (by simpa only [frontier_compl] using hx.2))
  obtain ⟨m, hm⟩ := e.jWp kZ Y.cap
  have ycT : Subtype.val '' e.tail (max n m) ⊆ Z := by
    intro x hx
    exact ⟨htail (image_mono (e.nested (le_max_left _ _)) hx),
      fun hc => disjoint_left.mp (hm (max n m) (le_max_right _ _)) hx hc⟩
  let iG : auu (E.extended.metric T) Z :=
    { Y.iG with aCA := iAE }
  obtain ⟨side, a, k, ha, _, _, hclosed, _, dqu⟩ :=
    e.l7y b4N cAi iG (max n m) ycT
  have kH : side = !Y.aJb_side := by
    by_contra hn
    have heq : side = Y.aJb_side := by
      cases side <;> cases h : Y.aJb_side <;> simp_all
    obtain ⟨l, _, hl⟩ := e.pV6 kZ Y n (htail.trans hXY) a ha
    obtain ⟨x, hx⟩ := (e.ec2 (max k l)).nonempty
    have hleft := (Y.iG.cylinder.a3d Y.aJb_side ha).mp
      (show x ∈ Y.iG.cylinder.tail Y.aJb_side a from
        heq ▸ dqu (max k l) (le_max_left _ _) hx)
    have hright := (Y.iG.cylinder.a3d (!Y.aJb_side) ha).mp
      (hl (max k l) (le_max_right _ _) hx)
    cases h : Y.aJb_side <;> simp only [h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true] at hleft hright <;> linarith [hleft.2, hright.2]
  obtain ⟨L, b, hL, hLC, hb, aph, hrest⟩ :=
    e.ycS kZ Y n (htail.trans hXY)
  have cTi : IsClosed (Y.iG.cylinder.aN3 (!Y.aJb_side) b) :=
    Y.iG.cylinder.l7w (!Y.aJb_side) ha hb
      (by simpa only [iG, kH] using hclosed)
  have ajU : Y.iG.carrier ⊆ L ∪ Y.iG.cylinder.aN3 (!Y.aJb_side) b := by
    intro x hx
    by_cases ha' : x ∈ Y.iG.cylinder.tail Y.aJb_side b
    · exact Or.inl (aph ha')
    · right
      apply (Y.iG.cylinder.bDv (!Y.aJb_side) hb).mpr
      refine ⟨hx, ?_⟩
      have hn : ¬ (if Y.aJb_side then b < (Y.iG.cylinder.inverse x).2
          else (Y.iG.cylinder.inverse x).2 < b) :=
        fun h => ha' ((Y.iG.cylinder.a3d Y.aJb_side hb).mpr ⟨hx, h⟩)
      cases h : Y.aJb_side <;> simp only [h, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, if_false, if_true, not_lt] at hn ⊢ <;> exact hn
  have eur : Y.carrier = L ∪ Y.iG.cylinder.aN3 (!Y.aJb_side) b := by
    apply Subset.antisymm
    · intro x hx
      rcases Y.aCZ_union ▸ hx with hc | ht
      · by_cases hxL : x ∈ L
        · exact Or.inl hxL
        · exact ajU (hrest ⟨hc, hxL⟩)
      · exact ajU ht
    · exact union_subset (hLC.trans Y.dbn)
        (fun _ hx => Y.iG_subset ((Y.iG.cylinder.bDv
          (!Y.aJb_side) hb).mp hx).1)
  have izh : IsClosed Y.carrier := eur ▸ hL.isClosed.union cTi
  have gJU : IsOpen Y.carrier := Y.aCZ_union ▸
    Y.cap.rO.union Y.iG.rO
  obtain ⟨x, hx⟩ := (e.ec2 n).nonempty
  have hxY := hXY (htail hx)
  have hxK : x ∈ K.component := by
    obtain ⟨z, _, rfl⟩ := hx
    exact z.property
  have xO : Y.carrier = connectedComponent x := by
    apply Subset.antisymm (Y.connected.isPreconnected.subset_connectedComponent hxY)
    have kO : Disjoint (connectedComponent x) (frontier Y.carrier) := by
      rw [(show IsClopen Y.carrier from ⟨izh, gJU⟩).frontier_eq]
      exact disjoint_empty _
    exact (Poincare.Topology.beV
      isPreconnected_connectedComponent kO
      ⟨x, mem_connectedComponent, gJU.interior_eq.symm ▸ hxY⟩).trans interior_subset
  exact xO.trans ((connectedComponent_eq (K.arX ▸ hxK)).symm.trans
    K.arX.symm)
end PoincareMT.av6
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qh M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem pWi (Q : arM H)
    (aHs : anJ * H.epsilon ≤ 1 / 200)
    (K : aRs Q.extension) (e : av6 K)
    (X : Set (Q.extension.extended.slice T).carrier)
    (iG : auu (Q.extension.extended.metric T) X)
    (q : ℝ) (hclosed : IsClosed X) (xO : X ⊆ K.component)
    (cW : ∀ x ∈ frontier X, Q.arD x = q)
    {x : (Q.extension.extended.slice T).carrier} (hx : x ∈ X)
    (ae8 : H.r₀⁻¹ ^ 2 < Q.arD x)
    (tW : 2 * H.constant * q ≤ Q.arD x) :
    ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x := by
  rcases Q.jXv K e (xO hx) ae8 with
    ach | ⟨cap, hepsilon, hconstant, _, lP⟩
  · exact ach
  · have aLX := cap.aWy lP
    have hcap := Q.yb2 cap X q hclosed cW
      ⟨x, aLX, hx⟩ hconstant ⟨x, aLX, tW⟩
    exact (cap.pWn iG
      (hepsilon.trans_le aHs) iG.aBZ
      (hcap.trans (interior_subset.trans iG.aCA))).elim
theorem yb7
    (Q : arM H)
    (aHs : anJ * H.epsilon ≤ 1 / 200)
    (K : aRs Q.extension) (e : av6 K)
    (X : Set (Q.extension.extended.slice T).carrier)
    (iG : auu (Q.extension.extended.metric T) X)
    (q : ℝ) (hq : H.r₀⁻¹ ^ 2 < q) (hconstant : 1 ≤ H.constant)
    (hclosed : IsClosed X) (xO : X ⊆ K.component)
    (cW : ∀ x ∈ frontier X, Q.arD x = q)
    (N : aIR Q.extension (anJ * H.epsilon))
    (hcenter : N.center ∈ X)
    (tW : 4 * H.constant * q ≤ Q.arD N.center) :
    N.carrier ⊆ interior X ∧ ∀ x ∈ N.carrier,
      ∃ P : aIR Q.extension (anJ * H.epsilon), P.center = x := by
  have hqpos : 0 < q := lt_of_le_of_lt (sq_nonneg _) hq
  have oW : q ≤ 2 * H.constant * q := by
    nlinarith [mul_le_mul_of_nonneg_right hconstant hqpos.le]
  have dny (x) (hx : x ∈ N.carrier) : 2 * H.constant * q < Q.arD x := by
    have h := (N.iAq
      aHs hx).1
    rw [← Q.bcI] at h
    linarith
  have hdisjoint : Disjoint N.carrier (frontier X) := by
    refine disjoint_left.mpr fun x hx hxf => ?_
    exact (oW.trans_lt (dny x hx)).ne' (cW x hxf)
  have hsub : N.carrier ⊆ interior X := by
    apply Poincare.Topology.beV
      N.c06 hdisjoint
    refine ⟨N.center, N.abQ N.aay, ?_⟩
    by_contra hni
    exact disjoint_left.mp hdisjoint
      (N.abQ N.aay)
      ⟨subset_closure hcenter, hni⟩
  refine ⟨hsub, fun x hx => ?_⟩
  exact Q.pWi aHs K e X iG q hclosed xO
    cW (interior_subset (hsub hx)) (hq.trans (oW.trans_lt (dny x hx)))
    (dny x hx).le
end PoincareMT.arM
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem pW4 (N : d9 g)
    (hsep : N.IsSeparating) {V : Set M} (hVo : IsOpen V) (hVc : IsConnected V)
    (hfV : frontier V = N.lK)
    (alQ : ∀ K : Set M, Qd K → ¬ V ⊆ K)
    {q : M} (hqV : q ∈ V) (hq : q ∈ N.region 0 N.epsilon⁻¹) :
    ∃ D : bk1 N, D.tail = V := by
  have hVS : V ⊆ N.lKᶜ := by
    intro x hx hs
    exact (hfV.symm ▸ hs).2 (hVo.interior_eq.symm ▸ hx)
  have heq : V = connectedComponentIn N.lKᶜ q := by
    apply Subset.antisymm (hVc.isPreconnected.subset_connectedComponentIn hqV hVS)
    apply (Poincare.Topology.beV
      isPreconnected_connectedComponentIn ?_ ?_).trans interior_subset
    · apply disjoint_left.mpr
      intro x hx hxf
      exact connectedComponentIn_subset _ _ hx (hfV ▸ hxf)
    · exact ⟨q, mem_connectedComponentIn (hVS hqV), hVo.interior_eq.symm ▸ hqV⟩
  have hi := inv_pos.mpr N.epsilon_pos
  obtain ⟨p, hp⟩ := (N.aXh le_rfl hi.le (neg_lt_zero.mpr hi)).nonempty
  obtain ⟨_, _, _, _, hdis, hneg, hpos, _, _, _, _⟩ :=
    N.pO2 hsep hp hq
  refine ⟨{
    point := q
    dDY := hq
    tail := V
    arX := heq
    frontier_eq := hfV
    chb := alQ
    dDZ := ?_
    lJz := ?_ }, rfl⟩
  · rwa [heq]
  · rw [heq]
    exact hdis.mono_left hneg
theorem yd4 (N : d9 g)
    (hsep : N.IsSeparating) {V : Set M} (hVo : IsOpen V) (hVc : IsConnected V)
    (hfV : frontier V = N.lK)
    (alQ : ∀ K : Set M, Qd K → ¬ V ⊆ K) :
    (∃ D : bk1 N, D.tail = V) ∨
      (∃ D : bk1 N.reversed, D.tail = V) := by
  have hc : N.center ∈ closure V :=
    frontier_subset_closure (hfV.symm ▸ N.aay)
  obtain ⟨q, hqN, hqV⟩ := mem_closure_iff.mp hc N.carrier N.rO
    (N.abQ N.aay)
  rcases N.c01 hqN with (hneg | hs) | hpos
  · right
    apply pW4 N.reversed
      (N.yd5.mpr hsep) hVo hVc hfV alQ hqV
    simpa only [b1u, a26, neg_inv, neg_zero] using hneg
  · exact False.elim ((hfV.symm ▸ hs).2 (hVo.interior_eq.symm ▸ hqV))
  · exact Or.inl (pW4 N hsep hVo hVc hfV alQ hqV hpos)
end PoincareMT.d9
namespace PoincareMT.bcK
variable {F : uO.{u}} {T epsilon delta rho : ℝ}
  {E : awo F T} {horn : apt E epsilon}
  {N : aIR E delta}
theorem yb0 (cut : bcK horn N rho)
    (hdelta : delta < 1 / 2) (hN : N.carrier ⊆ horn.carrier) :
    (∃ D : bk1 (N.atU hdelta), D.tail = cut.carrier) ∨
      (∃ D : bk1 (N.reversed.atU hdelta), D.tail = cut.carrier) ∨
      ∃ K : Set (E.extended.slice T).carrier, Qd K ∧ K ⊆ horn.carrier ∧
        frontier K = N.lK ∧ (interior K).Nonempty := by
  obtain ⟨U, V, _, hVo, _, hVc, _, _, _, hfV, l8a, hiV, _, hVH, _, halt⟩ :=
    horn.pW3 N hdelta hN
  rcases halt with he | hcompact
  · have hVC : V = cut.carrier := he.trans cut.ybI.symm
    have alQ : ∀ K : Set (E.extended.slice T).carrier, Qd K → ¬ V ⊆ K := by
      simpa only [hVC] using cut.chb
    rcases (N.atU hdelta).yd4
        (horn.pW2 N hdelta hN) hVo hVc hfV alQ with h | h
    · exact Or.inl (by simpa only [hVC] using h)
    · exact Or.inr (Or.inl (by simpa only [N.pV4 hdelta, hVC] using h))
  · exact Or.inr (Or.inr ⟨closure V, hcompact, hVH, l8a, hiV⟩)
end PoincareMT.bcK
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bk1
variable {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {N P : d9 g}
  (C : bk1 N) (D : bk1 P)
theorem l8e
    (ach : Disjoint N.carrier P.carrier) :
    N.carrier ⊆ D.tail ∨ Disjoint N.carrier (closure D.tail) := by
  have cW : Disjoint N.carrier (frontier D.tail) := by
    rw [D.frontier_eq]
    exact ach.mono_right P.abQ
  have hcover : N.carrier ⊆ D.tail ∪ (closure D.tail)ᶜ := by
    intro x hx
    by_cases ht : x ∈ D.tail
    · exact Or.inl ht
    · exact Or.inr (fun hc => disjoint_left.mp cW hx
        ⟨hc, fun hi => ht (interior_subset hi)⟩)
  rcases N.aNT.isPreconnected.subset_or_subset
      D.foA isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcover with h | h
  · exact Or.inl h
  · exact Or.inr (disjoint_left.mpr fun _ hx => h hx)
private theorem pXa
    (hN : N.carrier ⊆ D.tail) (hP : Disjoint P.carrier (closure C.tail)) :
    C.tail ⊆ D.tail := by
  apply (Poincare.Topology.beV
    C.jXN.isPreconnected ?_ ?_).trans interior_subset
  · rw [D.frontier_eq]
    exact (hP.mono P.abQ subset_closure).symm
  · exact ⟨C.point, C.dDZ C.dDY,
      D.foA.interior_eq.symm ▸ hN C.dDY.1⟩
private theorem yen {p : M}
    (hpC : p ∈ connectedComponent N.center \ closure C.tail)
    (hpD : p ∈ connectedComponent P.center \ closure D.tail)
    (hN : N.carrier ⊆ D.tail) (hP : P.carrier ⊆ C.tail) : False := by
  have hret : connectedComponent N.center \ closure C.tail ⊆
      connectedComponent P.center \ closure D.tail := by
    rw [D.yed hpD]
    apply C.pW8.isPreconnected.subset_connectedComponentIn hpC
    intro x hx hs
    exact hx.2 (subset_closure (hP (P.abQ hs)))
  have hi := inv_pos.mpr N.epsilon_pos
  obtain ⟨q, hq⟩ := (N.aXh le_rfl hi.le (neg_lt_zero.mpr hi)).nonempty
  have fW0 : q ∈ connectedComponent N.center \ closure C.tail :=
    ⟨N.bhJ hq.1,
      disjoint_left.mp C.l7p hq⟩
  exact (hret fW0).2 (subset_closure (hN hq.1))
theorem yef
    (ach : Disjoint N.carrier P.carrier) {p : M}
    (hpC : p ∈ connectedComponent N.center \ closure C.tail)
    (hpD : p ∈ connectedComponent P.center \ closure D.tail) :
    Disjoint C.tail D.tail ∨ C.tail ⊆ D.tail ∨ D.tail ⊆ C.tail := by
  rcases D.l8e ach with hN | hN
  · rcases C.l8e ach.symm with hP | hP
    · exact False.elim (C.yen D hpC hpD hN hP)
    · exact Or.inr (Or.inl (C.pXa D hN hP))
  · rcases C.l8e ach.symm with hP | hP
    · exact Or.inr (Or.inr (D.pXa C hP hN))
    · left
      apply disjoint_left.mpr
      intro x hxC hxD
      have hsub : C.tail ⊆ D.tail := by
        apply (Poincare.Topology.beV
          C.jXN.isPreconnected ?_
          ⟨x, hxC, D.foA.interior_eq.symm ▸ hxD⟩).trans interior_subset
        rw [D.frontier_eq]
        exact (hP.mono P.abQ subset_closure).symm
      exact disjoint_left.mp hN C.dDY.1
        (subset_closure (hsub (C.dDZ C.dDY)))
end PoincareMT.bk1
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal
theorem pW9 {rho delta C h : ℝ}
    (jD : 0 < rho) (hC : 0 < C) (hh : 0 < h)
    (hdelta : delta ≤ 1 / 200)
    (hhd : h ≤ rho * delta) (hhC : h ≤ rho / (2 * C)) :
    32 * C * rho⁻¹ ^ 2 < h⁻¹ ^ 2 / 2 := by
  have ha : h ≤ rho / 200 := by
    calc
      h ≤ rho * delta := hhd
      _ ≤ rho * (1 / 200) := mul_le_mul_of_nonneg_left hdelta jD.le
      _ = rho / 200 := by ring
  have hb : 2 * C * h ≤ rho := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * C)).mp hhC]
  have hprod := mul_le_mul ha hb (by positivity : 0 ≤ 2 * C * h)
    (by positivity : 0 ≤ rho / 200)
  have cQ : 64 * C * h ^ 2 < rho ^ 2 := by
    nlinarith [mul_pos hC (sq_pos_of_pos hh)]
  apply (mul_lt_mul_iff_left₀ (mul_pos (sq_pos_of_pos jD) (sq_pos_of_pos hh))).mp
  have hleft : 32 * C * rho⁻¹ ^ 2 * (rho ^ 2 * h ^ 2) = 32 * C * h ^ 2 := by
    field_simp
  have hright : h⁻¹ ^ 2 / 2 * (rho ^ 2 * h ^ 2) = rho ^ 2 / 2 := by
    field_simp
  rw [hleft, hright]
  linarith
end PoincareMT.alE.Terminal
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T} (horn : apt E epsilon)
theorem yeh
    {delta rho C h : ℝ} (N : aIR E delta)
    (hdelta : delta ≤ 1 / 200) (jD : 0 < rho) (hC : 0 < C) (hh : 0 < h)
    (hhd : h ≤ rho * delta) (hhC : h ≤ rho / (2 * C))
    (oW : (E.extended.connection T).aF N.center = h⁻¹ ^ 2)
    (fq : ∀ x ∈ horn.aa4,
      (E.extended.connection T).aF x < 32 * C * rho⁻¹ ^ 2)
    (nZ : (N.carrier ∩ horn.carrier).Nonempty) : N.carrier ⊆ horn.carrier := by
  have kF : delta < 1 / 2 := by linarith
  apply horn.pO0 (N.atU kF).aNT.isPreconnected
    nZ
  apply disjoint_left.mpr
  intro x hx hb
  have jG := ((N.atU kF).pWY
    (E.extended.connection T) hdelta hx).1
  change (E.extended.connection T).aF N.center / 2 ≤
    (E.extended.connection T).aF x at jG
  rw [oW] at jG
  exact (not_lt_of_ge ((alE.Terminal.pW9
    jD hC hh hdelta hhd hhC).le.trans jG)) (fq x hb)
end PoincareMT.apt
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.av6
theorem x0I :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {T : ℝ}
        (E : awo F T) (K : aRs E)
        (e : av6 K) (A : aKf.{u})
        {epsilon C B : ℝ},
        0 < epsilon → 0 < C → epsilon ≤ ε₀ → epsilon ≤ A.l8 →
        (∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x) →
        (∀ D : Set ℝ, Qd D →
          Qd ((E.extended.connection T).aF ⁻¹' D)) →
        (∀ x : (E.extended.slice T).carrier,
          B < (E.extended.connection T).aF x →
            aRg (F := E.extended) T x epsilon C) →
        ∃ Hn : apt E epsilon,
          Hn.carrier ⊆ K.component ∧ ∃ n : ℕ, Subtype.val '' e.tail n ⊆ Hn.carrier := by
  obtain ⟨ε₁, hε₁, cQ, ach⟩ := x0e.{u}
  obtain ⟨ε₂, hε₂, _, bSo⟩ := xZ9.{u}
  obtain ⟨ε₃, hε₃, _, aC5⟩ :=
    aaz.x0t.{u}
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃),
    (min_le_left _ _).trans cQ, ?_⟩
  intro F T E K e A epsilon C B hepsilon hC hε hA jG kZ ae8
  have hb : epsilon ≤ ε₁ ∧ epsilon ≤ ε₂ ∧ epsilon ≤ ε₃ := by
    simpa only [le_min_iff] using hε
  have l4W : epsilon < 1 / 2 := (hb.1.trans cQ).trans_lt (by norm_num)
  obtain ⟨k, hk⟩ := ach E K e A hepsilon hC hb.1 hA jG kZ ae8
  obtain ⟨X, iG, ajU, side, a, ha, hclosed, kF, hdir⟩ :=
    e.x0J A hepsilon hC hA jG kZ ae8 k
  have pSr : ∀ x ∈ iG.cylinder.aN3 side a,
      ∃ N : aIR E epsilon, N.center = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := kF hx
    exact hk k le_rfl y hy
  obtain ⟨k₁, hk₁⟩ := hdir a ha
  have w7 : Subtype.val '' e.tail k₁ ⊆ iG.cylinder.aN3 side a :=
    (hk₁ k₁ le_rfl).trans (iG.cylinder.jWs side ha)
  obtain ⟨n, _, hn⟩ := bSo E K e hb.2.1 jG kZ k₁ ∅ isCompact_empty
  obtain ⟨x, hx⟩ := (e.jWq (max n k₁)).nonempty
  have clC : (x : (E.extended.slice T).carrier) ∈ iG.cylinder.aN3 side a :=
    w7 ⟨x, e.nested (le_max_right n k₁) hx, rfl⟩
  obtain ⟨N, baI⟩ := pSr x clC
  have c26 : N.carrier ⊆ iG.cylinder.aN3 side a :=
    (hn (max n k₁) (le_max_left _ _) x hx N baI).1.trans w7
  have hNU : N.carrier ⊆ iG.carrier := fun y hy =>
    ((iG.cylinder.bDv side ha).mp (c26 hy)).1
  let Ns := N.atU l4W
  have hsep : Ns.IsSeparating := Ns.pSc iG.cylinder
    iG.rO side ha hclosed hNU (N.abQ.trans c26)
  have hUeq : iG.carrier = (iG.chain.aeA : Set (E.extended.slice T).carrier) :=
    iG.aCZ_chain_union
  have hP : ∃ P : ae2 iG.carrier, P.asu = N.lK := by
    rw [hUeq]
    exact aC5 iG.chain Ns (ajU.symm ▸ hb.2.2) hb.2.2
      (hUeq ▸ hNU) hsep
  obtain ⟨P, gJa⟩ := hP
  obtain ⟨bcM, a98, aFO, b, hb, izp⟩ :=
    iG.cylinder.pSl P side ha hclosed
      (gJa ▸ N.abQ.trans c26)
  have izq : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨r, hr, hsmooth⟩ := P.pSj bcM izq
  have hzero (q : aZ) :
      P.c25 bcM (1 / 2) (q, 0) = P.coordinate (q, 1 / 2) := by
    cases bcM <;> simp [ae2.c25, ae2.cb6]
  have fq : P.c25 bcM (1 / 2) ''
      (univ ×ˢ ({0} : Set ℝ)) = P.asu := by
    ext y
    constructor
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht : t = 0 := ht
      subst t
      exact ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, (hzero q).symm⟩
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht : t = 1 / 2 := ht
      subst t
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, hzero q⟩
  let Hn : apt E epsilon := {
    carrier := P.aN3 bcM (1 / 2)
    coordinate := P.jWr bcM izq
    parameterization := P.c25 bcM (1 / 2)
    aLn := P.pR6 bcM izq
    collar := r
    bm3 := hr
    chV := hsmooth
    ecQ := P.pSi iG.rO bcM izq
    proper := fun L hL => P.pR7 bcM izq a98 hL
    aa4 := N.lK
    cKb := gJa.symm.trans fq.symm
    tZ := ⟨N, rfl⟩
    cKc := fun y hy => pSr y (aFO hy) }
  obtain ⟨n, hn⟩ := hdir b hb
  refine ⟨Hn, ?_, n, (hn n le_rfl).trans izp⟩
  intro y hy
  obtain ⟨z, _, rfl⟩ := kF (aFO hy)
  exact z.property
end PoincareMT.av6
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ah5
theorem xdm
    {epsilon ell : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (A : a4w)
    (g : RiemannianMetric 3 cZ) (Q : ℝ) (hQ : 0 < Q)
    (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 24)
    (hell : 0 < ell) (atN : ell < epsilon⁻¹)
    (lZ : fUv A g epsilon Q N) (q : aZ) :
    g.ball (N.coordinate (q, 0)) (ell / (2 * Real.sqrt Q)) ⊆ N.carrier := by
  let G : RiemannianMetric 3 cZ := M13.ado g Q hQ
  have abK : acF epsilon 0 (oP G N.coordinate) := lZ
  have hball := M13.homothety_ball_image g G
    (Diffeomorph.refl (𝓡 3) cZ ∞) Q hQ
    (M13.aNS g Q hQ) (N.coordinate (q, 0))
    (ell / (2 * Real.sqrt Q))
  have hroot : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have aao : Real.sqrt Q * (ell / (2 * Real.sqrt Q)) = ell / 2 := by
    field_simp
  change id '' g.ball (N.coordinate (q, 0)) (ell / (2 * Real.sqrt Q)) =
    G.ball (N.coordinate (q, 0)) (Real.sqrt Q * (ell / (2 * Real.sqrt Q))) at hball
  rw [image_id, aao] at hball
  rw [hball]
  exact N.w8o G he aZV
    (by norm_num) hell atN abK q
theorem xcq
    {epsilon : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (A : a4w)
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (hcomplete : mC g) (hR : Continuous D.aF)
    (Q : ℝ) (hQ : 0 < Q) (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 24)
    (atN : 8 < epsilon⁻¹) (lZ : fUv A g epsilon Q N)
    (q : aZ) (hscalar : Q / 2 < D.aF (N.coordinate (q, 0)))
    (y : cZ)
    (hy : y ∈ g.ball (N.coordinate (q, 0)) (1 / (2 * Real.sqrt Q))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 2 / Real.sqrt Q ∧
      aem g D (g.ball y r) = r⁻¹ ^ 2 ∧
      closure (g.ball y r) ⊆ N.carrier ∧ Qd (closure (g.ball y r)) := by
  have hcomm (a b : cZ) : g.edist a b = g.edist b a :=
    @edist_comm cZ g.toEMetricSpace.toPseudoEMetricSpace a b
  have adp (a b c : cZ) :
      g.edist a c ≤ g.edist a b + g.edist b c :=
    @edist_triangle cZ g.toEMetricSpace.toPseudoEMetricSpace a b c
  have afe : Continuous (fun z : cZ => g.edist y z) :=
    (@continuous_edist cZ g.toEMetricSpace.toPseudoEMetricSpace).comp
      (continuous_const.prodMk continuous_id)
  let p := N.coordinate (q, 0)
  let b := 2 / Real.sqrt Q
  let d := 1 / (2 * Real.sqrt Q)
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hb : 0 < b := div_pos (by norm_num) yT
  have hd : 0 < d := div_pos (by norm_num) (mul_pos (by norm_num) yT)
  have hdb : d < b := by
    dsimp only [b, d]
    rw [div_mul_eq_div_div]
    exact (div_lt_div_iff_of_pos_right yT).mpr (by norm_num)
  have hy' : g.edist p y < ENNReal.ofReal d := hy
  have a5s : p ∈ g.ball y b := by
    change g.edist y p < ENNReal.ofReal b
    rw [hcomm y p]
    exact hy'.trans_le (ENNReal.ofReal_le_ofReal hdb.le)
  have hcompact := Proofs.M09.bri g hcomplete y b
  have hbounded : BddAbove (range fun z : g.ball y b => D.aF z.1) := by
    rw [← image_eq_range]
    exact (hcompact.bddAbove_image hR.continuousOn).mono (image_mono subset_closure)
  have hsup : D.aF p ≤ aem g D (g.ball y b) :=
    le_csSup hbounded ⟨⟨p, a5s⟩, rfl⟩
  have xdn : b ^ 2 = 4 / Q := by
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt hQ.le]
    norm_num
  have mD : 1 ≤ b ^ 2 * aem g D (g.ball y b) := by
    have bFM : Q / 2 < aem g D (g.ball y b) := hscalar.trans_le hsup
    have h := mul_lt_mul_of_pos_left bFM (div_pos (by norm_num : (0 : ℝ) < 4) hQ)
    have htwo : (4 / Q) * (Q / 2) = 2 := by field_simp; ring
    rw [htwo, ← xdn] at h
    linarith
  have hclosed : closure (g.ball y b) ⊆ {z : cZ | g.edist y z ≤ ENNReal.ofReal b} :=
    closure_minimal (fun z hz => (show g.edist y z < ENNReal.ofReal b from hz).le)
      (isClosed_le afe continuous_const)
  have o9 := N.xdm A g Q hQ
    he aZV (by norm_num : (0 : ℝ) < 8) atN lZ q
  have hsize : d + b ≤ 8 / (2 * Real.sqrt Q) := by
    dsimp only [d, b]
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    rw [← add_div]
    exact (div_le_div_iff_of_pos_right yT).mpr (by norm_num)
  have lU : closure (g.ball y b) ⊆ N.carrier := by
    intro z hz
    apply o9
    change g.edist p z < ENNReal.ofReal (8 / (2 * Real.sqrt Q))
    calc
      g.edist p z ≤ g.edist p y + g.edist y z := adp p y z
      _ ≤ g.edist p y + ENNReal.ofReal b :=
        add_le_add le_rfl (show g.edist y z ≤ ENNReal.ofReal b from hclosed hz)
      _ < ENNReal.ofReal d + ENNReal.ofReal b :=
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hy'
      _ = ENNReal.ofReal (d + b) := (ENNReal.ofReal_add hd.le hb.le).symm
      _ ≤ ENNReal.ofReal (8 / (2 * Real.sqrt Q)) := ENNReal.ofReal_le_ofReal hsize
  obtain ⟨r, hr, hrb, jg, iun⟩ :=
    lN.lSI g D hcomplete hR y hb mD
  exact ⟨r, hr, hrb, jg,
    (closure_mono (fun z hz => hz.trans_le (ENNReal.ofReal_le_ofReal hrb))).trans lU,
    iun⟩
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w9S (P : aov)
    {g₀ : k5} (E : agj g₀)
    (NC : cSS E.flow)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (htone : Tendsto t atTop (𝓝 1))
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    ∀ N : nJ (L.limit.flow.metric 0), N.connection = L.limit.flow.connection 0 →
      IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
      ∀ᶠ k in atTop,
        let f : L.limit.rS.carrier → cZ := fun z =>
          ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        ∀ y ∈ closure N.carrier, ∀ r : ℝ, 0 < r →
          aem (E.flow.metric (t (L.subsequence k)))
            (E.flow.connection (t (L.subsequence k)))
              ((E.flow.metric (t (L.subsequence k))).ball (f y) r) = r⁻¹ ^ 2 →
          ENNReal.ofReal (NC.kappa / 8 * r ^ 3) ≤
            m7 (E.flow.metric (t (L.subsequence k)))
              ((E.flow.metric (t (L.subsequence k))).ball (f y) r) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  intro N aeS hcompact hU
  obtain ⟨a, _, _, ha, _, _, _, k₀, _, hfloor⟩ :=
    pzt P E t x ht hR L j N aeS hcompact hU
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : Tendsto Q atTop atTop := by
    simpa only [Q, cCa, Function.comp_def] using
      hR.comp L.ahP.tendsto_atTop
  have tW := (Tendsto.const_mul_atTop ha hQ).eventually
    (eventually_ge_atTop (max (NC.radius⁻¹ ^ 2) 2))
  have htime := (htone.comp L.ahP.tendsto_atTop).eventually
    (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop k₀, tW, htime] with k hk lrn htk
  dsimp only
  intro y hy r hr jg
  apply E.w8s P.curvature NC
    (ht (L.subsequence k)) htk.le hr _ jg
  exact lrn.trans ((hfloor k hk).1 y hy).1
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem w3b
    (g : ℕ → RiemannianMetric 3 (Qb ℝ (Fin 3)))
    (D : ∀ n, aO (g n)) (epsilon : ℕ → ℝ)
    (B : ℕ → abl) (q : ℕ → aZ)
    {t : ℝ} (ht : t ∈ Ico 0 1)
    (he : ∀ n, 0 < epsilon n) (hk : ∀ n, 2 ≤ ⌊(epsilon n)⁻¹⌋₊)
    (lZ : ∀ n, acF (epsilon n) t (B n))
    (hlim : Tendsto epsilon atTop (𝓝 0))
    (hcoeff : ∀ n (i j : Fin 3),
      (fun p : Qb ℝ (Fin 3) => (g n).inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
      (fun p => vh (B n)
        (chartAt (Qb ℝ (Fin 2)) (q n)) (wP p) i j)) :
    Tendsto (fun n => (D n).iQ 0) atTop (𝓝 (1 / (1 - t))) := by
  let model := ayN t ht.2
  let cB7 := eUl t ht.2
  have nQ (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) :
      Tendsto (fun n => iteratedFDeriv ℝ r (fun p : Qb ℝ (Fin 3) =>
        (g n).inner p (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun p : Qb ℝ (Fin 3) => model.inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0)) := by
    apply jQS
    intro a
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hbound (n : ℕ) :
        ‖iteratedFDeriv ℝ r (fun p : Qb ℝ (Fin 3) => (g n).inner p
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))
            0 (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k)) -
          iteratedFDeriv ℝ r (fun p : Qb ℝ (Fin 3) => model.inner p
            (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))
            0 (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))‖ ≤ 52 * epsilon n := by
      have hr' : (r : ℕ∞ω) ≤ ∞ := by norm_cast; exact le_top
      have hsub := iteratedFDeriv_sub_apply
        ((fmg (g n) 0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)).of_le hr')
        ((fmg model 0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)).of_le hr')
      have hsv := congrArg (fun A => A (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))) hsub
      have hb := (lZ n).w3c
        (he n) (by linarith [ht.1]) ht.2 (q n) (hk n) (g n) i j (hcoeff n i j) hr a
      exact ((congrArg abs hsv).symm.trans_lt hb).le
    exact squeeze_zero (fun n => norm_nonneg _) hbound
      (by simpa only [mul_zero] using hlim.const_mul 52)
  have hnorm := aO.e9j
    D cB7 0 (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis nQ
  have oq : cB7.iQ 0 = 1 / (1 - t) := by
    have h := lRi t ht.2 cB7 (q 0) 0
    simpa only [← Prod.zero_eq_mk, map_zero] using h
  exact oq ▸ hnorm
theorem w3d {t : ℝ} (ht : t ∈ Ico 0 1) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ (g : RiemannianMetric 3 cZ) (D : aO g)
        (x : cZ) (N : ah5 epsilon⁻¹ x) (q : aZ),
        acF epsilon t (oP g N.coordinate) →
          1 / (2 * (1 - t)) < D.iQ (N.coordinate (q, 0)) := by
  classical
  by_contra h
  push Not at h
  have hbad (n : ℕ) := h (min (1 / 4) (1 / ((n : ℝ) + 1))) (by positivity)
  choose epsilon he dqf g D x N q lZ cQ using hbad
  have hk (n : ℕ) : 2 ≤ ⌊(epsilon n)⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div, le_div_iff₀ (he n)]
    have aiw := (dqf n).trans (min_le_left _ _)
    norm_num
    linarith
  have as4 : Tendsto epsilon atTop (𝓝 0) :=
    squeeze_zero (fun n => (he n).le)
      (fun n => (dqf n).trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : (wP (0 : Qb ℝ (Fin 3))).2 ∈
      Ioo (-(epsilon n)⁻¹) (epsilon n)⁻¹ := by
    simp only [map_zero, Prod.snd_zero, mem_Ioo]
    exact ⟨neg_neg_of_pos (inv_pos.mpr (he n)), inv_pos.mpr (he n)⟩
  have hz (q : aZ) : ak1 q 0 = (q, 0) := by
    change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm (wP 0).1,
      (wP 0).2) = _
    rw [map_zero]
    apply Prod.ext
    · have h := (chartAt (Qb ℝ (Fin 2)) q).left_inv
        (mem_chart_source (Qb ℝ (Fin 2)) q)
      simpa only [aLa, Prod.fst_zero] using h
    · rfl
  have hreal (n : ℕ) :=
    (N n).lRj (g n) (D n) (q n) (hp n)
  choose G DG hG hnorm using hreal
  have abE := w3b G DG epsilon
    (fun n => oP (g n) (N n).coordinate) q ht he hk lZ as4
    (fun n i j => (N n).jQT
      (g n) (q n) (hp n) (G n) (hG n) i j)
  have kF : 1 / (2 * (1 - t)) < 1 / (1 - t) := by
    have htpos : 0 < 1 - t := sub_pos.mpr ht.2
    field_simp
    nlinarith
  obtain ⟨n, hn⟩ := (abE.eventually (eventually_gt_nhds kF)).exists
  rw [hnorm n, hz] at hn
  exact not_lt_of_ge (cQ n) hn
end PoincareMT.lN
namespace PoincareMT.agj
theorem w25
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {t : ℝ}
    (ht : t ∈ Ico 0 E.flow.base.lifetime) :
    ∃ K : Set cZ, Qd K ∧ ∀ x, x ∉ K →
      1 / (2 * (1 - t)) < (E.flow.connection t).aF x := by
  obtain ⟨delta, hdelta, hfloor⟩ :=
    lN.w3d (E.aNY ▸ ht)
  obtain ⟨C⟩ := E.asymptotic t ht delta hdelta
  refine ⟨C.fk6, C.compact, ?_⟩
  intro x hx
  obtain ⟨N, hN⟩ := C.patches x hx
  obtain ⟨q, hq⟩ := N.brd
  have lZ : acF delta t
      (oP (E.flow.metric t) N.coordinate) := by
    obtain ⟨hsmooth, bound, hbound, nQ⟩ := hN
    have htime : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
    refine ⟨?_, bound, hbound, ?_⟩
    · simpa only [zero_add, div_one, one_mul] using hsmooth t htime
    · simpa only [zero_add, div_one, one_mul] using nQ t htime
  have hnorm := hfloor delta hdelta le_rfl (E.flow.metric t) (E.flow.connection t)
    x N q lZ
  rw [hq] at hnorm
  exact hnorm.trans_le
    ((E.flow.connection t).lRk
      (P.acO 3 cZ _ _) x (E.bk5 t ht x))
end PoincareMT.agj
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.abvW
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {R S T D : Set X} {j : V2 → X}
    (P : uY e R j) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (hD : j '' Disk ⊆ D) {y : X} (B : aes e D T y true)
    (σ : ℝ)
    (hS : ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ S ↔ (B.coordinates z).1.2 = 0)
    (cW : ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔
      ((B.coordinates z).1.2 = 0 ∧ 0 ≤ σ * (B.coordinates z).1.1) ∨
      ((B.coordinates z).1.1 = 0 ∧ 0 ≤ (B.coordinates z).1.2))
    (H : Rim ≃ₜ Rim) (hH : H.f8) (h : V2 → V2)
    (hh : ∀ z : Rim, (H z : V2) = h z)
    (side : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {p : ℝ → X} (hp : e5 e p (Icc a b)) (hpi : InjOn p (Icc a b))
    (hps : MapsTo p (Icc a b) B.chart.source)
    (hpc : MapsTo (B.chart ∘ p) (Icc a b) B.coordinates.source)
    (hcenter : ∀ s ∈ Icc a b, p s = j (h (aEg side s))) :
    ∃ (w : ℝ) (g : P2 → P2), 0 < w ∧ w ≤ 1 / 2 ∧
      fF g (Icc (-w) w ×ˢ Icc a b) ∧
      InjOn g (Icc (-w) w ×ˢ Icc a b) ∧
      MapsTo g (Icc (-w) w ×ˢ Icc a b)
        (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ s ∈ Icc a b, g (0, s) = (s, 0)) ∧
      (∀ z ∈ Icc (-w) w ×ˢ Icc a b, (g z).2 = 0 ↔ z.1 = 0) ∧
      ∀ z ∈ Icc (-w) w ×ˢ Icc a b,
        (P.map (h (aEg side (g z).1), (g z).2) ∈ S ↔ p z.2 ∈ S) ∧
        (P.map (h (aEg side (g z).1), (g z).2) ∈ T ↔ p z.2 ∈ T) := by
  have harm (s) (hs : s ∈ Icc a b) : aEg side s ∈ Rim :=
    (e3S side ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
  have hc (s) (hs : s ∈ Icc a b) : h (aEg side s) ∈ Rim :=
    hh ⟨_, harm s hs⟩ ▸ (H ⟨_, harm s hs⟩).property
  have hpD : MapsTo p (Icc a b) (j '' Disk) := by
    intro s hs
    exact ⟨_, sphere_subset_closedBall (hc s hs), (hcenter s hs).symm⟩
  have hpf : MapsTo p (Icc a b) (frontier R) := by
    intro s hs
    rw [hcenter s hs, ← P.central _ (sphere_subset_closedBall (hc s hs))]
    exact (P.proper _ ⟨sphere_subset_closedBall (hc s hs), by norm_num⟩).mpr (hc s hs)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := aa2 hab
  obtain ⟨F, hF, hFi, hFf, hF0, avB, bUO⟩ := B.abv9 hD
    he.cover σ hS cW K hK (hKs.symm ▸ hp) (hKs.symm ▸ hpi)
    (hKs.symm ▸ hps) (hKs.symm ▸ hpc) (hKs.symm ▸ hpD) (hKs.symm ▸ hpf)
  let F' : P2 → X := fun z => F (z.2, z.1)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ :=
    (aa2 (by norm_num : (-1 : ℝ) < 1)).prod (aa2 hab)
  let swap : P2 →ᴬ[ℝ] P2 := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
  have hswap : MapsTo swap (I ×ˢ Icc a b) (K.space ×ˢ I) :=
    fun z hz => ⟨hKs.symm.subset hz.2, hz.1⟩
  have hF' : e5 e F' (I ×ˢ Icc a b) :=
    hLs ▸ hF.afH L hL
      ⟨L, hL, rfl, L.wY swap⟩ (fun z hz => hswap (hLs.subset hz))
  obtain ⟨v, q, hv, cbM, hq, hqi, aMB, hq0, hqF, ajO⟩ :=
    P.abwa he hopen hab hF'
      (fun z hz u hu hzu => Prod.swap_injective (hFi (hswap hz) (hswap hu) hzu))
      (fun z hz => hFf (hswap hz)) (fun s => h (aEg side s)) hc
      (fun s hs => (hF0 s (hKs.symm.subset hs)).trans (hcenter s hs))
      (fun z hz => avB (z.2, z.1) (hswap hz))
  obtain ⟨q', hq', hq'i, abwd, m1b⟩ := abwe H hH hq hqi aMB
  have ilC (s) (hs : s ∈ Icc a b) : q' (0, s) = (aEg side s, 0) := by
    have hmem : (0, s) ∈ Icc (-v) v ×ˢ Icc a b := ⟨⟨by linarith, hv.le⟩, hs⟩
    rw [m1b _ hmem]
    have heq : (⟨(q (0, s)).1, (aMB hmem).1⟩ : Rim) = H ⟨_, harm s hs⟩ := by
      apply Subtype.ext
      change (q (0, s)).1 = (H ⟨aEg side s, harm s hs⟩ : V2)
      rw [hq0 s hs, hh]
    rw [heq, H.symm_apply_apply, hq0 s hs]
  have hq'z (z) (hz : z ∈ Icc (-v) v ×ˢ Icc a b) : (q' z).2 = 0 ↔ z.1 = 0 := by
    rw [m1b z hz]
    exact ajO z hz
  obtain ⟨w, g, hw, hwv, biW, hg, hgi, aQG, hg0, hgq, hgz⟩ :=
    abwb ha hab hb hv cbM side hq' hq'i abwd ilC hq'z
  have hsub : Icc (-w) w ×ˢ Icc a b ⊆ Icc (-v) v ×ˢ Icc a b := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  refine ⟨w, g, hw, biW, hg, hgi, aQG, hg0, hgz, ?_⟩
  intro z hz
  have heq : (h (aEg side (g z).1), (g z).2) = q z := by
    have wL := hgq z hz
    rw [m1b z (hsub hz)] at wL
    have heq1 := congrArg Prod.fst wL
    have heq2 := congrArg Prod.snd wL
    dsimp only at heq1 heq2
    apply Prod.ext
    · change h (aEg side (g z).1) = (q z).1
      rw [heq1, ← hh (H.symm ⟨_, (aMB (hsub hz)).1⟩), H.apply_symm_apply]
    · exact heq2
  rw [heq, hqF z (hsub hz)]
  exact bUO (z.2, z.1)
    ⟨hKs.symm.subset hz.2, ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry CategoryTheory Limits
namespace PoincareMT.aY.aeQ
universe u
local notation "V3" => (Fin 3 → ℝ)
set_option maxHeartbeats 4000000 in
theorem bgl.aaz0
    {E X : Type u} {A ι κ ν : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [Qc X] [T2Space X] [Qc A] [LocallyPathConnectedSpace A]
    [Finite κ] [Finite ν] {e : ι → Qa X V3} {R aXC : Set X}
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJK : J ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (g : E → X) (hg : e5 e g K.space) (hgR : MapsTo g K.space R)
    (F : X → E) (hFc : Continuous F) (hFK : MapsTo F R K.space)
    (hFg : ∀ x ∈ K.space, F (g x) = x) (hgF : ∀ x ∈ R, g (F x) = x)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hmark : ∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ J.space)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (hSR : (⋃ i,S i) ⊆ interior R)
    (B : bgl K g (⋃ i,S i))
    (Q : K.acf 3 → Qa X V3)
    (a : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (ha : ∀ s, EqOn ((Q s) ∘ g) (a s) (convexHull ℝ (s.1 : Set E)))
    (kO : Disjoint (⋃ i,S i) (g '' K.vertices))
    (arx : ∀ s, a4S (Q s) (⋃ i,S i) g s.1 (a s))
    (O : κ → Set X) (W : ∀ i, (A × unitInterval) ≃ₜ closure (O i))
    (hO : ∀ i, IsOpen (O i)) (hCR : ∀ i, closure (O i) ⊆ R)
    (hSO : ∀ i, S i ⊆ O i)
    (hcenter : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aa9 : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hCC : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (aoW : aXC = R \ ⋃ i,O i) (hQ : Qd aXC) (akn : j3 e aXC)
    (hno : ank e F aXC)
    (Sb : ν → Set X) (sSb : ∀ i, oG e (Sb i))
    (c3Z : Pairwise fun i j => Disjoint (Sb i) (Sb j))
    (cW : frontier aXC = frontier R ∪ ⋃ i,Sb i)
    (M : ModuleCat.{u} (ZMod 2)) [Nontrivial M] :
    ∃ bad : Set (_root_.ConnectedComponents (K.space \ g ⁻¹' ⋃ i,S i : Set E)),
      bad.Finite ∧ bad.ncard ≤ 4 * Nat.card (K.acf 3) + J.vertices.ncard ∧
      (∀ (x : aXC) (hxF : F x ∈ K.space \ g ⁻¹' ⋃ i,S i),
        _root_.ConnectedComponents.mk (⟨F x,hxF⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉ bad →
        ¬ IsZero ((TopCat.toSSet.obj (TopCat.of (connectedComponentIn aXC (x : X)))).homology M 1)) ∧
      ∀ (kdW : _root_.ConnectedComponents aXC → Set X),
        (∀ x : aXC, kdW (_root_.ConnectedComponents.mk x) = connectedComponentIn aXC (x : X)) →
        {c | IsZero ((TopCat.toSSet.obj (TopCat.of (kdW c))).homology M 1)}.ncard ≤
          4 * Nat.card (K.acf 3) + J.vertices.ncard := by
  classical
  have hgi : InjOn g K.space := by
    intro x hx y hy hxy
    exact (hFg x hx).symm.trans ((congrArg F hxy).trans (hFg y hy))
  obtain ⟨D,bad,aaz1,hbound,hbad,G,_,hW,hZ,hL,axC,i₀,i₁,hne,hcap,flip,
    H,hH,hzero,hone,oA,C,hC,hCv,aaz2,_,_,_,_,τ,hτ,_,_,bzf,_⟩ :=
    B.aaz3 hK hgi Q a hmap ha kO arx
  have hJS : Disjoint (g '' J.space) (⋃ i,S i) := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ hs
    exact ((hmark y (SimplicialComplex.zV hJK hy)).mpr hy).2 (hSR hs)
  obtain ⟨aaz4,e1a⟩ := aazH K J hK hJK g (⋃ i,S i) hJS
  let total := bad ∪ f6O K J g (⋃ i,S i)
  have qQY : total.Finite := aaz1.union aaz4
  have qQZ : total.ncard ≤ 4 * Nat.card (K.acf 3) + J.vertices.ncard :=
    (ncard_union_le _ _).trans (Nat.add_le_add hbound e1a)
  have adX : ∀ (x : aXC) (hxF : F x ∈ K.space \ g ⁻¹' ⋃ i,S i),
      _root_.ConnectedComponents.mk (⟨F x,hxF⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉ total →
      ¬ IsZero ((TopCat.toSSet.obj (TopCat.of (connectedComponentIn aXC (x : X)))).homology M 1) := by
    intro x hxF exP
    have aGG : _root_.ConnectedComponents.mk (⟨F x,hxF⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉ bad :=
      fun h => exP (Or.inl h)
    obtain ⟨j,hj⟩ := kdX K g hgi hpure D B bad hbad ⟨F x,hxF⟩ aGG
    let a₀ : B.cut j.1.1 (i₀ j) := ⟨((H j).symm ⟨F x,hj⟩ : E × ℝ).1,
      ((H j).symm ⟨F x,hj⟩).property.1⟩
    let p := a8m C j a₀ false
    have a5s : (p : E) ∈ B.ball j.1.1 j.1.2 :=
      bul (H j) (aEG (C j) a₀ false).property
    have gRV : (p : E) ∈ K.space \ g ⁻¹' ⋃ i,S i :=
      ⟨K.convexHull_subset_space j.1.1.2.1 (B.b3h j.1.1 j.1.2 a5s),
        fun hs => disjoint_left.mp aaz2
          (mem_iUnion.mpr ⟨j,(aEG (C j) a₀ false).property⟩) hs⟩
    have alR := B.kdY hgi j.1.1 j.1.2 ⟨F x,hxF⟩ ⟨p,gRV⟩ hj a5s
    have a7e : ∀ hp : (p : E) ∈ K.space \ g ⁻¹' ⋃ i,S i,
        _root_.ConnectedComponents.mk (⟨p,hp⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉ bad := by
      intro hp
      simpa only [alR] using aGG
    have bMe : ∀ hp : (p : E) ∈ K.space \ g ⁻¹' ⋃ i,S i,
        _root_.ConnectedComponents.mk (⟨p,hp⟩ : (K.space \ g ⁻¹' ⋃ i,S i : Set E)) ∉
          f6O K J g (⋃ i,S i) := by
      intro hp hb
      exact exP (Or.inr (alR ▸ hb))
    have hQR : aXC ⊆ R := aoW ▸ sdiff_subset
    have hQS : Disjoint aXC (⋃ i,S i) := by
      apply disjoint_left.mpr
      intro y hy hs
      exact (aoW.subset hy).2 (iUnion_mono hSO hs)
    have hxp : F x ∈ connectedComponentIn (K.space \ g ⁻¹' ⋃ i,S i) (p : E) :=
      (Topology.cU7 gRV hxF).mpr alR.symm
    obtain ⟨_,_,_,_,i,r,hir,_⟩ := aaz5 K J hK hpure
      g hg hgR F hFc hFK hFg hgF hF hmark S sS hdis hSR D G hW hZ hL axC B i₀ i₁ hne hcap
      H hH hzero hone flip oA C hC hCv O (fun i => closure (O i)) W hO
      (fun _ => subset_closure) (fun i => subset_closure.trans (hCR i)) hSO hcenter bad
      (fun s y hy _ => hbad s y hy) τ hτ bzf p a7e bMe hQ akn hQR hQS hno
      Sb sSb c3Z cW x x.property hxp M
    obtain ⟨_,_,_,eN5⟩ := aazO g hg.continuousOn
      hgR F hFc hFK hFg hgF O S W aoW hQ.isClosed hCR hCC aa9 hcenter
      (fun i => (hSO i).trans subset_closure) p x x.property hxp M i r hir
    exact eN5
  refine ⟨total,qQY,qQZ,adX,?_⟩
  intro kdW ldy
  exact (aaz6 g hg.continuousOn hgR F hFK hgF
    O S W aoW hQ.isClosed hCR hCC aa9 hcenter hSO total qQY M adX kdW ldy).trans qQZ
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab5U
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (phase : C(X0, C0)) (hopen : IsOpenMap phase)
    {a b : ℝ} (hab : a < b) (hw : b < a + p) :
    let q := phase.comp (q5 phi)
    let N := fun side : Bool => (univ : Set X0) ∩ q ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)
    (∀ s, j3 e (N s)) →
    (∀ s, frontier (N s) = q ⁻¹' {(a : C0), (b : C0)}) →
    (∀ s, ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty ((q5 phi).HomotopyRel
        (q5 psi) (interior (N s))ᶜ) ∧
      MapsTo (phase ∘ q5 psi) (N s)
        (AddCircle.nV p (if s then b else a) (if s then a + p else b)) ∧
      IsLocallyInjective (fun x : N s => q5 psi x)) →
    ∃ g : H0 ≃ₜ H0,
      bbz e d (bjS (Fin 0) (Fin 3) L0 g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel ⟨g, g.continuous⟩ B0) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  intro q N he cW rP
  choose psi hPL H hmap hinj using rP
  have hsep : ∀ s, N s ⊆ (interior (N (!s)))ᶜ := by
    intro s x hx hint
    have bcD := interior_subset hint
    have j6 : q x ∈ ({(a : C0), (b : C0)} : Set C0) := by
      rw [← na5 p hab hw]
      cases s
      · exact ⟨hx.2, bcD.2⟩
      · exact ⟨bcD.2, hx.2⟩
    have ag8 : x ∈ frontier (N (!s)) := by
      rw [cW]
      exact j6
    exact ag8.2 hint
  obtain ⟨oF, alb, ⟨e44⟩, _, hvalue, _, _⟩ :=
    ab41 hd phi F psi N
      (fun s => (he s).closed) hsep hPL (fun s => (H s).some)
      (R := univ) (fun _ => subset_univ _)
  have nT : EqOn (q5 oF) (q5 phi)
      (frontier (N false)) := by
    intro x hx
    exact (hvalue false ((he false).closed.frontier_subset hx)).trans
      (((H false).some).fst_eq_snd hx.2).symm
  have hmap' : ∀ s, MapsTo (phase ∘ q5 oF) (N s)
      (AddCircle.nV p (if s then b else a) (if s then a + p else b)) := by
    intro s x hx
    change phase (q5 oF x) ∈ _
    rw [hvalue s hx]
    exact hmap s hx
  have hinj' : ∀ s, IsLocallyInjective (fun x : N s => q5 oF x) := by
    intro s
    have hfun : (fun x : N s => q5 oF x) =
        (fun x : N s => q5 (psi s) x) :=
      funext (fun x => hvalue s x.property)
    rw [hfun]
    exact hinj s
  have hlocal := rsE
    (oF := phi) alb isClosed_univ phase hopen hab hw (he false) nT hmap' hinj'
  have aEL : IsLocallyInjective (q5 oF) := by
    have h := hlocal.comp_right (Homeomorph.Set.univ X0).symm.continuous
      (Homeomorph.Set.univ X0).symm.injective
    exact h
  obtain ⟨g, _, hg, G, Fg⟩ :=
    ab59 e d phi oF F e44 alb aEL
  exact ⟨g, hg, G, Fg⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
def rsq {ι κ : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (phi : C(H0, H0)) (P : Set X0) (u v a b alpha beta : ℝ) : Prop :=
      ∃ (H : ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ≃ₜ P) (f : C(P, X0)),
        aa8 e d
          (⟨fun x => (⟨f x, mem_univ _⟩ : (univ : Set X0)),
            f.continuous.subtype_mk _⟩ : C(P, (univ : Set X0))) ∧
        (∀ x, f x = cxq (H.symm x)) ∧
        (range f = cxq '' ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) ∧
        (∀ x : P, (x : X0) ∈ interior P ↔
          (H.symm x : E3) ∈ interior ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) ∧
        (∀ x : P, (x : X0) ∈ frontier P → f x = q5 phi x) ∧
        ∃ F : (⟨fun x : P => q5 phi x,
            (q5 phi).continuous.comp continuous_subtype_val⟩ : C(P, X0)).HomotopyRel
            f ((Subtype.val : P → X0) ⁻¹' frontier P),
          ∀ t x, F (t, x) ∈ cxq ''
            ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)
def fys {ι κ : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (phi : C(H0, H0)) (T : Set X0) (u v a b alpha beta : ℝ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set X0),
    Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = T ∧
    ∀ i, Qd (P i) ∧ j3 e (P i) ∧
      Nonempty (adW e (P i) (frontier (P i))) ∧
      frontier (P i) = P i ∩ frontier T ∧
      (∀ x ∈ P i, connectedComponentIn T x = P i) ∧
      rsq e d phi (P i) u v a b alpha beta
theorem i1e.ab6o
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {T : Set X0} (hI : alo e T) (hT : Qd T) (hne : T.Nonempty)
    {u v a b alpha beta : ℝ} (huv : u < v) (hab : a < b) (aal : alpha < beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (gWR : T ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (nbd : T ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (ab6p : T ⊆ aau phi ⁻¹' AddCircle.nV p u v)
    (cover : i1e e phi T u v a b alpha beta) :
    fys e d phi T u v a b alpha beta := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨aCm, hvalue, hc, _⟩ := cover
  obtain ⟨_, n, P, hdis, oL, hP⟩ := ab52
    hd jw F hI hT hne huv hab aal apq kJ fO gWR aCm hvalue hc
  have hPT (i : Fin n) : P i ⊆ T := (subset_iUnion P i).trans oL.subset
  refine ⟨n, P, hdis, oL, ?_⟩
  intro i
  obtain ⟨hcompact, ⟨ball⟩, xO⟩ := hP i
  let x0 : P i := ball.parametrization ⟨0, by simp⟩
  have heq : connectedComponentIn T (x0 : X0) = P i := xO x0 x0.property
  have hPL : j3 e (P i) := heq ▸ (hI.connectedComponentIn hT (hPT i x0.property)).1
  have cW : frontier (P i) = P i ∩ frontier T := by
    rw [← heq]
    exact hI.1.e42 hT (hPT i x0.property)
  have hPF : frontier (P i) ⊆ frontier T := cW.subset.trans inter_subset_right
  let inc : C(frontier (P i), frontier T) := ContinuousMap.inclusion hPF
  have hclopen : IsClopen ((Subtype.val : frontier T → X0) ⁻¹' P i) := by
    have h := Poincare.Topology.i09
      P (fun k => (hP k).1.isClosed) hdis i
    let j : frontier T → (⋃ k, P k) := fun x =>
      ⟨x, oL.symm.subset (hI.1.closed.frontier_subset x.property)⟩
    exact h.preimage (show Continuous j from continuous_subtype_val.subtype_mk _)
  have hrange : range inc = (Subtype.val : frontier T → X0) ⁻¹' P i := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (cW.subset y.property).1
    · intro hx
      exact ⟨⟨x, cW.symm.subset ⟨hx, x.property⟩⟩, Subtype.ext rfl⟩
  have hi : IsOpenEmbedding inc :=
    ⟨IsEmbedding.inclusion hPF, hrange.symm ▸ hclopen.isOpen⟩
  let bb7 : C(frontier (P i), frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) :=
    aCm.comp inc
  let : CompactSpace (frontier (P i)) := isCompact_iff_compactSpace.mp
    (hcompact.of_isClosed_subset isClosed_frontier hPL.closed.frontier_subset)
  have hlocal : IsCoveringMap bb7 := isLocalHomeomorph_iff_isCoveringMap.mp
    (hc.isLocalHomeomorph.comp hi.isLocalHomeomorph)
  obtain ⟨H, f, hf, oA, ab6q, hinterior, G, hG⟩ :=
    ball.ab6r hPL hd jw huv hab aal
      apq kJ fO ((hPT i).trans gWR) ((hPT i).trans nbd)
      ((hPT i).trans ab6p) bb7 (fun x => hvalue (inc x)) hlocal
  exact ⟨hcompact, hPL, ⟨ball⟩, cW, xO,
    H, f, hf, oA, ab6q, hinterior,
    fun x hx => (G.fst_eq_snd hx).symm, G, hG⟩
theorem d0p.ab5P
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
                    (if s then b else a) (if s then a + p else b) alpha beta ∧
                  fys e d psi T
                    (if side then v else u) (if side then u + p else v)
                    (if s then b else a) (if s then a + p else b) alpha beta := by
  obtain ⟨a, ha, b, hb, oF, eta, alb, jh, buz, d0q, b2b, c7p, bex, geometry, rP⟩ :=
    data.ab6l hd hab oT hK hr c0 hc0 hi0 hzero g hg ad7
  refine ⟨a, ha, b, hb, oF, eta, alb, jh, buz, d0q, b2b, c7p, bex, geometry, ?_⟩
  intro s N
  obtain ⟨u, hu, v, hv, terminal, psi, aad, aXE, ⟨auY⟩, apq,
    fO, kJ, eEz, nT, hunion, hlocal⟩ := rP s
  refine ⟨u, hu, v, hv, terminal, psi, aad, aXE, ⟨auY⟩, apq,
    fO, kJ, eEz, nT, hunion, ?_⟩
  intro side T
  obtain ⟨hT, hcompact, hne, hI, bUb, hinj, hcover⟩ := hlocal side
  have ab6s : (if side then v else u) < (if side then u + p else v) := by
    cases side <;> dsimp <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have na9 : (if side then u + p else v) < (if side then v else u) + p := by
    cases side <;> dsimp <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have i1d : (if s then b else a) < (if s then a + p else b) := by
    cases s <;> dsimp <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have fyt : (if s then a + p else b) < (if s then b else a) + p := by
    cases s <;> dsimp <;> linarith [ha.1, ha.2, hb.1, hb.2]
  exact ⟨hT, hcompact, hne, hI, bUb, hinj, hcover,
    hcover.ab6o hd aad auY hI hcompact hne ab6s i1d hab
      na9 fyt oT (inter_subset_left.trans fO)
      (inter_subset_left.trans kJ) inter_subset_right⟩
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
theorem rxs {X : Type*} {F : E → X} {arms : Bool → P2 → X}
    {o : Bool → Bool} {v : Bool → ℝ}
    (h : ∀ b a t, t ∈ J → ∀ u ∈ Icc (0 : ℝ) (v b),
      F (a2l b t,2*(sign a*u))=arms b (sign (o b)*(sign a*u),t))
    (b : Bool) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ Icc (-(v b)) (v b)) :
    F (a2l b t,2*s)=arms b (sign (o b)*s,t) := by
  rcases le_total 0 s with h0 | h0
  · simpa [sign] using h b false t ht s ⟨h0,hs.2⟩
  · simpa [sign] using h b true t ht (-s) ⟨by linarith,by linarith [hs.1]⟩
variable {X ι : Type*} [Qc X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem acj6
    (U : af0 e R W S T C D f₀ f₁)
    {r δ t₀ t₁ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (side b : Bool)
    {p : P2} (hp : p ∈ parameter 1) :
    aIW U r δ t₀ t₁ side b p ∈ U.map '' arn r := by
  refine ⟨bEl r (bKv side b) (dvw δ t₀ t₁ b p),?_,rfl⟩
  apply ejY hδ.le hδr.le (bKv side b)
  apply (i15 hδ.le (bKv side b)).subset
  exact ⟨_,(kri hδ horder b).1 hp,rfl⟩
theorem acj4
    (U : af0 e R W S T C D f₀ f₁)
    {r δ t₀ t₁ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hm1 : m ≤ 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (side b : Bool)
    {F : E → X} {o : Bool → Bool} {v : Bool → ℝ} (hmv : m ≤ v b)
    (hvs : v b < 1/2)
    (h : ∀ b a t, t ∈ J → ∀ u ∈ Icc (0 : ℝ) (v b),
      F (a2l b t,2*(sign a*u))=
        aIW U r δ t₀ t₁ side b (sign (o b)*(sign a*u),t)) :
    U.map '' bZa r (δ*m) (bKv side b) ⊆
      F '' ((a2l b '' J) ×ˢ I) := by
  rintro y ⟨z,hz,rfl⟩
  obtain ⟨q,hq,rfl⟩ := (krm (mul_pos hδ hm).le _).symm.subset hz
  have hqδ : q ∈ parameter δ := by
    refine ⟨?_,hq.2⟩
    constructor <;> nlinarith [hq.1.1,hq.1.2]
  obtain ⟨p,hp,hpq⟩ := (kri hδ horder b).2.2 hqδ
  have d3Y : p.1 ∈ Icc (-m) m := by
    have heq := congrArg Prod.fst hpq
    rw [cM5] at heq
    cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at heq
    all_goals constructor <;> nlinarith [hq.1.1,hq.1.2]
  have hs : sign (o b)*p.1 ∈ Icc (-(v b)) (v b) := by
    cases o b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
    all_goals constructor <;> linarith [d3Y.1,d3Y.2]
  have hsI : 2*(sign (o b)*p.1) ∈ I := by
    constructor <;> linarith [hs.1,hs.2]
  refine ⟨(a2l b p.2,2*(sign (o b)*p.1)),⟨⟨p.2,hp.2,rfl⟩,hsI⟩,?_⟩
  rw [rxs h b hp.2 hs,ejX]
  change U.map (bEl r (bKv side b) (dvw δ t₀ t₁ b p)) = _
  rw [hpq]
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli.b8i
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "RimV" => sphere (0 : V2) 1
local notation "RimP" => sphere (0 : P2) 1
def c58 : (P2 × ℝ) ≃L[ℝ] (V2 × ℝ) :=
  cdz.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
theorem ryt :
    c58.symm '' (RimV ×ˢ I) = RimP ×ˢ I := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(fyD q.1).mp hq.1, hq.2⟩
  · intro hp
    refine ⟨c58 p, ?_, c58.symm_apply_apply p⟩
    refine ⟨(fyD _).mpr ?_, hp.2⟩
    simpa [c58] using hp.1
theorem nd7 :
    fF c58 (RimP ×ˢ I) := by
  obtain ⟨C, hC, _⟩ := ryq
  obtain ⟨v, hv, _⟩ := hC.symm
  obtain ⟨K, hK, hKs, _⟩ := hv
  have hid : fF (id : V2 × ℝ → V2 × ℝ) (RimV ×ˢ I) :=
    ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ (V2 × ℝ))⟩
  have h := hid.b72 c58.toContinuousAffineEquiv
  change fF c58
    (c58.symm '' (RimV ×ˢ I)) at h
  rwa [ryt] at h
def dii {X : Type*} (b : V2 × ℝ → X) : P2 × ℝ → X :=
  b ∘ c58
theorem ryu {X : Type*} (b : V2 × ℝ → X) (z : V2) (t : ℝ) :
    dii b (cdz z, t) = b (z, t) := by
  simp [dii, c58]
theorem acmF
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {b : V2 × ℝ → X}
    (hb : e5 e b (RimV ×ˢ I))
    (hbi : InjOn b (RimV ×ˢ I)) :
    e5 e (dii b) (RimP ×ˢ I) ∧
      InjOn (dii b) (RimP ×ˢ I) ∧
      dii b '' (RimP ×ˢ I) = b '' (RimV ×ˢ I) ∧
      ∀ t : ℝ, dii b '' (RimP ×ˢ {t}) = b '' (RimV ×ˢ {t}) := by
  have hmap : MapsTo c58 (RimP ×ˢ I) (RimV ×ˢ I) := by
    intro p hp
    refine ⟨(fyD _).mpr ?_, hp.2⟩
    simpa [c58] using hp.1
  have hpl := nd7
  obtain ⟨K, hK, hKs, _⟩ := hpl
  refine ⟨?_, hbi.comp c58.injective.injOn hmap, ?_, ?_⟩
  · exact hKs ▸ hb.afH K hK
      (hKs.symm ▸ nd7)
      (fun p hp => hmap (hKs.subset hp))
  · rw [← ryt, image_image]
    congr 1
    funext p
    exact congrArg b (c58.apply_symm_apply p)
  · intro t
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨c58 p, ⟨?_, hp.2⟩, rfl⟩
      apply (fyD _).mpr
      simpa [c58] using hp.1
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(cdz p.1, p.2),
        ⟨(fyD p.1).mp hp.1, hp.2⟩, ?_⟩
      exact ryu b p.1 p.2
end PoincareMT.aY.dO.Annuli.b8i
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli.b8i
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem ryr :
    cdz '' sphere (0 : V2) 1 = sphere (0 : P2) 1 := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (fyD v).mp hv
  · intro hz
    obtain ⟨v, hv⟩ := rys ⟨z, hz⟩
    exact ⟨v, v.property, hv⟩
theorem acmB :
    cdz '' closedBall (0 : V2) 1 = closedBall (0 : P2) 1 := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa only [mem_closedBall, dist_zero_right, nd5] using hv
  · intro hz
    refine ⟨cdz.symm z, ?_, cdz.apply_symm_apply z⟩
    rw [mem_closedBall, dist_zero_right, ← nd5,
      cdz.apply_symm_apply]
    simpa only [mem_closedBall, dist_zero_right] using hz
theorem nd6 :
    c8 P2 (closedBall (0 : P2) 1) (sphere (0 : P2) 1) := by
  have h := (arl (ι := Fin 2)).affine_image
    cdz.toContinuousAffineEquiv.toContinuousAffineMap
    cdz.injective.injOn
  change c8 V2 (cdz '' closedBall (0 : V2) 1)
    (cdz '' sphere (0 : V2) 1) at h
  rw [acmB, ryr] at h
  exact h.blH cdz
theorem acmC :
    ∃ K : SimplicialComplex ℝ P2, K.faces.Finite ∧ K.space = sphere (0 : P2) 1 := by
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 2)
  let ha := K.wY cdz.toContinuousAffineEquiv.toContinuousAffineMap
  refine ⟨ha.afc cdz.injective.injOn,
    ha.apx _ hK, ?_⟩
  exact (ha.akX _).trans (by
    change cdz '' K.space = _
    rw [hKs, ryr])
end PoincareMT.aY.dO.Annuli.b8i
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology Metric
namespace PoincareMT.aY.dO.Annuli.bw8
theorem acm4
    {X E V ι : Type*} [Qc X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ι → Qa X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (i2l : K.aiu = 0) (i2m : N.aiu = -1)
    {S Q A : Set X} (H : K.space ≃ₜ S) (a : E → X)
    (ha : e5 e a K.space)
    (axv : ∀ x : K.space, a x = (H x : X)) (O : Set S)
    (hO : IsOpen O) (hconn : IsConnected Oᶜ)
    (hN : N.space = K.space ∩ a ⁻¹' Q)
    (hclosure : closure O = (Subtype.val : S → X) ⁻¹' Q)
    (hinterior : interior (closure O) = O)
    (afW : frontier (closure O) = (Subtype.val : S → X) ⁻¹' A)
    (c : (Fin 2 → ℝ) → X) (hc : e5 e c (sphere 0 1))
    (hci : InjOn c (sphere 0 1)) (hcS : MapsTo c (sphere 0 1) S)
    (hcA : c '' sphere 0 1 = A) :
    c8 (ℝ × ℝ) (K.auK N).space
        (N ⊓ K.auK N).space ∧
      e5 e a (K.auK N).space ∧
      InjOn a (K.auK N).space ∧
      a '' (K.auK N).space = (Subtype.val : S → X) '' Oᶜ ∧
      a '' (N ⊓ K.auK N).space = A ∧
      ∃ γ : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (N ⊓ K.auK N).space,
        γ.f8 ∧ ∀ z, a (γ z) = c z := by
  classical
  have ehj : (Subtype.val : S → X) ⁻¹' ((Subtype.val : S → X) '' O) = O :=
    preimage_image_eq _ Subtype.val_injective
  have dtd := acm5 K K N hK hNK hpure rfl H a axv
    (ehj.symm ▸ hO) (by rw [ehj]; exact hclosure) hN
  obtain ⟨hC,hT⟩ := acm6 K N hK hNK H a axv O hN
    hclosure hinterior afW
  have bgj : IsConnected (K.auK N).space := by
    rw [hC]
    exact acm7 K H a axv hconn
  obtain ⟨γ,hγ,acm8⟩ := acm9 lV K
    (N ⊓ K.auK N) H a ha axv hT c hc hci hcS hcA
  have hball := K.acmM N hK hNK
    hpure dtd k9 abz bgj i2l i2m γ hγ
  have hCK := SimplicialComplex.zV (K.egW N)
  have hai : InjOn a K.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((axv ⟨x,hx⟩).symm.trans (hxy.trans (axv ⟨y,hy⟩)))))
  refine ⟨hball,ha.restrict_finite _ (K.gSJ N hK) hCK,
    hai.mono hCK,?_,?_,γ,hγ,acm8⟩
  · rw [hC]
    exact ryM K H a axv (by
      rintro y ⟨z,_,rfl⟩; exact z.property)
  · rw [hT]
    apply ryM K H a axv
    rw [← hcA]
    exact image_subset_iff.mpr hcS
end PoincareMT.aY.dO.Annuli.bw8
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "Disk" => closedBall (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
private theorem ryN
    {E X : Type*} [Qc E] [Qc X] [T2Space X]
    {A B : Set E} {f : E → X} (hAB : closure A = B)
    (hB : Qd B) (hf : ContinuousOn f B) : closure (f '' A) = f '' B := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono (hAB ▸ subset_closure))
      (hB.image_of_continuousOn hf).isClosed
  · rw [← hAB] at hf ⊢
    exact hf.image_closure
theorem ryG
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b)) (t : I) :
    closure (b3R U r P t) =
      ⋃ i, range (fun z => a0g U P r i (z,t)) := by
  rw [ned,b3R,closure_union,closure_iUnion_of_finite]
  congr 1
  · apply ryN
    · rw [closure_prod_eq,closure_prod_eq,closure_Ioo (by linarith : -r ≠ r),
        closure_singleton]
      rfl
    · exact (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton
    · exact U.pl.continuousOn.mono (fun z hz => bHl hr1 ⟨hz.1,hz.2 ▸ t.property⟩)
  · apply iUnion_congr
    intro b
    apply ryN
    · rw [closure_prod_eq,closure_prod_eq,isClosed_Icc.closure_eq,
        closure_Ioo (by norm_num : (-1/2 : ℝ) ≠ 1/2),closure_singleton]
      norm_num [bRo]
    · exact (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton
    · exact (cW2 (P b)).1.continuousOn.mono (fun z hz => ⟨hz.1,hz.2 ▸ t.property⟩)
variable {X ι : Type*} [Qc X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
  (U : af0 e R W S T C D f₀ f₁)
  (hR : Qd R) (he : j3 e R)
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
theorem acng
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    closure ((Subtype.val : connectedComponentIn (frontier R) (U.map ((0,0),t)) → X) ⁻¹'
      b3R U r P t) =
      Subtype.val ⁻¹' (⋃ i, range (fun z => a0g U P r i (z,t))) := by
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe,inter_eq_right.mpr
      (ryK U hR he hw hr1 P F ρ hρ hρr hwρ
        hmark amI ahi t ht),
    ryG U ((hρ false).trans (hρr false)) hr1 P t]
theorem ryO
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    (⋃ i, range (a0g U P r i)) ∩
      connectedComponentIn (frontier R) (U.map ((0,0),t)) =
        ⋃ i, range (fun z => a0g U P r i (z,t)) := by
  apply Subset.antisymm
  · rintro x ⟨hx,hxt⟩
    obtain ⟨i,⟨z,s⟩,rfl⟩ := mem_iUnion.mp hx
    have hs := (krO U hR he hw hr1 P F ρ hρ hρr hwρ
      hmark amI ahi i z.property s.property).mp
        (connectedComponentIn_subset _ _ hxt)
    have hxs := gd4 U hR he hw hr1 P F ρ
      hρ hρr hwρ hmark amI ahi s hs (mem_iUnion.mpr ⟨i,mem_range_self z⟩)
    have heq := (connectedComponentIn_eq hxs).trans (connectedComponentIn_eq hxt).symm
    have hst : (s : ℝ) = t := by
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact hs.trans ht.symm
      · exact False.elim (aDj (by simpa only [hs,ht] using heq))
      · exact False.elim (aDj (by simpa only [hs,ht] using heq.symm))
      · exact hs.trans ht.symm
    have hst' : s = t := Subtype.ext hst
    subst s
    exact mem_iUnion.mpr ⟨i,mem_range_self z⟩
  · intro x hx
    refine ⟨?_,gd4 U hR he hw hr1 P F ρ hρ hρr hwρ
      hmark amI ahi t ht hx⟩
    obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,mem_range_self (z,t)⟩
theorem ryP
    (hrlt : r < 1)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (hopen : ∀ b v, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P b).map '' (Disk ×ˢ Ioo (-v) v))))
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    let Z := connectedComponentIn (frontier R) (U.map ((0,0),t))
    let O := (Subtype.val : Z → X) ⁻¹' b3R U r P t
    let N := (Subtype.val : Z → X) ⁻¹'
      (⋃ i, range (fun z => a0g U P r i (z,t)))
    IsOpen O ∧ closure O = N ∧
      frontier O = (Subtype.val : Z → X) ⁻¹'
        (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {(t : ℝ)})) := by
  dsimp only
  let Z := connectedComponentIn (frontier R) (U.map ((0,0),t))
  let O := U.map '' akT r ∪ (P false).acw ∪ (P true).acw
  let N := U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR)
  have hr := (hρ false).trans (hρr false)
  have hcQ := aht.af0.dKq U hR he hr hr1
  have heQ := aht.af0.i1Z U hR he hr hrlt
  have aEU := hopen false (1/2) (by norm_num) (by norm_num)
  obtain ⟨Q₁,hmap,_,_,_,hcompact,i2c,bkR,_⟩ :=
    rxh (P false) (P true) hcQ heQ aEU hdis
      (hopen true)
  have j8 : Q₁.vY = R \ O := by
    simp only [uY.vY,uY.acw,hmap,O]
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  have bvf : IsOpen ((Subtype.val : R → X) ⁻¹' O) := by
    have hc := hcompact.isClosed.preimage (continuous_subtype_val : Continuous (Subtype.val : R → X))
    have heq : (Subtype.val : R → X) ⁻¹' Q₁.vY =
        ((Subtype.val : R → X) ⁻¹' O)ᶜ := by
      ext x
      simp only [j8,mem_preimage,mem_sdiff,x.property,true_and,mem_compl_iff]
    rw [heq] at hc
    exact isClosed_compl_iff.mp hc
  have hZR : Z ⊆ R := (connectedComponentIn_subset _ _).trans he.closed.frontier_subset
  have hOZ := bvf.preimage (continuous_inclusion hZR)
  have sO := ryE U hR he hw hr1 P F ρ hρ hρr hwρ
    hmark amI ahi aDj t ht
  have hpre : (Subtype.val : Z → X) ⁻¹' O = Subtype.val ⁻¹' b3R U r P t := by
    ext x
    exact ⟨fun hx => sO.subset ⟨hx,x.property⟩,
      fun hx => (sO.symm.subset hx).1⟩
  change IsOpen ((Subtype.val : Z → X) ⁻¹' O) at hOZ
  rw [hpre] at hOZ
  have hclosure := acng U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi t ht
  refine ⟨hOZ,hclosure,?_⟩
  change closure ((Subtype.val : Z → X) ⁻¹' b3R U r P t) \
    interior ((Subtype.val : Z → X) ⁻¹' b3R U r P t) = _
  rw [hclosure,hOZ.interior_eq]
  have hinter := (nec U hR he hw hr1 P F ρ hρ hρr hwρ
    hmark amI ahi Q₁ hmap i2c aEU bkR).1
  have ryQ := ryO U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi aDj t ht
  rw [cqa.i2q U P] at ryQ
  have hwr : w/2 < r := by
    have h := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  have lW := ryF U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi hwr aDj t ht
  ext x
  simp only [mem_sdiff,mem_preimage]
  rw [← ryQ,← lW,← hinter,j8]
  change ((x.val ∈ N ∧ x.val ∈ Z) ∧ x.val ∉ b3R U r P t) ↔
    (x.val ∈ N ∧ x.val ∈ R \ O) ∧ x.val ∈ Z
  have hmem : x.val ∈ b3R U r P t ↔ x.val ∈ O :=
    ⟨fun hx => (sO.symm.subset hx).1,fun hx => sO.subset ⟨hx,x.property⟩⟩
  rw [hmem]
  simp only [mem_sdiff,x.property,hZR x.property,true_and,and_true]
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem qHi
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (t : Ico (F.event T hT).kQ T)
    {kind : bay} {U : Set (F.slice t.val).carrier}
    (C : aDp kind U)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ U) :
    ∃ n : ℕ, ∃ D : Fin n → l5.{u},
      (∀ j, Qd (univ : Set (D j).carrier)) ∧
      (∀ j, IsConnected (univ : Set (D j).carrier)) ∧
      (∀ j, Nonempty (aYj (D j)) ∨
        Nonempty (a4J (D j))) ∧
      Nonempty (aAG D
        (av7 (aN6 F T hT P)
          (azT F T hT P x))) := by
  cases kind with
  | bFK =>
      obtain ⟨hs, ha⟩ := qHj F T hT P x t C hsource
      exact ⟨1, fun _ => _, fun _ => (Classical.choice hs).compact,
        fun _ => (Classical.choice hs).connected, fun _ => Or.inr hs, ha⟩
  | boG =>
      obtain ⟨hs, ha⟩ := qHk F T hT P x t C hsource
      exact ⟨1, fun _ => _, fun _ => (Classical.choice hs).compact,
        fun _ => (Classical.choice hs).connected, fun _ => Or.inr hs, ha⟩
  | cmQ =>
      exact aabN F T hT P x t C hsource
theorem aabO
    (N : aKf.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ min N.l8 (1 / 1000) ∧
      ∀ (F : kW.{u}), ayj F →
        F.parameters.epsilon ≤ oB →
        ∀ (T : ℝ) (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
          (P : ∀ i, auV F T hT i),
          ∃ n : ℕ, ∃ D : Fin n → l5.{u},
            (∀ j, Qd (univ : Set (D j).carrier)) ∧
            (∀ j, IsConnected (univ : Set (D j).carrier)) ∧
            (∀ j, Nonempty (aYj (D j)) ∨
              Nonempty (a4J (D j))) ∧
            Nonempty (aAG D
              (aN6 F T hT P)) := by
  classical
  obtain ⟨eta, jh, fm0, b9n⟩ :=
    aaaO.{u}
  refine ⟨min N.l8 eta, lt_min N.dn2 jh,
    le_min (min_le_left _ _) ((min_le_right _ _).trans fm0), ?_⟩
  intro F hF hepsilon T hT _ P
  have hN : F.parameters.epsilon ≤ N.l8 := hepsilon.trans (min_le_left _ _)
  obtain ⟨t, _, _, x, region, hrep, wD, _, _, _, oq⟩ :=
    aaaG F T hT P N hF hN
  apply mAK (aN6 F T hT P)
    (kaJ F T hT P)
  intro q
  let c := ConnectedComponents.mk q
  have o7 : av7 (aN6 F T hT P)
      (azT F T hT P (x c)) =
      av7 (aN6 F T hT P) q := by
    apply congrArg (bcU (aN6 F T hT P))
    apply TopologicalSpace.Opens.ext
    exact ConnectedComponents.coe_eq_coe.mp (hrep c)
  rw [← o7]
  by_cases hu : ∀ i, ConnectedComponents.mk (P i).bDM ≠ ConnectedComponents.mk (x c)
  · exact qHl F T hT P N hF hN (x c) hu
  · rcases oq c with hA | hC | hR
    · obtain ⟨H, hX, d8G, _, _, ⟨R⟩⟩ := hA
      have hsource : (F.event T hT).abr t ''
          closure (connectedComponentIn (F.event T hT).acuᶜ (x c).val) ⊆ H.X :=
        (wD c).symm.subset.trans hX.symm.subset
      rcases aabP R with htwo | aEM | hcap | eae | ajU | abD
      · obtain ⟨kind, U, as9, azi, C, hunion, an4, _⟩ := htwo
        exact qHi F T hT P (x c) t C
          (hsource.trans an4)
      · obtain ⟨iG, kind, C, an4, _⟩ := aEM
        exact qHi F T hT P (x c) t C
          (hsource.trans an4)
      · obtain ⟨cap, an4, _⟩ := hcap
        obtain ⟨hs, ha⟩ := aabQ F T hT P (x c) t cap
          (hsource.trans an4)
        exact ⟨1, fun _ => _, fun _ => (Classical.choice hs).compact,
          fun _ => (Classical.choice hs).connected, fun _ => Or.inr hs, ha⟩
      · obtain ⟨iG, an4, aabR⟩ := eae
        have lV := R.compatible
        rw [aabR] at lV
        have hcap : iG.cap.epsilon ≤ eta := calc
          iG.cap.epsilon = H.epsilon := lV.1
          _ = F.parameters.epsilon := d8G
          _ ≤ min N.l8 eta := hepsilon
          _ ≤ eta := min_le_right _ _
        obtain ⟨hs, ha⟩ := b9n F T hT P (x c) t iG hcap
          (hsource.trans an4)
        exact ⟨1, fun _ => _, fun _ => (Classical.choice hs).compact,
          fun _ => (Classical.choice hs).connected, fun _ => Or.inr hs, ha⟩
      · obtain ⟨iG, _⟩ := ajU
        obtain ⟨hs, ha⟩ := aabS F T hT P (x c) t
          iG.rO iG.cylinder (hsource.trans iG.aCA)
        exact ⟨1, fun _ => _, fun _ => (Classical.choice hs).compact,
          fun _ => (Classical.choice hs).connected, fun _ => Or.inr hs, ha⟩
      · obtain ⟨fibration, _⟩ := abD
        obtain ⟨hs, ha⟩ := aabT F T hT P (x c) t
          fibration (hsource.trans fibration.aCA)
        exact ⟨1, fun _ => _,
          fun _ => kad _ (kaJ F T hT P) _,
          fun _ => eA1 _ _, fun _ => hs, ha⟩
    · obtain ⟨C, an4⟩ := hC
      obtain ⟨hs, ha⟩ := aabU F T hT P (x c) t C
        ((wD c).symm.subset.trans an4)
      exact ⟨1, fun _ => _, fun _ => (Classical.choice hs).compact,
        fun _ => (Classical.choice hs).connected, fun _ => Or.inr hs, ha⟩
    · obtain ⟨C, an4⟩ := hR
      obtain ⟨hs, ha⟩ := aabV F T hT P (x c) t C
        ((wD c).symm.subset.trans an4)
      exact ⟨1, fun _ => _, fun _ => (Classical.choice hs).compact,
        fun _ => (Classical.choice hs).connected, fun _ => Or.inr hs, ha⟩
end PoincareMT.M38
end
