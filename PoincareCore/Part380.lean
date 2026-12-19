/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part375
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Manifold
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
private theorem zOQ
    (data : ayn M P p e) (i : Fin 3)
    (j8 : ∀ x ∈ sphere (0 : E2) 1,
      inner Real (M.v : E3) (data.toalJ.aa7 (data.am9 i x)) =
        data.ends.adM) :
    ∃ ε : Real, 0 < ε ∧ ∃ T : OpenPartialHomeomorph (S1 × Real) S2,
      ContMDiffOn IP (𝓡 2) ∞ T T.source ∧
      ContMDiffOn (𝓡 2) IP ∞ T.symm T.target ∧
      univ ×ˢ Icc (-data.ends.adM - ε) (-data.ends.adM + ε) ⊆ T.source ∧
      (∀ q z, z ∈ Icc (-data.ends.adM - ε) (-data.ends.adM + ε) →
        inner Real (-(M.v : E3)) (data.toalJ.aa7 (T (q, z))) = z) ∧
      range (fun q : S1 => T (q, -data.ends.adM)) = data.am9 i '' sphere (0 : E2) 1 ∧
      ∀ q z, z ∈ Ioo (-data.ends.adM - ε) (-data.ends.adM) →
        T (q, z) ∈ data.am9 i '' ball (0 : E2) 1 := by
  obtain ⟨h, b, q, C, aAg, _, _, _, fq, _, _, _, _, _, _, _, _,
      ρ, hρ, hρb, _, acg⟩ := qxt data i
  have aRQ : h = (fun q : S2 => -inner Real (M.v : E3)
      (data.toalJ.aa7 q)) ∧ b = -data.ends.adM :=
    aAg.resolve_left (by
      rintro ⟨hh, hb⟩
      let x : E2 := EuclideanSpace.single 0 1
      have hx : x ∈ sphere (0 : E2) 1 := by simp [x]
      have hl := fq x hx
      rw [hh, hb] at hl
      exact data.ends.bwz.ne (hl.symm.trans (j8 x hx)))
  rcases aRQ with ⟨rfl, rfl⟩
  obtain ⟨δ, hδ, T, hTs, hT, hTi, hTh, _, _, _, hTc, bwA⟩ := acg ρ ⟨hρ, le_rfl⟩
  let c := -inner Real (M.v : E3) (data.toalJ.aa7 q) + ρ ^ 2
  let ε := min (δ / 2) ((-data.ends.adM - c) / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hρb))
  have heδ : ε ≤ δ / 2 := min_le_left _ _
  have hec : ε ≤ (-data.ends.adM - c) / 2 := min_le_right _ _
  have hsub : Icc (-data.ends.adM - ε) (-data.ends.adM + ε) ⊆
      Ioo (c - δ) (-data.ends.adM + δ) := by
    intro z hz
    constructor <;> linarith [hz.1, hz.2]
  refine ⟨ε, hε, T, hT, hTi, ?_, ?_, hTc, ?_⟩
  · intro z hz
    rw [hTs]
    exact ⟨hz.1, hsub hz.2⟩
  · intro q z hz
    simpa only [inner_neg_left] using hTh q z (hsub hz)
  · intro q z hz
    exact bwA q z ⟨by linarith [hz.1], hz.2⟩
theorem zOR
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (E F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aRv : ∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y)
    (cUB : ∀ D ∈ data.ends.caps, EqOn (E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q)))
    (btA : ∀ i, ∃ U : Set E3, IsOpen U ∧
      (fun x => data.toalJ.aa7 (data.am9 i x)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      (E '' range g) ∩ U =
        (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U) :
    ∃ r δ : Real, 0 < r ∧ 0 < δ ∧ δ < r ∧
    ∃ Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
    ∃ C : data.ends.aLu → OpenPartialHomeomorph (S1 × Real) S2,
      (∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y) ∧
      (∃ S : Set E3, IsCompact S ∧ ∀ y ∉ S, Q y = y) ∧
      EqOn Q id {y | inner Real (M.v : E3) y = data.ends.adM} ∧
      (∀ D ∈ data.ends.caps, EqOn (Q ∘ E ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
      (∀ j, (C j).source = univ ×ˢ Ioo (-r) r) ∧
      (∀ j q z, z ∈ Ioo (-r) r →
        Q (data.toalJ.aa7 (C j (q, z))) =
          (-data.ends.adM + z) • (-(M.v : E3)) +
            ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
              (data.toalJ.aa7 (C j (q, 0))) : E3)) ∧
      (∀ j, range (fun q : S1 => C j (q, 0)) =
        data.am9 (data.labels.symm (.inr j)) '' sphere (0 : E2) 1) ∧
      (∀ j q z, z ∈ Ioo (-r) 0 → C j (q, z) ∈
        data.am9 (data.labels.symm (.inr j)) '' ball (0 : E2) 1) ∧
      ∀ j z, z ∈ Icc (data.ends.adM - δ) (data.ends.adM + δ) →
        range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
          (Q (E (g ((data.ends.upper j.1.1 j.1.2 j.2).chart (q, z)))))) =
        range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
          (E (g (data.ends.bt5 j q)))) := by
  classical
  let I := data.ends.aLu
  let idx : I → Fin 3 := fun j => data.labels.symm (.inr j)
  let m : S2 → E3 := fun q => data.toalJ.aa7 q
  have agN (j : I) : data.labels (idx j) = .inr j := data.labels.apply_symm_apply _
  have hidx : Injective idx := data.labels.symm.injective.comp Sum.inr_injective
  have hm : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ m := by
    let D := data.toalJ.aa7
    have hcoe : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun q : S2 => (q : E3)) := contMDiff_coe_sphere
    apply bj0 (D.contMDiff.comp hcoe)
      (D.injective.comp Subtype.val_injective)
    intro q
    change Injective (mfderiv (𝓡 2) (𝓡 3) (D ∘ (fun q : S2 => (q : E3))) q)
    rw [mfderiv_comp q (D.contMDiff.mdifferentiable (by simp) _)
      (hcoe.mdifferentiable (by simp) q)]
    exact (D.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (by convert! injective_mvfderiv_subtypeVal_sphere q)
  let J : (S1 × Real) ≃ₜ (S1 × Real) :=
    (Homeomorph.refl S1).prodCongr (Homeomorph.neg Real)
  let A (j : I) := J.toOpenPartialHomeomorph.trans
    (data.ends.upper j.1.1 j.1.2 j.2).chart
  have hA (j : I) (q : S1) (z : Real) :
      A j (q, z) = (data.ends.upper j.1.1 j.1.2 j.2).chart (q, -z) := rfl
  have hs : Topology.IsEmbedding (E ∘ g) := E.toHomeomorph.isEmbedding.comp
    (M.tree.bhS hg).isEmbedding
  choose εm hεm T hT hTi hTs hTh hTc bwA using fun j : I =>
    zOQ data (idx j)
      (j71 data Φ χ H hH hχ apm ae0
        (idx j) j (agN j)).2
  choose εa hεa hAs hAh using fun j : I =>
    data.ends.qwS j.1.1 j.1.2 j.2
  let ε (j : I) := min (εa j) (εm j)
  have hε (j : I) : 0 < ε j := lt_min (hεa j) (hεm j)
  have iI8 (j : I) : ε j ≤ εa j := min_le_left _ _
  have f3Y (j : I) : ε j ≤ εm j := min_le_right _ _
  have iI9 (j : I) : Icc (data.ends.adM - ε j) (data.ends.adM + ε j) ⊆
      Icc (data.ends.adM - εa j) (data.ends.adM + εa j) := by
    intro z hz
    exact ⟨by linarith [hz.1, iI8 j], by linarith [hz.2, iI8 j]⟩
  have fNF (j : I) : Icc (-data.ends.adM - ε j) (-data.ends.adM + ε j) ⊆
      Icc (-data.ends.adM - εm j) (-data.ends.adM + εm j) := by
    intro z hz
    exact ⟨by linarith [hz.1, f3Y j], by linarith [hz.2, f3Y j]⟩
  have iJa (j : I) : range (fun q : S1 => m (T j (q, -data.ends.adM))) =
      range (fun q : S1 => m (data.am9 (idx j) q)) := by
    change range (m ∘ (fun q : S1 => T j (q, -data.ends.adM))) = _
    rw [range_comp, hTc j]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨data.am9 (idx j) x, mem_image_of_mem _ x.property, rfl⟩
  have lW (j : I) : range (fun q : S1 => E (g
      ((data.ends.upper j.1.1 j.1.2 j.2).chart (q, data.ends.adM)))) =
        range (fun q : S1 => m (T j (q, -data.ends.adM))) := by
    rw [iJa j]
    simpa only [a01, agN j, axt.bt5, m] using
      j78 data Φ χ H hH hχ apm ae0
        E F brA bkx (idx j)
  have hinj : Injective (fun z : I × S1 => T z.1 (z.2, -data.ends.adM)) := by
    rintro ⟨i, q⟩ ⟨j, q'⟩ heq
    have hmem (i : I) (q : S1) : data.toalJ.flatten
        (m (T i (q, -data.ends.adM))) ∈ data.toalJ.awq (idx i) := by
      have htmem : T i (q, -data.ends.adM) ∈ data.am9 (idx i) '' sphere (0 : E2) 1 :=
        hTc i ▸ mem_range_self q
      obtain ⟨x, hx, hxeq⟩ := htmem
      rw [← hxeq]
      have hh : data.toalJ.flatten (m (data.am9 (idx i) x)) ∈
          data.toalJ.awq (idx i) ∩ data.toalJ.aqh := by
        rw [data.cUq]
        exact mem_image_of_mem _ hx
      exact hh.1
    have hij : i = j := by
      apply hidx
      by_contra hne
      exact disjoint_left.mp (data.de4 hne) (hmem i q)
        (by simpa only [heq] using hmem j q')
    subst j
    have hbase (z : S1) : (z, -data.ends.adM) ∈ (T i).source :=
      hTs i ⟨mem_univ _, by linarith [hεm i], by linarith [hεm i]⟩
    exact Prod.ext rfl (congrArg Prod.fst ((T i).injOn (hbase q) (hbase q') heq))
  choose U hU efb awY using fun j : I => btA (idx j)
  have cou : range m = data.toalJ.aa7 '' sphere (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact mem_image_of_mem _ q.property
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  obtain ⟨R, hR, chT⟩ := qxD data hg
  have hv : ‖-(M.v : E3)‖ = 1 := by simpa using norm_eq_of_mem_sphere M.v
  obtain ⟨r, δ, hr, _, hδ, hδr, _, Q, C, zOS,
      ⟨S, hS, eRI, a16⟩, agO, hCs, hC, aAA, bwB, coi, hconstant⟩ :=
    qxG
      hv hs hm (fun j => data.am9 (idx j))
      A T hT hTi
      (-data.ends.adM) ε hε hR
      (by
        rintro j ⟨q, z⟩ ⟨_, hz⟩
        change (q, z) ∈ univ ∧ (q, -z) ∈ (data.ends.upper j.1.1 j.1.2 j.2).chart.source
        exact ⟨mem_univ _, hAs j ⟨mem_univ _, iI9 j
          ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩⟩)
      (fun j z hz => hTs j ⟨hz.1, fNF j hz.2⟩)
      (by
        intro j q z hz
        rw [inner_neg_left, Function.comp_apply, aRv, hA, hAh j q (-z)
          (iI9 j ⟨by linarith [hz.2], by linarith [hz.1]⟩), neg_neg])
      (fun j q z hz => hTh j q z (fNF j hz)) hTc
      (fun j q z hz => bwA j q z ⟨by linarith [hz.1, f3Y j], hz.2⟩)
      hinj (by simpa only [hA, neg_neg, Function.comp_apply] using lW) U hU
      (by
        intro j
        simp only [Function.comp_apply, hA, neg_neg]
        rw [lW j, iJa j]
        rintro y ⟨q, rfl⟩
        exact efb j (mem_image_of_mem _ q.property))
      (by intro j; rw [range_comp, cou]; exact awY j)
  have a4m (y : E3) : inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y :=
    neg_injective (by simpa only [inner_neg_left] using zOS y)
  have mpa : EqOn Q id {y | inner Real (M.v : E3) y = data.ends.adM} := by
    intro y hy
    apply agO
    change inner Real (-(M.v : E3)) y = -data.ends.adM
    rw [inner_neg_left, hy]
  refine ⟨r, δ, hr, hδ, hδr, Q, C, a4m, ⟨S, hS, a16⟩, mpa, ?_, hCs, ?_, bwB,
    coi, ?_⟩
  · intro D hD q hq
    change Q (E (g q)) = g q
    rw [show E (g q) = g q from cUB D hD hq]
    apply a16
    intro hmem
    apply (not_le_of_gt (chT data.ends.adM (Or.inr rfl) D hD q hq))
    have hh := eRI hmem
    change |inner Real (-(M.v : E3)) (g q) - -data.ends.adM| ≤ R at hh
    rw [inner_neg_left] at hh
    simpa only [neg_sub_neg, abs_sub_comm] using hh
  · intro j q z hz
    have hh := aAA j q z hz
    simpa only [hC, add_zero, m] using hh
  · intro j z hz
    simpa only [hA, neg_neg, axt.bt5, Function.comp_apply] using
      hconstant j (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
