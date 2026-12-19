/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part379
import PoincareCore.Part380
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zOV
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (E F Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aRv : ∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y)
    (a4m : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (bGq : ∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Q y = y)
    (f3Z : EqOn Q id {y | inner Real (M.v : E3) y = data.ends.adM})
    (lP : ∀ D ∈ data.ends.caps,
      EqOn (Q ∘ E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q)))
    (i : Fin 3) (j : data.ends.aLu) (agN : data.labels i = Sum.inr j)
    {w : Real} (hw : 0 < w)
    (hconstant : ∀ z ∈ Icc data.ends.adM (data.ends.adM + w),
      range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (Q (E (g ((data.ends.upper j.1.1 j.1.2 j.2).chart (q, z)))))) =
      range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (E (g (data.ends.bt5 j q)))))
    {r : Real} (hr : 0 < r) (C : OpenPartialHomeomorph (S1 × Real) S2)
    (hCs : C.source = univ ×ˢ Ioo (-r) r)
    (f30 : ∀ q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C (q, z))) =
        (-data.ends.adM + z) • (-(M.v : E3)) +
          ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
            (data.toalJ.aa7 (C (q, 0))) : E3))
    (bwB : range (fun q : S1 => C (q, 0)) = data.am9 i '' sphere (0 : E2) 1)
    (coi : ∀ q z, z ∈ Ioo (-r) 0 → C (q, z) ∈ data.am9 i '' ball (0 : E2) 1) :
    let γ : S1 → Hemisphere.Plane (-(M.v : E3)) := fun q =>
      (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (data.toalJ.aa7 (C (q, 0)))
    ∃ la lm sa sm : Real, ∃ hsa : sa < 0, ∃ hsm : sm < 0,
      la < -data.ends.adM ∧ lm < -data.ends.adM ∧
      ∃ A B : (Hemisphere.Plane (-(M.v : E3))) ≃ₘ[Real] (Hemisphere.Plane (-(M.v : E3))),
      ∃ Na Nm : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Na y = y) ∧
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Nm y = y) ∧
        (∃ η : Real, 0 < η ∧ ∀ y, -data.ends.adM - η ≤ inner Real (-(M.v : E3)) y →
          Na y = Q y ∧ Nm y = Q y) ∧
        A '' sphere (0 : Hemisphere.Plane (-(M.v : E3))) 1 = range γ ∧
        B '' sphere (0 : Hemisphere.Plane (-(M.v : E3))) 1 = range γ ∧
        Na '' ((E ∘ g) '' aQL data.ends (data.labels i)) =
          agE (by simpa using norm_eq_of_mem_sphere M.v : ‖-(M.v : E3)‖ = 1) la sa hsa.ne A ''
            ah3 (-(M.v : E3)) ∪ aYk (range γ) la (-data.ends.adM) ∧
        Nm '' ((fun q : S2 => data.toalJ.aa7 q) ''
          data.toalJ.a8e i) =
          agE (by simpa using norm_eq_of_mem_sphere M.v : ‖-(M.v : E3)‖ = 1) lm sm hsm.ne B ''
            ah3 (-(M.v : E3)) ∪ aYk (range γ) lm (-data.ends.adM) := by
  let γ : S1 → Hemisphere.Plane (-(M.v : E3)) := fun q =>
    (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
      (data.toalJ.aa7 (C (q, 0)))
  have f31 (q : S1) : Q (E (g (a01 data i q))) =
      E (g (a01 data i q)) := by
    apply f3Z
    change inner Real (M.v : E3) (E (g (a01 data i q))) = _
    rw [aRv]
    simpa only [a01, agN, axt.bt5] using
      (data.ends.upper j.1.1 j.1.2 j.2).by4 q data.ends.adM ⟨le_rfl, j.2.le⟩
  have lW : range (fun q : S1 => Q (E (g (a01 data i q)))) =
      range (fun q : S1 => data.toalJ.aa7 (C (q, 0))) := by
    simp only [f31]
    rw [j78 data Φ χ H hH hχ apm ae0
      E F brA bkx i]
    change range ((fun q : S2 => data.toalJ.aa7 q) ∘
      (fun q : S1 => data.am9 i q)) =
      range ((fun q : S2 => data.toalJ.aa7 q) ∘
        (fun q : S1 => C (q, 0)))
    rw [range_comp, range_comp, bwB]
    congr 1
    ext q
    exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩,
      fun ⟨x, hx, heq⟩ => ⟨⟨x, hx⟩, heq⟩⟩
  have r8 : range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
      (Q (E (g (a01 data i q))))) = range γ := by
    simpa only [← range_comp, Function.comp_def] using
      congrArg (fun S : Set E3 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto '' S) lW
  have eY5 (q : S1) : Q (E (g (data.ends.bt5 j q))) =
      E (g (data.ends.bt5 j q)) := by
    simpa only [a01, agN] using f31 q
  have hcpos : ∀ z ∈ Icc data.ends.adM (data.ends.adM + w),
      range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (Q (E (g ((data.ends.upper j.1.1 j.1.2 j.2).chart (q, z)))))) =
      range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (Q (E (g (a01 data i q))))) := by
    intro z hz
    have hh := congrArg (fun S : Set (Hemisphere.Plane (-(M.v : E3))) =>
      (bVH (M.v : E3)).symm '' S) (hconstant z hz)
    simpa only [← range_comp, Function.comp_def, ← jfw,
      LinearIsometryEquiv.symm_apply_apply, eY5, a01, agN] using hh
  obtain ⟨v, b, c, la, sa, mvw, aAg, τa, hτa, A, Na, hNa, mvx, hA, dWE⟩ :=
    qxH data hg i E Q aRv
      a4m bGq lP hw (by rw [agN]; exact hcpos)
  rcases aAg with ⟨_, _, _, _, _, k, hk⟩ | ⟨rfl, rfl, rfl, hla, hsa, _⟩
  · rw [agN] at hk
    cases hk
  · have hv : ‖-(M.v : E3)‖ = 1 := by simpa using norm_eq_of_mem_sphere M.v
    have bog (y : E3) : inner Real (-(M.v : E3)) (Q y) = inner Real (-(M.v : E3)) y := by
      simp only [inner_neg_left, a4m]
    obtain ⟨lm, sm, hsm, hlm, B, Nm, hNm, ⟨τm, hτm, mvz⟩, hB, eY6⟩ :=
      qxE data i hv
        (Or.inr ⟨rfl, rfl⟩)
        (by intro x hx; rw [inner_neg_left,
            (j71 data Φ χ H hH hχ apm ae0 i j agN).2 x hx])
        Q bog bGq hr C hCs γ f30 bwB coi
    have iCC : eHz (M.v : E3) A ''
        sphere (0 : Hemisphere.Plane (-(M.v : E3))) 1 = range γ := by
      rw [szM, hA]
      simpa only [← range_comp, Function.comp_def, jfw] using r8
    have zOW : Na '' ((E ∘ g) '' aQL data.ends (data.labels i)) =
        agE hv (-la) (-sa) (neg_ne_zero.mpr mvw)
          (eHz (M.v : E3) A) '' ah3 (-(M.v : E3)) ∪
        aYk (range γ) (-la) (-data.ends.adM) := by
      rw [uIcc_of_ge hla.le] at dWE
      rw [← eAr] at dWE
      rw [dWE]
      have heq := zNQ (norm_eq_of_mem_sphere M.v) A
        (range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (Q (E (g (a01 data i q))))))
        data.ends.adM la sa mvw
      have zOX : bVH (M.v : E3) ''
          range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (Q (E (g (a01 data i q))))) = range γ := by
        simpa only [← range_comp, Function.comp_def, jfw] using r8
      rw [zOX] at heq
      exact heq.symm
    refine ⟨-la, lm, -sa, sm, neg_neg_of_pos hsa, hsm, neg_lt_neg hla, hlm,
      eHz (M.v : E3) A, B, Na, Nm, hNa, hNm,
      ⟨min τa τm, lt_min hτa hτm, ?_⟩, iCC, hB, zOW, eY6⟩
    intro y hy
    exact ⟨mvx y (by linarith [min_le_left τa τm]),
      mvz y (by linarith [min_le_right τa τm])⟩
theorem zOY
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (E F Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aRv : ∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y)
    (a4m : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (bGq : ∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Q y = y)
    (f3Z : EqOn Q id {y | inner Real (M.v : E3) y = data.ends.adM})
    (lP : ∀ D ∈ data.ends.caps,
      EqOn (Q ∘ E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q)))
    (i : Fin 3) (j : data.ends.aLu) (agN : data.labels i = Sum.inr j)
    {w : Real} (hw : 0 < w)
    (hconstant : ∀ z ∈ Icc data.ends.adM (data.ends.adM + w),
      range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (Q (E (g ((data.ends.upper j.1.1 j.1.2 j.2).chart (q, z)))))) =
      range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (E (g (data.ends.bt5 j q)))))
    {r : Real} (hr : 0 < r) (C : OpenPartialHomeomorph (S1 × Real) S2)
    (hCs : C.source = univ ×ˢ Ioo (-r) r)
    (f30 : ∀ q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C (q, z))) =
        (-data.ends.adM + z) • (-(M.v : E3)) +
          ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
            (data.toalJ.aa7 (C (q, 0))) : E3))
    (bwB : range (fun q : S1 => C (q, 0)) = data.am9 i '' sphere (0 : E2) 1)
    (coi : ∀ q z, z ∈ Ioo (-r) 0 → C (q, z) ∈ data.am9 i '' ball (0 : E2) 1) :
    let γ : S1 → Hemisphere.Plane (-(M.v : E3)) := fun q =>
      (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (data.toalJ.aa7 (C (q, 0)))
    ∃ l s : Real, ∃ hs : s < 0, l < (-data.ends.adM) ∧
      ∃ A : (Hemisphere.Plane (-(M.v : E3))) ≃ₘ[Real] (Hemisphere.Plane (-(M.v : E3))),
      ∃ Na Nm : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Na y = y) ∧
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Nm y = y) ∧
        (∃ η : Real, 0 < η ∧ ∀ y, (-data.ends.adM) - η ≤ inner Real (-(M.v : E3)) y →
          Na y = Q y ∧ Nm y = Q y) ∧
        A '' sphere (0 : Hemisphere.Plane (-(M.v : E3))) 1 = range γ ∧
        Na '' ((E ∘ g) '' aQL data.ends (data.labels i)) =
          agE (by simpa using norm_eq_of_mem_sphere M.v : ‖-(M.v : E3)‖ = 1) l s hs.ne A ''
            ah3 (-(M.v : E3)) ∪ aYk (range γ) l (-data.ends.adM) ∧
        Nm '' ((fun q : S2 => data.toalJ.aa7 q) ''
          data.toalJ.a8e i) =
          agE (by simpa using norm_eq_of_mem_sphere M.v : ‖-(M.v : E3)‖ = 1) l s hs.ne A ''
            ah3 (-(M.v : E3)) ∪ aYk (range γ) l (-data.ends.adM) := by
  obtain ⟨la, lm, sa, sm, hsa, hsm, hla, hlm, A, B, Na, Nm, hNa, hNm,
      ⟨η, hη, kF⟩, hA, hB, dWE, eY6⟩ :=
    zOV data hg Φ χ H hH
      hχ apm ae0 E F Q aRv a4m bGq f3Z lP brA
      bkx i j agN hw hconstant hr C hCs f30 bwB coi
  obtain ⟨c, hcb, K, hK, R, bfi, crt, eAu⟩ :=
    qxI
      (by simpa using norm_eq_of_mem_sphere M.v : ‖-(M.v : E3)‖ = 1) B A (hB.trans hA.symm) hlm hla hsm hsa
  have bog (y : E3) : inner Real (-(M.v : E3)) (Q y) = inner Real (-(M.v : E3)) y := by
    simp only [inner_neg_left, a4m]
  obtain ⟨Km, hKm, mvA⟩ := hNm
  let w := min η (((-data.ends.adM) - c) / 2)
  have hw : 0 < w := lt_min hη (by linarith)
  have hwη : w ≤ η := min_le_left _ _
  have hwc : w ≤ ((-data.ends.adM) - c) / 2 := min_le_right _ _
  refine ⟨la, sa, hsa, hla, A, Na, Nm.trans R, hNa,
    ⟨Km ∪ K, hKm.union hK, ?_⟩, ⟨w, hw, ?_⟩, hA, dWE, ?_⟩
  · intro y hy
    change R (Nm y) = y
    rw [mvA y (fun h => hy (Or.inl h)), bfi y (fun h => hy (Or.inr h))]
  · intro y hy
    have hyη : (-data.ends.adM) - η ≤ inner Real (-(M.v : E3)) y := by linarith
    refine ⟨(kF y hyη).1, ?_⟩
    change R (Nm y) = Q y
    rw [(kF y hyη).2, crt _ (by rw [bog]; linarith)]
  · change (R ∘ Nm) '' _ = _
    rw [image_comp, eY6]
    simpa only [hB] using eAu
theorem zO0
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
      (∀ j z, z ∈ Icc (data.ends.adM - δ) (data.ends.adM + δ) →
        range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
          (Q (E (g ((data.ends.upper j.1.1 j.1.2 j.2).chart (q, z)))))) =
        range (fun q : S1 => (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
          (E (g (data.ends.bt5 j q))))) ∧
      ∀ j : data.ends.aLu,
        let γ : S1 → Hemisphere.Plane (-(M.v : E3)) := fun q =>
          (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0)))
        ∃ l s : Real, ∃ hs : s < 0, l < (-data.ends.adM) ∧
          ∃ A : (Hemisphere.Plane (-(M.v : E3))) ≃ₘ[Real] (Hemisphere.Plane (-(M.v : E3))),
          ∃ Na Nm : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
            (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Na y = y) ∧
            (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Nm y = y) ∧
            (∃ η : Real, 0 < η ∧ ∀ y, (-data.ends.adM) - η ≤ inner Real (-(M.v : E3)) y →
              Na y = Q y ∧ Nm y = Q y) ∧
            A '' sphere (0 : Hemisphere.Plane (-(M.v : E3))) 1 = range γ ∧
            Na '' ((E ∘ g) '' aQL data.ends (data.labels (data.labels.symm (.inr j)))) =
              agE (by simpa using norm_eq_of_mem_sphere M.v : ‖-(M.v : E3)‖ = 1) l s hs.ne A ''
                ah3 (-(M.v : E3)) ∪ aYk (range γ) l (-data.ends.adM) ∧
            Nm '' ((fun q : S2 => data.toalJ.aa7 q) ''
              data.toalJ.a8e (data.labels.symm (.inr j))) =
              agE (by simpa using norm_eq_of_mem_sphere M.v : ‖-(M.v : E3)‖ = 1) l s hs.ne A ''
                ah3 (-(M.v : E3)) ∪ aYk (range γ) l (-data.ends.adM) := by
  obtain ⟨r, δ, hr, hδ, hδr, Q, C, hQh, hQc, bTi, lP, hCs,
      iJb, bwB, coi, hconstant⟩ :=
    zOR data hg Φ χ H hH hχ
      apm ae0 E F aRv cUB brA bkx btA
  refine ⟨r, δ, hr, hδ, hδr, Q, C, hQh, hQc, bTi, lP, hCs,
    iJb, bwB, coi, hconstant, ?_⟩
  intro j
  exact zOY
    data hg Φ χ H hH hχ apm ae0 E F Q aRv hQh hQc bTi lP brA bkx
    (data.labels.symm (.inr j)) j (data.labels.apply_symm_apply _) hδ
    (fun z hz => hconstant j z ⟨by linarith [hz.1], hz.2⟩)
    hr (C j) (hCs j) (iJb j) (bwB j) (coi j)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
