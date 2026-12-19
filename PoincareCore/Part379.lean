/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Connected
import PoincareCore.Part375
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsCompact
local notation:max "Qe" => DiscreteTopology
local notation:max "Qf" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem qxI
    {v : E3} (hv : ‖v‖ = 1)
    (A B : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 =
      B '' sphere (0 : Hemisphere.Plane v) 1)
    {da db b sa sb : Real} (hda : da < b) (hdb : db < b)
    (hsa : sa < 0) (hsb : sb < 0) :
    ∃ c : Real, c < b ∧ ∃ K : Set E3, Qd K ∧
      ∃ R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, R y = y) ∧ (∀ y, c ≤ inner Real v y → R y = y) ∧
        R '' (agE hv da sa hsa.ne A '' ah3 v ∪
          aYk (A '' sphere (0 : Hemisphere.Plane v) 1) da b) =
          agE hv db sb hsb.ne B '' ah3 v ∪
            aYk (A '' sphere (0 : Hemisphere.Plane v) 1) db b := by
  let J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro hv0; simp [hv0] at hv)).repr.symm
  let D := J.toContinuousLinearEquiv.toDiffeomorph.trans A
  let γ : S1 → Hemisphere.Plane v := fun q => A (J q)
  have hc := contMDiff_coe_sphere (n := 1) (m := ∞) (E := E2)
  have hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ := by
    apply Poincare.Geometry.Manifold.bj0
      (D.contMDiff.comp hc) (D.injective.comp Subtype.val_injective)
    intro q
    change Injective (mfderiv (𝓡 1) 𝓘(Real, Hemisphere.Plane v)
      (D ∘ (fun q : S1 => (q : E2))) q)
    rw [mfderiv_comp q (D.contMDiff.mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) q)]
    exact (D.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (by convert! injective_mvfderiv_subtypeVal_sphere q)
  have hA : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ := by
    change A '' sphere (0 : Hemisphere.Plane v) 1 =
      range (A ∘ J ∘ (fun q : S1 => (q : E2)))
    rw [range_comp, range_comp, Subtype.range_coe_subtype, ofPred_mem_eq,
      J.image_sphere, map_zero]
  obtain ⟨c, _, hcb, K, hK, R, hR, kF, hi⟩ :=
    qxd hv γ hγ A B hA
      (fq.symm.trans hA) hda hdb hsa hsb
  exact ⟨c, hcb, K, hK, R, hR, kF, by simpa only [← hA] using hi⟩
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zO1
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
    (f3Z : EqOn Q id {y | inner Real (M.v : E3) y = data.ends.adT})
    (lP : ∀ D ∈ data.ends.caps,
      EqOn (Q ∘ E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q)))
    (i : Fin 3) (j : data.ends.aE1) (agN : data.labels i = Sum.inl j)
    {w : Real} (hw : 0 < w)
    (hconstant : ∀ z ∈ Icc (data.ends.adT - w) data.ends.adT,
      range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (Q (E (g ((data.ends.lower j.1.1 j.1.2 j.2).chart (q, z)))))) =
      range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (E (g (data.ends.bhT j q)))))
    {r : Real} (hr : 0 < r) (C : OpenPartialHomeomorph (S1 × Real) S2)
    (hCs : C.source = univ ×ˢ Ioo (-r) r)
    (f30 : ∀ q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C (q, z))) =
        (data.ends.adT + z) • (M.v : E3) +
          ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (data.toalJ.aa7 (C (q, 0))) : E3))
    (bwB : range (fun q : S1 => C (q, 0)) = data.am9 i '' sphere (0 : E2) 1)
    (coi : ∀ q z, z ∈ Ioo (-r) 0 → C (q, z) ∈ data.am9 i '' ball (0 : E2) 1) :
    let γ : S1 → Hemisphere.Plane (M.v : E3) := fun q =>
      (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (data.toalJ.aa7 (C (q, 0)))
    ∃ la lm sa sm : Real, ∃ hsa : sa < 0, ∃ hsm : sm < 0,
      la < data.ends.adT ∧ lm < data.ends.adT ∧
      ∃ A B : (Hemisphere.Plane (M.v : E3)) ≃ₘ[Real] (Hemisphere.Plane (M.v : E3)),
      ∃ Na Nm : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Na y = y) ∧
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Nm y = y) ∧
        (∃ η : Real, 0 < η ∧ ∀ y, data.ends.adT - η ≤ inner Real (M.v : E3) y →
          Na y = Q y ∧ Nm y = Q y) ∧
        A '' sphere (0 : Hemisphere.Plane (M.v : E3)) 1 = range γ ∧
        B '' sphere (0 : Hemisphere.Plane (M.v : E3)) 1 = range γ ∧
        Na '' ((E ∘ g) '' aQL data.ends (data.labels i)) =
          agE (norm_eq_of_mem_sphere M.v) la sa hsa.ne A ''
            ah3 (M.v : E3) ∪ aYk (range γ) la data.ends.adT ∧
        Nm '' ((fun q : S2 => data.toalJ.aa7 q) ''
          data.toalJ.a8e i) =
          agE (norm_eq_of_mem_sphere M.v) lm sm hsm.ne B ''
            ah3 (M.v : E3) ∪ aYk (range γ) lm data.ends.adT := by
  let γ : S1 → Hemisphere.Plane (M.v : E3) := fun q =>
    (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
      (data.toalJ.aa7 (C (q, 0)))
  have f31 (q : S1) : Q (E (g (a01 data i q))) =
      E (g (a01 data i q)) := by
    apply f3Z
    change inner Real (M.v : E3) (E (g (a01 data i q))) = _
    rw [aRv]
    simpa only [a01, agN, axt.bhT] using
      (data.ends.lower j.1.1 j.1.2 j.2).by4 q data.ends.adT ⟨j.2.le, le_rfl⟩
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
  have r8 : range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
      (Q (E (g (a01 data i q))))) = range γ := by
    simpa only [← range_comp, Function.comp_def] using
      congrArg (fun S : Set E3 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto '' S) lW
  have eY5 (q : S1) : Q (E (g (data.ends.bhT j q))) =
      E (g (data.ends.bhT j q)) := by
    simpa only [a01, agN] using f31 q
  obtain ⟨v, b, c, la, sa, mvw, aAg, τa, hτa, A, Na, hNa, mvx, hA, dWE⟩ :=
    qxH data hg i E Q aRv
      a4m bGq lP hw (by
        rw [agN]
        simpa only [a01, agN, eY5] using hconstant)
  rcases aAg with ⟨rfl, rfl, rfl, hla, hsa, _⟩ | ⟨_, _, _, _, _, k, hk⟩
  · obtain ⟨lm, sm, hsm, hlm, B, Nm, hNm, ⟨τm, hτm, mvz⟩, hB, eY6⟩ :=
      qxE data i
        (norm_eq_of_mem_sphere M.v) (Or.inl ⟨rfl, rfl⟩)
        (j70 data Φ χ H hH hχ apm ae0 i j agN).2
        Q a4m bGq hr C hCs γ f30 bwB coi
    refine ⟨la, lm, sa, sm, hsa, hsm, hla, hlm, A, B, Na, Nm, hNa, hNm,
      ⟨min τa τm, lt_min hτa hτm, ?_⟩, hA.trans r8, hB, ?_, eY6⟩
    · intro y hy
      exact ⟨mvx y (by linarith [min_le_left τa τm]),
        mvz y (by linarith [min_le_right τa τm])⟩
    · rw [uIcc_of_le hla.le, r8] at dWE
      rw [eAr]
      exact dWE
  · rw [agN] at hk
    cases hk
theorem zO2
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
    (f3Z : EqOn Q id {y | inner Real (M.v : E3) y = data.ends.adT})
    (lP : ∀ D ∈ data.ends.caps,
      EqOn (Q ∘ E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q)))
    (i : Fin 3) (j : data.ends.aE1) (agN : data.labels i = Sum.inl j)
    {w : Real} (hw : 0 < w)
    (hconstant : ∀ z ∈ Icc (data.ends.adT - w) data.ends.adT,
      range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (Q (E (g ((data.ends.lower j.1.1 j.1.2 j.2).chart (q, z)))))) =
      range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (E (g (data.ends.bhT j q)))))
    {r : Real} (hr : 0 < r) (C : OpenPartialHomeomorph (S1 × Real) S2)
    (hCs : C.source = univ ×ˢ Ioo (-r) r)
    (f30 : ∀ q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C (q, z))) =
        (data.ends.adT + z) • (M.v : E3) +
          ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (data.toalJ.aa7 (C (q, 0))) : E3))
    (bwB : range (fun q : S1 => C (q, 0)) = data.am9 i '' sphere (0 : E2) 1)
    (coi : ∀ q z, z ∈ Ioo (-r) 0 → C (q, z) ∈ data.am9 i '' ball (0 : E2) 1) :
    let γ : S1 → Hemisphere.Plane (M.v : E3) := fun q =>
      (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (data.toalJ.aa7 (C (q, 0)))
    ∃ l s : Real, ∃ hs : s < 0, l < data.ends.adT ∧
      ∃ A : (Hemisphere.Plane (M.v : E3)) ≃ₘ[Real] (Hemisphere.Plane (M.v : E3)),
      ∃ Na Nm : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Na y = y) ∧
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Nm y = y) ∧
        (∃ η : Real, 0 < η ∧ ∀ y, data.ends.adT - η ≤ inner Real (M.v : E3) y →
          Na y = Q y ∧ Nm y = Q y) ∧
        A '' sphere (0 : Hemisphere.Plane (M.v : E3)) 1 = range γ ∧
        Na '' ((E ∘ g) '' aQL data.ends (data.labels i)) =
          agE (norm_eq_of_mem_sphere M.v) l s hs.ne A ''
            ah3 (M.v : E3) ∪ aYk (range γ) l data.ends.adT ∧
        Nm '' ((fun q : S2 => data.toalJ.aa7 q) ''
          data.toalJ.a8e i) =
          agE (norm_eq_of_mem_sphere M.v) l s hs.ne A ''
            ah3 (M.v : E3) ∪ aYk (range γ) l data.ends.adT := by
  obtain ⟨la, lm, sa, sm, hsa, hsm, hla, hlm, A, B, Na, Nm, hNa, hNm,
      ⟨η, hη, kF⟩, hA, hB, dWE, eY6⟩ :=
    zO1 data hg Φ χ H hH
      hχ apm ae0 E F Q aRv a4m bGq f3Z lP brA
      bkx i j agN hw hconstant hr C hCs f30 bwB coi
  obtain ⟨c, hcb, K, hK, R, bfi, crt, eAu⟩ :=
    qxI
      (norm_eq_of_mem_sphere M.v) B A (hB.trans hA.symm) hlm hla hsm hsa
  obtain ⟨Km, hKm, mvA⟩ := hNm
  let w := min η ((data.ends.adT - c) / 2)
  have hw : 0 < w := lt_min hη (by linarith)
  have hwη : w ≤ η := min_le_left _ _
  have hwc : w ≤ (data.ends.adT - c) / 2 := min_le_right _ _
  refine ⟨la, sa, hsa, hla, A, Na, Nm.trans R, hNa,
    ⟨Km ∪ K, hKm.union hK, ?_⟩, ⟨w, hw, ?_⟩, hA, dWE, ?_⟩
  · intro y hy
    change R (Nm y) = y
    rw [mvA y (fun h => hy (Or.inl h)), bfi y (fun h => hy (Or.inr h))]
  · intro y hy
    have hyη : data.ends.adT - η ≤ inner Real (M.v : E3) y := by linarith
    refine ⟨(kF y hyη).1, ?_⟩
    change R (Nm y) = Q y
    rw [(kF y hyη).2, crt _ (by rw [a4m]; linarith)]
  · change (R ∘ Nm) '' _ = _
    rw [image_comp, eY6]
    simpa only [hB] using eAu
theorem zO3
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
    ∃ C : data.ends.aE1 → OpenPartialHomeomorph (S1 × Real) S2,
      (∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y) ∧
      (∃ S : Set E3, IsCompact S ∧ ∀ y ∉ S, Q y = y) ∧
      EqOn Q id {y | inner Real (M.v : E3) y = data.ends.adT} ∧
      (∀ D ∈ data.ends.caps, EqOn (Q ∘ E ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
      (∀ j, (C j).source = univ ×ˢ Ioo (-r) r) ∧
      (∀ j q z, z ∈ Ioo (-r) r →
        Q (data.toalJ.aa7 (C j (q, z))) =
          (data.ends.adT + z) • (M.v : E3) +
            ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
              (data.toalJ.aa7 (C j (q, 0))) : E3)) ∧
      (∀ j, range (fun q : S1 => C j (q, 0)) =
        data.am9 (data.labels.symm (.inl j)) '' sphere (0 : E2) 1) ∧
      (∀ j q z, z ∈ Ioo (-r) 0 → C j (q, z) ∈
        data.am9 (data.labels.symm (.inl j)) '' ball (0 : E2) 1) ∧
      (∀ j z, z ∈ Icc (data.ends.adT - δ) (data.ends.adT + δ) →
        range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (Q (E (g ((data.ends.lower j.1.1 j.1.2 j.2).chart (q, z)))))) =
        range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (E (g (data.ends.bhT j q))))) ∧
      ∀ j : data.ends.aE1,
        let γ : S1 → Hemisphere.Plane (M.v : E3) := fun q =>
          (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0)))
        ∃ l s : Real, ∃ hs : s < 0, l < data.ends.adT ∧
          ∃ A : (Hemisphere.Plane (M.v : E3)) ≃ₘ[Real] (Hemisphere.Plane (M.v : E3)),
          ∃ Na Nm : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
            (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Na y = y) ∧
            (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Nm y = y) ∧
            (∃ η : Real, 0 < η ∧ ∀ y, data.ends.adT - η ≤ inner Real (M.v : E3) y →
              Na y = Q y ∧ Nm y = Q y) ∧
            A '' sphere (0 : Hemisphere.Plane (M.v : E3)) 1 = range γ ∧
            Na '' ((E ∘ g) '' aQL data.ends (data.labels (data.labels.symm (.inl j)))) =
              agE (norm_eq_of_mem_sphere M.v) l s hs.ne A ''
                ah3 (M.v : E3) ∪ aYk (range γ) l data.ends.adT ∧
            Nm '' ((fun q : S2 => data.toalJ.aa7 q) ''
              data.toalJ.a8e (data.labels.symm (.inl j))) =
              agE (norm_eq_of_mem_sphere M.v) l s hs.ne A ''
                ah3 (M.v : E3) ∪ aYk (range γ) l data.ends.adT := by
  obtain ⟨r, δ, hr, hδ, hδr, Q, C, hQh, hQc, bTi, lP, hCs,
      iJb, bwB, coi, hconstant⟩ :=
    zOU data hg Φ χ H hH hχ
      apm ae0 E F aRv cUB brA bkx btA
  refine ⟨r, δ, hr, hδ, hδr, Q, C, hQh, hQc, bTi, lP, hCs,
    iJb, bwB, coi, hconstant, ?_⟩
  intro j
  exact zO2
    data hg Φ χ H hH hχ apm ae0 E F Q aRv hQh hQc bTi lP brA bkx
    (data.labels.symm (.inl j)) j (data.labels.apply_symm_apply _) hδ
    (fun z hz => hconstant j z ⟨hz.1, by linarith [hz.2]⟩)
    hr (C j) (hCs j) (iJb j) (bwB j) (coi j)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d.Planar
open akl.Terminal.Reflection Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def qwi {f : S2 → E3} {p : S2} (s : cvT f p) : Prop :=
  ∃ data : ayn s.reduction s.path p s.chart,
    let d := data.toalJ
    ∃ (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
      (K : Set E2) (χ : Real → Real),
      (∀ z x, Φ 0 z x = x) ∧
      ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2) ∧
      ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2) ∧
      Qd K ∧ (∀ u z x, x ∉ K → Φ u z x = x) ∧
      ContDiff Real ∞ χ ∧ (∀ z ∈ d.I, χ z = 1) ∧
      (∀ z ∈ d.I, Φ 1 z '' d.A z = d.B z) ∧
      (∀ i, ayP Φ 1 '' (d.C i ∩ d.aKX) =
        d.awq i ∩ d.aqh) ∧
      ∃ ρ > 0, ∃ U : Set E3, IsOpen U ∧ agC ρ ⊆ s.chart.source ∧
        (∀ x ∈ agC ρ,
          (Real.sqrt d.scale)⁻¹ • x ∈ closedBall (0 : E2) d.aPi) ∧
        (d.flatten ∘ s.leaf ∘ s.chart) '' agC ρ ⊆ U ∧
        ∀ u, EqOn (ayP Φ u) id U
private theorem zM4
    {f : S2 → E3} {p : S2} (s : cvT f p)
    (h : j7K s) : qwi s := by
  obtain ⟨data, Φ, K, χ, acg⟩ := h
  exact ⟨zM5 data, Φ, K, χ, acg⟩
theorem zMT
    {f : S2 → E3} {p : S2} (s : cvT f p) : qwi s := by
  rcases zMW s with acg | acg
  · exact zM4 s acg
  obtain ⟨s', hv, _, hg, lP, he, oC, data, Φ, K, χ,
    hzero, hΦ, hΦinv, hK, hfix, hχ, awy, apm, ae0,
    ρ, hρ, U, hU, hsource, oq, amm, auI⟩ := acg
  let d := data.toalJ
  obtain ⟨A, hl, hu, L, adJ⟩ := zM3 s s' hv hg lP oC d
  let cK6 := zM6 s s' hv hg he data A hl hu L adJ
  let G := iIY s s' hv hg he d A hl hu L
  have hGI (z : Real) : z ∈ G.I ↔ -z ∈ d.I :=
    j7L s s' hv hg he d A hl hu L z
  refine ⟨cK6, dWC Φ, K, (fun z => χ (-z)),
    (fun z x => hzero (-z) x), qwj Φ hΦ,
    qwk Φ hΦinv, hK,
    (fun u z x hx => hfix u (-z) x hx), hχ.comp contDiff_neg,
    (fun z hz => awy (-z) ((hGI z).mp hz)), ?_, ?_,
    ρ, hρ, Rz '' U, Rz.toHomeomorph.isOpenMap U hU, ?_, ?_, ?_,
    zM7 Φ auI⟩
  · intro z hz
    change Φ 1 (-z) '' G.A z = G.B z
    rw [qwl s s' hv hg he d A hl hu L,
      qwm s s' hv hg he d A hl hu L]
    exact apm (-z) ((hGI z).mp hz)
  · intro i
    change ayP (dWC Φ) 1 '' (G.C i ∩ G.aKX) =
      G.awq i ∩ G.aqh
    rw [qwn s s' hv hg he d A hl hu L adJ,
      qwo s s' hv hg he d A hl hu L,
      qwp s s' hv hg he d A hl hu L,
      qwq s s' hv hg he d A hl hu L,
      ← j7M, qwr]
    change Rz '' (ahp.ayP Φ 1 '' (d.C i ∩ d.aKX)) = _
    rw [ae0 i, j7M]
  · apply qws
    rw [← he]
    exact hsource
  · exact oq
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨d.flatten (s'.leaf (s'.chart (a5V x))),
      amm ⟨a5V x,
        (iIZ x ρ).mpr hx, rfl⟩, ?_⟩
    change Rz (d.flatten (s'.leaf (s'.chart (a5V x)))) =
      G.flatten (s.leaf (s.chart x))
    rw [j7N s s' hv hg he d A hl hu L]
    apply congrArg (fun q => Rz (d.flatten (s'.leaf q)))
    rw [he]
    change s.chart (a5V (a5V x)) = s.chart x
    rw [eYZ]
end Poincare.Manifold.kG.ahp.a8d.Planar
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abuM
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3) {R A : Set X}
    (hR : j3 e R) (beF : IsConnected R) (hB : Qd (frontier R))
    (j6 : bKn R) (hA : Qd A) (hAR : A ⊆ R) :
    ∃ C K F : Set X,
      Qd C ∧ IsConnected C ∧ j3 e C ∧ C ⊆ R ∧ frontier R ⊆ C ∧
      (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
        interior ((Subtype.val : R → X) ⁻¹' C) ∧
      Qd K ∧ IsConnected K ∧ j3 e K ∧ C ⊆ K ∧ K ⊆ R ∧
      F.Nonempty ∧ Qd F ∧ F ⊆ interior R ∧ Disjoint (frontier R) F ∧
      frontier K = frontier R ∪ F ∧
      frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F ∧
      (Subtype.val : R → X) ⁻¹' C ⊆
        interior ((Subtype.val : R → X) ⁻¹' K) ∧
      (∀ (x : R) (p : Path x x),
        (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
        ∃ H : p.Homotopy (Path.refl x),
          ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
      ∀ j : V2 → X, e5 e j D →
        Topology.IsEmbedding (fun z : D => j z) → MapsTo j D (R \ C) →
        (∀ z : D, j z ∈ F ↔ (z : V2) ∈ Q) →
        ∀ rim : C(Q, F), (∀ u : Q, (rim u : X) = j u) →
          FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) = 1 := by
  classical
  obtain ⟨C, hC, bgj, aXy, hCR, hBC, eDY, complexity,
    ⟨K, F, hK, a89, aRw, hCK, hKR, hFne, hF, hFi, hBF, cW, hrel,
      aHb, hloops, Z, s, B, g, n, pick, S, aAI, klX, hdim, hg, hgi,
      hS, hcover, hdisjoint, aqt, hcount, gbf⟩, hmin⟩ :=
    abt5 e hR beF hB j6 hA hAR
  refine ⟨C, K, F, hC, bgj, aXy, hCR, hBC, eDY,
    hK, a89, aRw, hCK, hKR, hFne, hF, hFi, hBF, cW, hrel,
    aHb, hloops, ?_⟩
  intro j hj hemb hjY kZ rim lW
  by_contra anv
  obtain ⟨M, bHd, hM, bNd, cEZ, hCM, hMR, abuN, ayo, abuO,
    abuP, a3u, e3P, dZN, iWg,
    Znew, edS, bpq, cWt, m, cjh, T, bzn,
    iVE, gbh, eIG, iWh, hT, hTc, cYL, bdn, eAB, abuR,
    abuS, _, aRe⟩ :=
    aRw.abuT hK hR.closed hKR beF j6
      hC.isClosed bgj hCR hBC hF (hFi.trans interior_subset)
      aHb hrel cW hloops hj hemb hjY kZ rim lW anv
      B klX hdim pick g hg hgi S hS (fun i => (aqt i).1)
      (fun i => (aqt i).2.1) hcover (fun i => (aqt i).2.2.2)
      hdisjoint aAI hcount
  apply hmin (Wall.bwV ((List.finRange m).map bzn)) ?_ ?_
  · refine ⟨M, bHd, hM, bNd, cEZ, hCM, hMR, abuN, ayo,
      abuO, abuP, a3u, e3P, dZN, iWg,
      Znew, edS, bpq, cWt, m, cjh, T, bzn,
      iVE, gbh, eIG, iWh, hT, bdn, abuR, ?_, abuS, rfl⟩
    intro i
    exact ⟨hTc i, cYL i,
      (subset_iUnion T i).trans bdn.subset, eAB i⟩
  · exact aRe.trans_eq gbf
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem anD.abc6
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    (avi : old.mate i ≠ i) {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (cWa (e := e) (R := R) old i L d) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨n, p, hpi, _hP, hpv, _hpbd, hpf, ⟨C⟩⟩ :=
    D.mUy lP
  obtain ⟨frame, closing, sigma, _hframe, _hclosing, _hPL, _himage,
      cV6, dI8, _hblock, aae, _hdisk, mJ, bQM, abD⟩ :=
    C.f9h D lP p hpi hpv hpf
  let t : Fin (n + 4) → ℝ := fun k => k.val
  have ht : StrictMono t := fun _ _ h => Nat.cast_lt.mpr h
  let K := fun k : Fin (n + 3) => D.complex.m6 {p k}
  have apj := C.iS9 D p hpv
  refine D.abc4 avi lP t ht K
    (fun k => (apj k).1) (fun k => (apj k).2.1) C.x C.y C.chart
    (fun k => (apj k).2.2) sigma
    (fun k => by
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using cV6 k)
    (fun k => by
      simpa only [t, K, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using dI8 k)
    (fun k => (frame k).eDl)
    (fun k j z hz => by
      apply aae k j z
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hz)
    closing ?_ ?_ ?_ cW hd oT
  · simpa [t, Nat.add_assoc, add_assoc] using abD
  · simpa [t, Nat.add_assoc, add_assoc] using mJ
  · simpa [t, Nat.add_assoc, add_assoc] using bQM
theorem asJ.q6h
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    (Q : SimplicialComplex ℝ P2) (hQ : Q.faces.Finite) (hQS : Q.space = S)
    (old : asJ f S) (hf : e5 e f S)
    (he : j3 e R)
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y))
    (hinterior : MapsTo f (aac f S) (interior R))
    (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    (i : old.Index) (avi : old.mate i ≠ i)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (cWa (e := e) (R := R) old i L d) := by
  obtain ⟨D, lP, _⟩ :=
    old.q5Z Q hQ hQS hf he mD hinterior i
  exact D.abc6 lP cW avi hd oT
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem anD.mUY
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    (hself : old.mate i = i) {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (gUW (e := e) (R := R) old i L d) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  let P := old.polygon i
  have hPi := (old.model i).1
  have hP := (old.model i).2.1
  have hPs : P.boundary ℝ = old.pieces i := rfl
  obtain ⟨n, p, hpi, _hP, hpv, _hpbd, hpf, ⟨C⟩⟩ :=
    D.mUy lP
  obtain ⟨frame, closing, sigma, _hframe, _hclosing, _hPL, _himage,
      cV6, dI8, _hblock, aae, _hdisk, mJ, bQM, abD⟩ :=
    C.f9h D lP p hpi hpv hpf
  let t : Fin (n + 4) → ℝ := fun k => k.val
  have ht : StrictMono t := fun _ _ h => Nat.cast_lt.mpr h
  let K := fun k : Fin (n + 3) => D.complex.m6 {p k}
  have apj := C.iS9 D p hpv
  refine D.mUZ hself lP cW t ht K
    (fun k => (apj k).1) (fun k => (apj k).2.1) C.x C.y C.chart
    (fun k => (apj k).2.2) sigma
    (fun k => by
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using cV6 k)
    (fun k => by
      simpa only [t, K, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using dI8 k)
    (fun k => (frame k).eDl)
    (fun k j z hz => by
      apply aae k j z
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hz)
    closing ?_ ?_ ?_ P hP hPi hPs hd oT
  · simpa [t, Nat.add_assoc, add_assoc] using abD
  · simpa [t, Nat.add_assoc, add_assoc] using mJ
  · simpa [t, Nat.add_assoc, add_assoc] using bQM
theorem asJ.abc5
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    (Q : SimplicialComplex ℝ P2) (hQ : Q.faces.Finite) (hQS : Q.space = S)
    (old : asJ f S) (hf : e5 e f S)
    (he : j3 e R)
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y))
    (hinterior : MapsTo f (aac f S) (interior R))
    (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    (i : old.Index) (hself : old.mate i = i)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (gUW (e := e) (R := R) old i L d) := by
  obtain ⟨D, lP, _⟩ :=
    old.q5Z Q hQ hQS hf he mD hinterior i
  exact D.mUY lP cW hself hd oT
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem anM.abkh
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R)
    (hf : e5 e f D2) (he : j3 e R)
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hself : old.mate i = i) (hiQ : Disjoint (old.pieces i) Q2) :
    ∃ g : V2 → X, e5 e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 < aTY f D2 Q2 ∧
      Nonempty (anM e g R) := by
  obtain ⟨D, lP, _hcharts, _horder⟩ :=
    old.abj3 hf he hin cW i hself hiQ
  obtain ⟨A⟩ := D.mUY lP hf hin cW hself
    (L := 1) (d := 1 / 8) (by norm_num) (by norm_num)
  exact old.mVr hf he hin cW A.depth_pos A.a7g
    (b := 1 / 16) (by norm_num) (by norm_num)
    A.iG A.iG_PL A.iG_fibers A.iG_interior A.dhe
    A.chart A.bwT A.cWb A.b3s i A.eDq A.middle
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace Geometry.aSp
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem aaZo {ι : Type*} [Finite ι]
    (a r : ι → Set V4) (ha : ∀ i, c8 V3 (a i) (r i))
    (haS : ∀ i, a i ⊆ sphere)
    (cpw : Pairwise fun i j => Disjoint (a i) (a j))
    (hao : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a i \ r i))) :
    ∃ K : SimplicialComplex ℝ V4,
      K.faces.Finite ∧ K.space = sphere \ ⋃ i, a i \ r i := by
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := dXA
  obtain ⟨_,_,_,_,_,_,⟨_,⟨U,hU,hUs,_⟩,_⟩,_⟩ := gQR
  obtain ⟨K,hK,hKs⟩ := L.a8k U hL hU
  rw [hLs,hUs,e0c] at hKs
  have bkK := (qZC a r ha haS cpw hao).1
  have hclosed : IsClosed (sphere \ ⋃ i, a i \ r i) := by
    have heq : (Subtype.val : sphere → V4) ''
        ((Subtype.val : sphere → V4) ⁻¹' (sphere \ ⋃ i, a i \ r i)) =
          sphere \ ⋃ i, a i \ r i :=
      image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using
        (sdiff_subset                  : sphere \ ⋃ i, a i \ r i ⊆ sphere))
    rw [← heq]
    exact isClosed_frontier.isClosedMap_subtype_val _ bkK
  obtain ⟨_,P,_,_,_,_,_,hP,hPs,_⟩ :=
    K.mNy hK a r ha
      (fun i => (haS i).trans hKs.symm.subset) cpw (hKs.symm ▸ hclosed)
  exact ⟨P,hP,hPs.trans (by rw [hKs])⟩
end Geometry.aSp
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
local notation "Cube" => closedBall (0 : V3) 1
theorem j3.aaY8
    {X E ι κ ν : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite κ] [Finite ν]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X} {M : Set E}
    (hD : j3 e D) (hDc : IsConnected D) (hDR : D ⊆ R)
    (A r : κ → Set V4) (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ Sphere)
    (aSX : Pairwise fun i j => Disjoint (A i) (A j))
    (hAo : ∀ i, IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A i \ r i)))
    (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (G : R ≃ₜ M) (hG : ∀ x : R, (G x : E) = f x)
    (C : M ≃ₜ (Sphere \ ⋃ i, A i \ r i : Set V4)) (hC : C.f8)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C (G x) : V4) ∈ ⋃ i, r i)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier D = ⋃ i, S i) :
    let T := fun i => (fun x : R => (C (G x) : V4)) ''
      ((Subtype.val : R → X) ⁻¹' S i)
    ∃ B : ν → Set V4,
      (∀ i, c8 V3 (B i) (T i) ∧ B i ⊆ Sphere ∧
        IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B i \ T i))) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (fun x : R => (C (G x) : V4)) '' ((Subtype.val : R → X) ⁻¹' interior D) =
        Sphere \ ⋃ i, B i ∧
      (fun x : R => (C (G x) : V4)) '' ((Subtype.val : R → X) ⁻¹' D) =
        Sphere \ ⋃ i, B i \ T i ∧
      ∃ H : D ≃ₜ (Sphere \ ⋃ i, B i \ T i : Set V4),
        ∀ x : D, (H x : V4) = C (G ⟨x, hDR x.property⟩) := by
  classical
  let Q : Set V4 := Sphere \ ⋃ i, A i \ r i
  let Qr : Set Sphere := (Subtype.val : Sphere → V4) ⁻¹' Q
  let q : R → V4 := fun x => C (G x)
  let T : ν → Set V4 := fun i => q '' ((Subtype.val : R → X) ⁻¹' S i)
  have hQS : Q ⊆ Sphere := sdiff_subset
  obtain ⟨hQr, _, bd0⟩ :=
    Geometry.aSp.qZC A r hA hAS aSX hAo
  change IsClosed Qr at hQr
  change frontier Qr = (Subtype.val : Sphere → V4) ⁻¹' (⋃ i, r i) at bd0
  let J : Qr ≃ₜ Q := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (by simpa only [Subtype.range_coe] using hQS)
  let H : R ≃ₜ Qr := G.trans (C.trans J.symm)
  have hHv (x : R) : ((H x : Qr) : Sphere).val = q x := by
    change (J (J.symm (C (G x))) : V4) = (C (G x) : V4)
    rw [J.apply_symm_apply]
  have dso : ∀ x : R, (x : X) ∈ frontier R ↔ (H x : Sphere) ∈ frontier Qr := by
    intro x
    rw [bd0]
    change (x : X) ∈ frontier R ↔ ((H x : Qr) : Sphere).val ∈ ⋃ i, r i
    rw [hHv]
    exact hmark x
  let P : Set Sphere := (Subtype.val : Qr → Sphere) ''
    (H '' ((Subtype.val : R → X) ⁻¹' D))
  have a98 : IsClosed P := hQr.isClosedMap_subtype_val _
    (H.isClosedMap _ (hD.closed.preimage continuous_subtype_val))
  have hint : interior P = (Subtype.val : Qr → Sphere) ''
      (H '' ((Subtype.val : R → X) ⁻¹' interior D)) :=
    H.aaYJ dso hDR
  have hcl : closure (interior P) = P := by
    have iq6 : closure (interior D) ⊆ R := by rw [hD.aJn]; exact hDR
    rw [hint, H.aaYK hQr iq6, hD.aJn]
  have hIc : IsConnected (interior P) := by
    have hsource : IsConnected ((Subtype.val : R → X) ⁻¹' interior D) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := (hD.cDZ hDc).nonempty
        exact ⟨⟨x, hDR (interior_subset hx)⟩, hx⟩
      · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        rw [image_preimage_eq_of_subset (by
          simpa only [Subtype.range_coe] using (interior_subset.trans hDR : interior D ⊆ R))]
        exact (hD.cDZ hDc).isPreconnected
    rw [hint]
    exact (hsource.image H H.continuous.continuousOn).image Subtype.val
      continuous_subtype_val.continuousOn
  have f76 : frontier (interior P) =
      (Subtype.val : Qr → Sphere) '' (H '' ((Subtype.val : R → X) ⁻¹' frontier D)) := by
    have hh : frontier (interior P) = frontier P := by
      rw [frontier, hcl, interior_interior, a98.frontier_eq]
    exact hh.trans (H.aaYL hQr hD.closed dso hDR)
  have hSR (i : ν) : S i ⊆ R :=
    (subset_iUnion S i).trans (cW.symm.subset.trans (hD.closed.frontier_subset.trans hDR))
  have bMZ : Function.Injective q := by
    intro x y hxy
    exact G.injective (C.injective (Subtype.ext hxy))
  have e0e : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x, hxi, hxz⟩ ⟨y, hyj, hyz⟩
    have hxy := bMZ (hxz.trans hyz.symm)
    subst y
    exact disjoint_left.mp (aP4 hij) hxi hyj
  have hTS (i : ν) : T i ⊆ Sphere := by
    rintro _ ⟨x, _, rfl⟩
    exact (C (G x)).property.1
  have aaY9 (i : ν) : ∃ d : T i ≃ₜ frontier Cube, d.f8 :=
    (sS i).aaZa (hSR i) f hf G hG C hC
  choose d hd using aaY9
  have c4Y : frontier (interior P) = ⋃ i, (Subtype.val : Sphere → V4) ⁻¹' T i := by
    rw [f76, cW]
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, ⟨x, hxi, (hHv x).symm⟩⟩
    · intro hz
      obtain ⟨i, x, hxi, hxz⟩ := mem_iUnion.mp hz
      refine ⟨H x, ⟨x, mem_iUnion.mpr ⟨i, hxi⟩, rfl⟩, ?_⟩
      exact Subtype.ext ((hHv x).trans hxz)
  obtain ⟨B, hB, avM, hBI, hBP⟩ := Set.aaY6
    T d hd hTS e0e isOpen_interior hIc c4Y
  have himage (W : Set X) : (Subtype.val : Sphere → V4) ''
      ((Subtype.val : Qr → Sphere) '' (H '' ((Subtype.val : R → X) ⁻¹' W))) =
      q '' ((Subtype.val : R → X) ⁻¹' W) := by
    rw [image_image, image_image]
    congr 1
    funext x
    exact hHv x
  rw [hint, himage] at hBI
  rw [hcl] at hBP
  change (Subtype.val : Sphere → V4) '' P = _ at hBP
  rw [show P = (Subtype.val : Qr → Sphere) ''
    (H '' ((Subtype.val : R → X) ⁻¹' D)) from rfl, himage] at hBP
  refine ⟨B, hB, avM, hBI, hBP, ?_⟩
  let I : ((Subtype.val : R → X) ⁻¹' D) ≃ₜ D :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (by simpa only [Subtype.range_coe] using hDR)
  have aaZb : Topology.IsEmbedding q :=
    Topology.IsEmbedding.subtypeVal.comp (C.isEmbedding.comp G.isEmbedding)
  let model := I.symm.trans ((aaZb.homeomorphImage ((Subtype.val : R → X) ⁻¹' D)).trans
    (Homeomorph.setCongr hBP))
  refine ⟨model, fun x => ?_⟩
  change q (I.symm x) = q ⟨x, hDR x.property⟩
  have hIx : ((I.symm x : R) : X) = (x : X) :=
    congrArg (fun y : D => (y : X)) (I.apply_symm_apply x)
  exact congrArg q (show (I.symm x : R) = ⟨x, hDR x.property⟩ from Subtype.ext hIx)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aamo
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {D r : Set E} {S F : Set X}
    (hD : c8 (ℝ × ℝ) D r)
    (p : E × ℝ → X) (hp : e5 e p (D ×ˢ Icc (0 : ℝ) 1))
    (hpi : InjOn p (D ×ˢ Icc (0 : ℝ) 1))
    (kZ : ∀ z ∈ D ×ˢ Ioo (0 : ℝ) 1, p z ∈ S ↔ z.1 ∈ r)
    (hF : IsClosed F)
    (rP : ∀ z ∈ D ×ˢ Icc (0 : ℝ) 1, z.2 = 0 ∨ z.2 = 1 → p z ∉ F) :
    ∃ (a : ℝ) (ρ : V2 × ℝ → X), 0 < a ∧ a < 1/2 ∧
      e5 e ρ (Disk ×ˢ I) ∧ InjOn ρ (Disk ×ˢ I) ∧
      ρ '' (Disk ×ˢ I) = p '' (D ×ˢ Icc a (1-a)) ∧
      ρ '' (Rim ×ˢ I) = p '' (r ×ˢ Icc a (1-a)) ∧
      (∀ z ∈ Disk ×ˢ I, ρ z ∈ S ↔ z.1 ∈ Rim) ∧
      (∀ b : Bool, Disjoint (ρ '' (Disk ×ˢ {if b then (1/2 : ℝ) else -(1/2)})) F) ∧
      (p '' (D ×ˢ Icc (0 : ℝ) 1)) ∩ F ⊆ ρ '' (Disk ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) ∧
      (ρ '' (Rim ×ˢ J)) ∩ F = (p '' (D ×ˢ Icc (0 : ℝ) 1)) ∩ S ∩ F := by
  classical
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  let p₀ : D × unitInterval → X := fun z => p (z.1,z.2)
  have hp₀ : Continuous p₀ := hp.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun z => ⟨z.1.property,z.2.property⟩)
  obtain ⟨δ,hδ,aqC,hinner,kO⟩ := qLX p₀ hp₀ hF
    (fun z hz => rP _ ⟨z.1.property,z.2.property⟩ (by
      rcases hz with hz | hz
      · exact Or.inl (congrArg Subtype.val hz)
      · exact Or.inr (congrArg Subtype.val hz)))
  let a := δ
  have ha : 0 < a := hδ
  have dTb : a < 1/2 := by dsimp [a]; linarith
  let w : ℝ := 1-2*a
  have hw : 0 < w := by dsimp [w]; linarith
  let time : ℝ → ℝ := fun t => a+w*t
  have htime : time '' Icc (0 : ℝ) 1 = Icc a (1-a) := by
    have hc : Continuous time := by dsimp [time]; fun_prop
    have hm : StrictMono time := by intro x y hxy; dsimp [time]; nlinarith [mul_pos hw (sub_pos.mpr hxy)]
    rw [hc.image_Icc_of_strictMono hm]
    congr 1 <;> dsimp [time,w] <;> ring
  let A : (E × ℝ) →ᴬ[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ (E × ℝ) a +
        w • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have a53 (z : E × ℝ) : A z = (z.1,time z.2) := rfl
  have bcg : MapsTo A (D ×ˢ Icc (0 : ℝ) 1) (D ×ˢ Ioo (0 : ℝ) 1) := by
    intro z hz
    refine ⟨hz.1,?_,?_⟩ <;> change _ < _ <;> dsimp [A,time,w] <;>
      nlinarith [hz.2.1,hz.2.2,mul_nonneg hw.le hz.2.1,mul_nonneg hw.le (sub_nonneg.mpr hz.2.2)]
  have kbU : MapsTo A (D ×ˢ Icc (0 : ℝ) 1) (D ×ˢ Icc (0 : ℝ) 1) :=
    fun z hz => ⟨(bcg hz).1,(bcg hz).2.1.le,(bcg hz).2.2.le⟩
  let p' := p ∘ A
  have hp' : e5 e p' (D ×ˢ Icc (0 : ℝ) 1) := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
      hD.prod (aa2 (by norm_num : (0 : ℝ) < 1))
    exact hKs ▸ hp.afH K hK
      ⟨K,hK,rfl,K.wY A⟩ (fun z hz => kbU (hKs.subset hz))
  have eZ8 : InjOn p' (D ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz v hv h
    have hh := hpi (kbU hz) (kbU hv) h
    rw [a53, a53] at hh
    have hf := congrArg Prod.fst hh
    apply Prod.ext
    · exact hf
    have ht := congrArg Prod.snd hh
    change a+w*z.2 = a+w*v.2 at ht
    exact mul_left_cancel₀ hw.ne' (add_left_cancel ht)
  have a3J (z) (hz : z ∈ D ×ˢ Icc (0 : ℝ) 1) : p' z ∈ S ↔ z.1 ∈ r :=
    kZ _ (bcg hz)
  have eOc (z) (hz : z ∈ D ×ˢ Icc (0 : ℝ) 1)
      (ht : z.2 = 0 ∨ z.2 = 1) : p' z ∉ F := by
    apply kO (⟨z.1,hz.1⟩,⟨time z.2,(kbU hz).2⟩)
    rcases ht with ht | ht
    · left; dsimp [time,a]; rw [ht]; ring
    · right; dsimp [time,w,a]; rw [ht]; ring
  have himage (B : Set E) : p' '' (B ×ˢ Icc (0 : ℝ) 1) = p '' (B ×ˢ Icc a (1-a)) := by
    have hAA : (A : E × ℝ → E × ℝ) = Prod.map id time := rfl
    rw [show p' = p ∘ A from rfl,image_comp,hAA,prodMap_image_prod,image_id,htime]
  obtain ⟨_,ρ,_,_,hρ,hρi,oL,ahi,iMb,_,_,_,_,adJ,lU⟩ :=
    aamu hD p' hp' eZ8 a3J hF eOc
  have q7 : (p '' (D ×ˢ Icc (0 : ℝ) 1)) ∩ F ⊆ p' '' (D ×ˢ Icc (0 : ℝ) 1) := by
    rintro x ⟨⟨z,hz,rfl⟩,hzF⟩
    rw [himage]
    have hh := hinner (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩) hzF
    exact ⟨z,⟨hz.1,hh.1.le,hh.2.le⟩,rfl⟩
  have czd : ρ '' (Disk ×ˢ I) ⊆ p '' (D ×ˢ Icc (0 : ℝ) 1) := by
    rw [oL,himage]
    exact image_mono (prod_mono subset_rfl (Icc_subset_Icc ha.le (by linarith)))
  have hall : (p '' (D ×ˢ Icc (0 : ℝ) 1)) ∩ F ⊆
      ρ '' (Disk ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) := fun x hx => lU ⟨q7 hx,hx.2⟩
  refine ⟨a,ρ,ha,dTb,hρ,hρi,oL.trans (himage D),ahi.trans (himage r),
    iMb,adJ,hall,?_⟩
  apply Subset.antisymm
  · rintro x ⟨⟨z,hz,rfl⟩,hzF⟩
    have hzI : z ∈ Disk ×ˢ I := ⟨sphere_subset_closedBall hz.1,by
      constructor <;> linarith [hz.2.1,hz.2.2]⟩
    exact ⟨⟨czd ⟨z,hzI,rfl⟩,(iMb z hzI).mpr hz.1⟩,hzF⟩
  · rintro x ⟨⟨hx,hxS⟩,hxF⟩
    obtain ⟨z,hz,rfl⟩ := hall ⟨hx,hxF⟩
    have hzI : z ∈ Disk ×ˢ I := ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
    exact ⟨⟨z,⟨(iMb z hzI).mp hxS,hz.2.1.le,hz.2.2.le⟩,rfl⟩,hxF⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ _root_.dO
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => (P2 × ℝ)
local notation "Square" => Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
local notation "Cube" => Set.prod Square (Icc (-1 : ℝ) 1)
theorem qSM :
    range dO.aU1 = {z : Ann | depth 8 (z : P2) = 0} := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    rw [mem_ofPred_eq, dO.gSM]
    exact bpu (by norm_num) (by norm_num) z
  · intro x hx
    obtain ⟨s, _, hv⟩ := a4R (L := 8) (d := 1)
      (by norm_num) (by norm_num) x
    refine ⟨(s : Circle), Subtype.ext ?_⟩
    rw [dO.gSM]
    simpa only [show depth 8 (x : P2) = 0 from hx] using hv.symm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry
namespace PoincareMT.aY.gSH
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set P2)
local notation "Cube" => (Square ×ˢ I : Set P3)
local notation "Half" => (Set.prod Square (Icc (0 : ℝ) 1) : Set P3)
local notation "Extended" => (Set.prod Square (Icc (-2 : ℝ) 2) : Set P3)
def aY9 (side : Bool) : P3 →ᴬ[ℝ] P3 :=
  (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap.prod
    (((if side then (1 : ℝ) else -1) •
      (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap) -
        ContinuousAffineMap.const ℝ P3 1)
def map {X : Type*} (p : P3 → X) (k : Bool → P3 → X) (z : P3) : X :=
  if z.2 < -1 then k false (aY9 false z)
  else if 1 < z.2 then k true (aY9 true z) else p z
theorem qVK {X : Type*} (p : P3 → X) (k : Bool → P3 → X) :
    EqOn (map p k) p Cube := by
  intro z hz
  simp only [map, if_neg (not_lt.mpr hz.2.1), if_neg (not_lt.mpr hz.2.2)]
private theorem kfG (a b : ℝ) (hab : a < b) :
    ∃ K : SimplicialComplex ℝ P3, K.faces.Finite ∧
      K.space = Square ×ˢ Icc a b := by
  obtain ⟨K, _, hK, hKs, _, _⟩ :=
    (((aa2 (show (-1 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))).prod
        (aa2 hab)).aN8
  exact ⟨K, hK, hKs⟩
theorem polyhedral {X α : Type*} [Qb X]
    {e : α → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (p : P3 → X) (k : Bool → P3 → X)
    (hp : e5 e p Cube)
    (hk : ∀ i, e5 e (k i) Half)
    (hzero : ∀ i, ∀ x ∈ Square, k i (x, 0) = p (x, if i then 1 else -1)) :
    e5 e (map p k) Extended := by
  obtain ⟨K, hK, hKs⟩ := kfG (-1) 1 (by norm_num)
  obtain ⟨L, hL, hLs⟩ := kfG (-2) (-1) (by norm_num)
  obtain ⟨U, hU, hUs⟩ := kfG 1 2 (by norm_num)
  have hc : e5 e (map p k) K.space := by
    rw [hKs]
    exact hp.congr (qVK p k).symm
  have hl : e5 e (map p k) L.space := by
    have hm : MapsTo (aY9 false) L.space Half := by
      intro z hz
      obtain ⟨hz, ht⟩ := hLs.subset hz
      exact ⟨hz, by change 0 ≤ -1 * z.2 - 1 ∧ -1 * z.2 - 1 ≤ 1; constructor <;> linarith [ht.1, ht.2]⟩
    apply ((hk false).afH L hL
      ((L.wY (aY9 false)).afb hL) hm).congr
    intro z hz
    obtain ⟨hz, ht⟩ := hLs.subset hz
    change k false (aY9 false z) = map p k z
    by_cases h : z.2 < -1
    · simp only [map, if_pos h]
    · have ht' : z.2 = -1 := le_antisymm ht.2 (le_of_not_gt h)
      have heq : aY9 false z = (z.1, 0) := by
        apply Prod.ext
        · rfl
        · change -1 * z.2 - 1 = 0
          rw [ht']; ring
      rw [heq, hzero false z.1 hz]
      simp only [Bool.false_eq_true, ↓reduceIte, map, if_neg h]
      rw [if_neg (by linarith : ¬1 < z.2)]
      exact congrArg p (Prod.ext rfl ht'.symm)
  have hu : e5 e (map p k) U.space := by
    have hm : MapsTo (aY9 true) U.space Half := by
      intro z hz
      obtain ⟨hz, ht⟩ := hUs.subset hz
      exact ⟨hz, by change 0 ≤ 1 * z.2 - 1 ∧ 1 * z.2 - 1 ≤ 1; constructor <;> linarith [ht.1, ht.2]⟩
    apply ((hk true).afH U hU
      ((U.wY (aY9 true)).afb hU) hm).congr
    intro z hz
    obtain ⟨hz, ht⟩ := hUs.subset hz
    change k true (aY9 true z) = map p k z
    have hn : ¬ z.2 < -1 := by linarith [ht.1]
    by_cases h : 1 < z.2
    · simp only [map, if_neg hn, if_pos h]
    · have ht' : z.2 = 1 := le_antisymm (le_of_not_gt h) ht.1
      have heq : aY9 true z = (z.1, 0) := by
        apply Prod.ext
        · rfl
        · change 1 * z.2 - 1 = 0
          rw [ht']; ring
      rw [heq, hzero true z.1 hz]
      simp only [map, if_neg hn, if_neg h, ↓reduceIte]
      exact congrArg p (Prod.ext rfl ht'.symm)
  obtain ⟨KL, hKL, qVL⟩ := K.a8k L hK hL
  have hcl : e5 e (map p k) KL.space := by
    rw [qVL]
    exact e5.cL6 he K L hK hL hc hl
  have h := e5.cL6 he KL U hKL hU hcl hu
  have heq : KL.space ∪ U.space = Extended := by
    rw [qVL, hKs, hLs, hUs]
    ext z
    constructor
    · rintro ((h | h) | h) <;> exact ⟨h.1, by constructor <;> linarith [h.2.1, h.2.2]⟩
    · intro hz
      by_cases hl : z.2 < -1
      · exact Or.inl (Or.inr ⟨hz.1, hz.2.1, hl.le⟩)
      · by_cases hr : 1 < z.2
        · exact Or.inr ⟨hz.1, hr.le, hz.2.2⟩
        · exact Or.inl (Or.inl ⟨hz.1, le_of_not_gt hl, le_of_not_gt hr⟩)
  rwa [heq] at h
theorem iPy {X : Type*} (p : P3 → X) (k : Bool → P3 → X)
    (z : P3) (hz : z ∈ Extended) :
    (z ∈ Cube ∧ map p k z = p z) ∨
      ∃ i, aY9 i z ∈ Half ∧
        0 < (aY9 i z).2 ∧ map p k z = k i (aY9 i z) := by
  by_cases hl : z.2 < -1
  · right
    refine ⟨false, ⟨hz.1, ?_⟩, ?_, by simp only [map, if_pos hl]⟩
    · change 0 ≤ -1 * z.2 - 1 ∧ -1 * z.2 - 1 ≤ 1
      constructor <;> linarith [hz.2.1]
    · change 0 < -1 * z.2 - 1
      linarith
  · by_cases hr : 1 < z.2
    · right
      refine ⟨true, ⟨hz.1, ?_⟩, ?_, by simp only [map, if_neg hl, if_pos hr]⟩
      · change 0 ≤ 1 * z.2 - 1 ∧ 1 * z.2 - 1 ≤ 1
        constructor <;> linarith [hz.2.2]
      · change 0 < 1 * z.2 - 1
        linarith
    · exact Or.inl ⟨⟨hz.1, le_of_not_gt hl, le_of_not_gt hr⟩,
        by simp only [map, if_neg hl, if_neg hr]⟩
theorem aaOy (i : Bool) : Function.Injective (aY9 i) := by
  intro z w h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  change z.1 = w.1 at hfst
  apply Prod.ext hfst
  cases i
  · change -1 * z.2 - 1 = -1 * w.2 - 1 at hsnd
    linarith
  · change 1 * z.2 - 1 = 1 * w.2 - 1 at hsnd
    linarith
theorem injective {X : Type*} {D : Set X} (p : P3 → X) (k : Bool → P3 → X)
    (hp : InjOn p Cube) (hpD : MapsTo p Cube D)
    (hk : ∀ i, InjOn (k i) Half)
    (hout : ∀ i, ∀ z ∈ Half, 0 < z.2 → k i z ∉ D)
    (hdis : Disjoint (k false '' Half) (k true '' Half)) :
    InjOn (map p k) Extended := by
  intro z hz w hw heq
  rcases iPy p k z hz with ⟨hzC, hzv⟩ | ⟨i, hzi, hzt, hzv⟩
  · rcases iPy p k w hw with ⟨hwC, hwv⟩ | ⟨i, hwi, hwt, hwv⟩
    · exact hp hzC hwC (hzv.symm.trans (heq.trans hwv))
    · exact False.elim (hout i _ hwi hwt (by rw [← hwv, ← heq, hzv]; exact hpD hzC))
  · rcases iPy p k w hw with ⟨hwC, hwv⟩ | ⟨j, hwj, hwt, hwv⟩
    · exact False.elim (hout i _ hzi hzt (by rw [← hzv, heq, hwv]; exact hpD hwC))
    · have he : k i (aY9 i z) = k j (aY9 j w) :=
        hzv.symm.trans (heq.trans hwv)
      by_cases hij : i = j
      · subst j
        exact aaOy i (hk i hzi hwj he)
      · have qVM : k i (aY9 i z) ∈ k i '' Half :=
          ⟨_, hzi, rfl⟩
        have qVN : k i (aY9 i z) ∈ k j '' Half :=
          ⟨_, hwj, he.symm⟩
        cases i <;> cases j
        · exact False.elim (hij rfl)
        · exact False.elim (Set.disjoint_left.mp hdis qVM qVN)
        · exact False.elim (Set.disjoint_left.mp hdis qVN qVM)
        · exact False.elim (hij rfl)
theorem inside {X : Type*} {R : Set X} (p : P3 → X) (k : Bool → P3 → X)
    (hp : MapsTo p Cube R) (hk : ∀ i, MapsTo (k i) Half R) :
    MapsTo (map p k) Extended R := by
  intro z hz
  rcases iPy p k z hz with ⟨hzC, hval⟩ | ⟨i, hzi, _, hval⟩
  · rw [hval]
    exact hp hzC
  · rw [hval]
    exact hk i hzi
theorem proper {X : Type*} [Qb X] {R : Set X}
    (p : P3 → X) (k : Bool → P3 → X)
    (hp : ∀ z ∈ Cube, p z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1)
    (hk : ∀ i, ∀ z ∈ Half, k i z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1) :
    ∀ z ∈ Extended, map p k z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1 := by
  intro z hz
  rcases iPy p k z hz with ⟨hzC, hval⟩ | ⟨i, hzi, _, hval⟩
  · rw [hval]
    exact hp z hzC
  · rw [hval]
    exact hk i _ hzi
private def dtN : P2 ≃L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
private theorem mLt {x : P2} (hx : x ∈ Square) :
    dtN x ∈ closedBall (0 : Fin 2 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  · exact abs_le.mpr hx.1
  · exact abs_le.mpr hx.2
private theorem aaOz {x : P2} (hx : x ∈ Square) :
    dtN x ∈ sphere (0 : Fin 2 → ℝ) 1 ↔ |x.1| = 1 ∨ |x.2| = 1 := by
  have hn : ‖dtN x‖ ≤ 1 := mem_closedBall_zero_iff.mp (mLt hx)
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    by_contra! he
    have hlt : ‖dtN x‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (by
      intro i
      fin_cases i
      · exact lt_of_le_of_ne (abs_le.mpr hx.1) he.1
      · exact lt_of_le_of_ne (abs_le.mpr hx.2) he.2)
    linarith
  · rintro (h | h)
    · exact le_antisymm hn (by
        have hh := norm_le_pi_norm (dtN x) 0
        change |x.1| ≤ ‖dtN x‖ at hh
        simpa only [h] using hh)
    · exact le_antisymm hn (by
        have hh := norm_le_pi_norm (dtN x) 1
        change |x.2| ≤ ‖dtN x‖ at hh
        simpa only [h] using hh)
theorem exists_extension {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {R D : Set X}
    (hR : Qd R) (he : j3 e R) (hDR : D ⊆ R)
    (p : P3 → X) (hp : e5 e p Cube) (hpi : InjOn p Cube)
    (aSN : p '' Cube = D)
    (kZ : ∀ z ∈ Cube, p z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1) :
    ∃ q : P3 → X, e5 e q Extended ∧
      InjOn q Extended ∧ EqOn q p Cube ∧ MapsTo q Extended R ∧
      ∀ z ∈ Extended, q z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1 := by
  obtain ⟨P, δ, positive, hdis, hδ⟩ :=
    aaOA hR he hDR p hp hpi aSN kZ
  let c : Bool → ℝ := fun i => if positive i then -(δ i) / 2 else δ i / 2
  have hc0 (i : Bool) : c i ≠ 0 := by
    have := (hδ i).1
    dsimp [c]
    split_ifs <;> linarith
  have hcb (i : Bool) : |c i| ≤ 1 := by
    have := (hδ i).1
    have := (hδ i).2.1
    dsimp [c]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  let a (i : Bool) : P3 →ᴬ[ℝ] ((Fin 2 → ℝ) × ℝ) :=
    (dtN.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap.prod
      (c i • (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap)
  have ha (i : Bool) : MapsTo (a i) Half (closedBall (0 : Fin 2 → ℝ) 1 ×ˢ I) := by
    intro z hz
    refine ⟨mLt hz.1, ?_⟩
    change -1 ≤ c i * z.2 ∧ c i * z.2 ≤ 1
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hz.2.1]
    exact (mul_le_mul_of_nonneg_left hz.2.2 (abs_nonneg _)).trans (by simpa using hcb i)
  have hai (i : Bool) : Function.Injective (a i) := by
    intro z w h
    have hf := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    change dtN z.1 = dtN w.1 at hf
    change c i * z.2 = c i * w.2 at ht
    exact Prod.ext (dtN.injective hf) (mul_left_cancel₀ (hc0 i) ht)
  let k : Bool → P3 → X := fun i => (P i).map ∘ a i
  have bhZ (i : Bool) : e5 e (k i) Half := by
    obtain ⟨K, hK, hKs⟩ := kfG 0 1 (by norm_num)
    change K.space = Half at hKs
    rw [← hKs]
    exact (P i).polyhedral.afH K hK
      ((K.wY (a i)).afb hK)
      (fun z hz => ha i (hKs.subset hz))
  have hki (i : Bool) : InjOn (k i) Half := (P i).injective.comp (hai i).injOn (ha i)
  have hkR (i : Bool) : MapsTo (k i) Half R := (P i).inside.comp (ha i)
  have hk0 (i : Bool) (x : P2) (hx : x ∈ Square) :
      k i (x, 0) = p (x, if i then 1 else -1) := by
    have hav : a i (x, 0) = (dtN x, 0) := by
      apply Prod.ext
      · rfl
      · exact mul_zero _
    change (P i).map (a i (x, 0)) = _
    rw [hav, (P i).central _ (mLt hx)]
    rfl
  have fub (i : Bool) (z : P3) (hz : z ∈ Half) (ht : 0 < z.2) : k i z ∉ D := by
    apply (hδ i).2.2 ⟨dtN z.1, (ha i hz).1⟩ ⟨c i * z.2, (ha i hz).2⟩
    have hδp := (hδ i).1
    have hδb := (hδ i).2.1
    dsimp only
    cases hpos : positive i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change 0 < c i * z.2 ∧ c i * z.2 ≤ δ i
      dsimp [c]
      rw [hpos]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · exact mul_pos (by linarith) ht
      · nlinarith [hz.2.2]
    · simp only [↓reduceIte]
      change -(δ i) ≤ c i * z.2 ∧ c i * z.2 < 0
      dsimp [c]
      rw [hpos]
      simp only [↓reduceIte]
      constructor
      · nlinarith [hz.2.2]
      · exact mul_neg_of_neg_of_pos (by linarith) ht
  have hkdis : Disjoint (k false '' Half) (k true '' Half) :=
    hdis.mono (by rintro _ ⟨z, hz, heq⟩; exact ⟨a false z, ha false hz, heq⟩)
      (by rintro _ ⟨z, hz, heq⟩; exact ⟨a true z, ha true hz, heq⟩)
  have aRx (i : Bool) (z : P3) (hz : z ∈ Half) :
      k i z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1 :=
    ((P i).proper (a i z) (ha i hz)).trans (aaOz hz.1)
  refine ⟨map p k, polyhedral he.compatible p k hp bhZ hk0,
    injective p k hpi (fun z hz => aSN.subset ⟨z, hz, rfl⟩) hki fub hkdis,
    qVK p k,
    inside p k (fun z hz => hDR (aSN.subset ⟨z, hz, rfl⟩)) hkR,
    proper p k kZ aRx⟩
end PoincareMT.aY.gSH
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1:ℝ) 1
local notation "B2" => closedBall (0:P2) 1
local notation "S2" => sphere (0:P2) 1
local notation "Cube" => ((I ×ˢ I) ×ˢ I : Set (P2 × ℝ))
private theorem mLm (x : P2) :
    x ∈ B2 ↔ x.1 ∈ I ∧ x.2 ∈ I := by
  simp only [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
    abs_le,mem_Icc]
private def iPu : (I × B2) ≃ₜ Cube where
  toFun z := ⟨((z.2:P2),(z.1:ℝ)),(mLm _).mp z.2.property,z.1.property⟩
  invFun z := (⟨z.val.2,z.property.2⟩,⟨z.val.1,(mLm _).mpr z.property.1⟩)
  left_inv z := by rfl
  right_inv z := by rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem aiV.qVB
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qe L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ∃ P : (I × B2) ≃ₜ D,
      (∀ i : Bool, ∀ z : I × B2,
        (P z : lY ι κ L) ∈ awr ι κ L ''
          ({fun _ : ι => if i then (1:ℝ) else -1} ×ˢ closedBall (0:κ→ℝ) (3/2)) ↔
          (z.1:ℝ) = if i then 1 else -1) ∧
      ∀ z : I × B2, (P z : lY ι κ L) ∈
        frontier D \ (aCn ι κ L (3/2) \
          awr ι κ L ''
            (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2))) ↔ ‖(z.2:P2)‖ = 1 := by
  obtain ⟨p,G,hp,hval,hpi,himage,cW,hbound,c4O,rP,ayS⟩ :=
    b.mLl he hdim hi
  let P := iPu.trans G
  refine ⟨P,?_,?_⟩
  · intro i z
    change (G (iPu z) : lY ι κ L) ∈ _ ↔ _
    rw [←hval]
    exact rP i _ (iPu z).property
  · intro z
    change (G (iPu z) : lY ι κ L) ∈ _ ↔ _
    rw [←hval,ayS _ (iPu z).property]
    change |(z.2:P2).1| = 1 ∨ |(z.2:P2).2| = 1 ↔ ‖(z.2:P2)‖ = 1
    have hz := (mLm _).mp z.2.property
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [max_eq_iff]
    constructor
    · rintro (h|h)
      · exact Or.inl ⟨h,by rw [h]; exact abs_le.mpr hz.2⟩
      · exact Or.inr ⟨h,by rw [h]; exact abs_le.mpr hz.1⟩
    · rintro (h|h)
      · exact Or.inl h.1
      · exact Or.inr h.1
theorem aiV.aaNe
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qe L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ∃ (P : (I × B2) ≃ₜ D) (lift : C(D,(ι→ℝ) × (κ→ℝ)))
      (angular : S2 ≃ₜ sphere (0:κ→ℝ) 1),
      (∀ i : Bool, ∀ z : I × B2,
        (P z : lY ι κ L) ∈ awr ι κ L ''
          ({fun _ : ι => if i then (1:ℝ) else -1} ×ˢ closedBall (0:κ→ℝ) (3/2)) ↔
          (z.1:ℝ) = if i then 1 else -1) ∧
      (∀ z : I × B2, (P z : lY ι κ L) ∈
        frontier D \ (aCn ι κ L (3/2) \
          awr ι κ L ''
            (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2))) ↔ ‖(z.2:P2)‖ = 1) ∧
      Function.Injective lift ∧
      (∀ x : D, awr ι κ L (lift x) = x) ∧
      (∀ (x:D) z, z ∈ closedBall (0:ι→ℝ) 1 ×ˢ closedBall (0:κ→ℝ) 1 →
        awr ι κ L z = x → lift x = z) ∧
      ∀ u : S2,
        (angular u : κ→ℝ) = (2/3:ℝ) •
          (lift (P (⟨-1,by norm_num⟩,⟨u,sphere_subset_closedBall u.property⟩))).2 := by
  classical
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P,rP,ayS⟩ := b.qVB he hdim hi
  obtain ⟨lift,hli,adi,f7u,dYn,_⟩ :=
    b.qVE (by omega)
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have hneg : (fun _:ι => (-1:ℝ)) ∈ sphere (0:ι→ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm,pi_norm_const,Real.norm_eq_abs]
    norm_num
  let endpoint : S2 → I × B2 := fun u =>
    (⟨-1,by norm_num⟩,⟨u,sphere_subset_closedBall u.property⟩)
  have ao4 (u:S2) :
      (lift (P (endpoint u))).1 = (fun _:ι => (-1:ℝ)) ∧
      ‖(lift (P (endpoint u))).2‖ = (3/2:ℝ) := by
    have c4O := (rP false (endpoint u)).mpr (by rfl)
    obtain ⟨z,hz,hzx⟩ := c4O
    have hz0 : z.1 = (fun _:ι => (-1:ℝ)) := mem_singleton_iff.mp hz.1
    have hz1 : z.1 ∈ sphere (0:ι→ℝ) 1 := hz0.symm ▸ hneg
    have hfix := dYn (P (endpoint u)) z ⟨hz1,hz.2⟩ hzx
    have mLn : (P (endpoint u) : lY ι κ L) ∈
        aCn ι κ L (3/2) := ⟨z,⟨hz1,hz.2⟩,hzx⟩
    have gSN := (ayS (endpoint u)).mpr (mem_sphere_zero_iff_norm.mp u.property)
    have iPv : (P (endpoint u) : lY ι κ L) ∈
        awr ι κ L ''
          (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2)) := by
      by_contra hn
      exact gSN.2 ⟨mLn,hn⟩
    obtain ⟨w,hw,hwx⟩ := iPv
    have mxJ := dYn (P (endpoint u)) w
      ⟨hw.1,sphere_subset_closedBall hw.2⟩ hwx
    exact ⟨(congrArg Prod.fst hfix).trans hz0,
      (congrArg (fun z => ‖z.2‖) mxJ).trans (mem_sphere_zero_iff_norm.mp hw.2)⟩
  let a : S2 → sphere (0:κ→ℝ) 1 := fun u =>
    ⟨(2/3:ℝ) • (lift (P (endpoint u))).2,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,(ao4 u).2]
      norm_num)⟩
  have ha : Continuous a := by dsimp [a,endpoint]; fun_prop
  have hai : Function.Injective a := by
    intro u v huv
    have kJ : (lift (P (endpoint u))).2 = (lift (P (endpoint v))).2 := by
      have h := congrArg (fun x : sphere (0:κ→ℝ) 1 => (3/2:ℝ) • (x:κ→ℝ)) huv
      simpa [a,smul_smul] using h
    have fO := (ao4 u).1.trans (ao4 v).1.symm
    have hprod := P.injective (hli (Prod.ext fO kJ))
    exact Subtype.ext (congrArg (fun z : I × B2 => (z.2:P2)) hprod)
  have has : Function.Surjective a := by
    intro v
    let z : (ι→ℝ) × (κ→ℝ) := ((fun _ => -1),(3/2:ℝ) • (v:κ→ℝ))
    have hz1 : z.1 ∈ sphere (0:ι→ℝ) 1 := hneg
    have hz2 : z.2 ∈ sphere (0:κ→ℝ) (3/2) := mem_sphere_zero_iff_norm.mpr (by
      dsimp [z]
      rw [norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property]
      norm_num)
    have iPw : awr ι κ L z ∈
        D ∩ frontier (p7 ι κ L) :=
      hmark.symm.subset ⟨z,⟨hz1,sphere_subset_closedBall hz2⟩,rfl⟩
    let x : D := ⟨awr ι κ L z,iPw.1⟩
    have aaOd : (x : lY ι κ L) ∈ frontier D :=
      ((b.ball.ftK b.a0c).symm.subset iPw).1
    have gSN : (x : lY ι κ L) ∈
        frontier D \ (aCn ι κ L (3/2) \
          awr ι κ L ''
            (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2))) :=
      ⟨aaOd,fun h => h.2 ⟨z,⟨hz1,hz2⟩,rfl⟩⟩
    have hxP : (P (P.symm x) : lY ι κ L) = x :=
      congrArg Subtype.val (P.apply_symm_apply x)
    have hs : ((P.symm x).1:ℝ) = -1 := (rP false _).mp (by
      rw [hxP]
      exact ⟨z,⟨rfl,sphere_subset_closedBall hz2⟩,rfl⟩)
    have hr : ‖((P.symm x).2:P2)‖ = 1 := (ayS _).mp (hxP.symm ▸ gSN)
    let u : S2 := ⟨(P.symm x).2,mem_sphere_zero_iff_norm.mpr hr⟩
    have aaOe : endpoint u = P.symm x := Prod.ext (Subtype.ext hs.symm) rfl
    refine ⟨u,Subtype.ext ?_⟩
    change (2/3:ℝ) • (lift (P (endpoint u))).2 = (v:κ→ℝ)
    rw [aaOe,P.apply_symm_apply,dYn x z ⟨hz1,sphere_subset_closedBall hz2⟩ rfl]
    dsimp [z]
    simp [smul_smul]
  let : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:P2) 1)
  let angular : S2 ≃ₜ sphere (0:κ→ℝ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective a ⟨hai,has⟩) ha
  exact ⟨P,lift,angular,rP,ayS,hli,adi,f7u,fun _ => rfl⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cube" => ((I ×ˢ I) ×ˢ I : Set P3)
theorem aiV.iOz
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qe L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    closure (p7 ι κ L \ D) ∩ D =
      frontier D \ (aCn ι κ L (3 / 2) \
        awr ι κ L ''
          (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))) := by
  classical
  let R := p7 ι κ L
  let T := frontier D \ (aCn ι κ L (3 / 2) \
    awr ι κ L ''
      (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)))
  obtain ⟨p,G,hp,hval,hpi,himage,cW,rP,aph,q7,ayS⟩ :=
    b.mLl he hdim hi
  have hmark : D ∩ frontier R = aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have bL2 : T = p '' {z : P3 | z ∈ Cube ∧ (|z.1.1| = 1 ∨ |z.1.2| = 1)} := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := himage.symm.subset (b.ball.isCompact.isClosed.frontier_subset hx.1)
      exact ⟨z,⟨hz,(ayS z hz).mp hx⟩,rfl⟩
    · rintro _ ⟨z,⟨hz,hzl⟩,rfl⟩
      exact (ayS z hz).mpr hzl
  have hTc : IsClosed T := by
    rw [bL2]
    apply IsCompact.isClosed
    apply IsCompact.image_of_continuousOn _ (hp.continuousOn.mono (fun _ hz => hz.1))
    have bav : Qd Cube := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    exact bav.inter_right ((isClosed_eq
      (continuous_fst.fst.abs) continuous_const).union
        (isClosed_eq (continuous_fst.snd.abs) continuous_const))
  have hsub : frontier D ∩ interior R ⊆ T := by
    intro x hx
    refine ⟨hx.1,?_⟩
    intro h
    exact (hmark.symm.subset h.1).2.2 hx.2
  have hEq : T = closure (frontier D ∩ interior R) := by
    apply Subset.antisymm _ (closure_minimal hsub hTc)
    intro x hx
    obtain ⟨z,⟨hz,hzl⟩,rfl⟩ := bL2.subset hx
    let v : ℝ → P3 := fun t => (z.1,t * z.2)
    have hv : Continuous v := continuous_const.prodMk (continuous_id.mul_const _)
    have qVC : MapsTo v (Icc (0 : ℝ) 1) Cube := by
      intro t ht
      refine ⟨hz.1,?_⟩
      change -1 ≤ t * z.2 ∧ t * z.2 ≤ 1
      constructor <;> nlinarith [hz.2.1,hz.2.2,ht.1,ht.2]
    have hc : ContinuousOn (p ∘ v) (Icc (0 : ℝ) 1) :=
      hp.continuousOn.comp hv.continuousOn qVC
    have hm : MapsTo (p ∘ v) (Ioo (0 : ℝ) 1) (frontier D ∩ interior R) := by
      intro t ht
      have hzv := qVC ⟨ht.1.le,ht.2.le⟩
      have htT : p (v t) ∈ T := (ayS _ hzv).mpr hzl
      refine ⟨htT.1,(mem_interior_iff_notMem_frontier
        (b.a0c (himage.subset ⟨v t,hzv,rfl⟩))).mpr ?_⟩
      intro hfR
      have hh := (rP _ hzv).mp hfR
      have habs : |t * z.2| < 1 := abs_lt.mpr (by
        constructor <;> nlinarith [hz.2.1,hz.2.2,ht.1,ht.2])
      exact (ne_of_lt habs) hh
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      norm_num
    have hh := ((hc.continuousWithinAt (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)).mono
      Ioo_subset_Icc_self).mem_closure h1 hm
    simpa only [Function.comp_apply,v,one_mul,Prod.mk.eta] using hh
  exact (he.e1l b.ball.isCompact.isClosed b.a0c
    b.ball.aJn).trans hEq.symm
theorem aiV.bQQ
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let R := p7 ι κ L
    let E := closure (R \ D)
    let T := frontier D \ (aCn ι κ L (3 / 2) \
      awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)))
    IsCompact E ∧ E ⊆ R ∧ E ∪ D = R ∧ E ∩ D = T ∧
      interior E = interior R \ D ∧ closure (interior E) = E ∧
      frontier E = T ∪ (E ∩ frontier R) := by
  dsimp only
  let R := p7 ι κ L
  let E := closure (R \ D)
  have hER : E ⊆ R := closure_minimal sdiff_subset he.closed
  have hD := b.ball.isCompact.isClosed
  have hEq := he.kfB hD
  have hout : E ⊆ (interior D)ᶜ := closure_minimal
    (fun _ hx hy => hx.2 (interior_subset hy)) isOpen_interior.isClosed_compl
  have kfC : interior E ⊆ Dᶜ := by
    have h := interior_mono hout
    rwa [interior_compl,b.ball.aJn] at h
  have hiE : interior E = interior R \ D := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨interior_mono hER hx,kfC hx⟩
    · apply (isOpen_interior.sdiff hD).subset_interior_iff.mpr
      exact fun _ hx => subset_closure ⟨interior_subset hx.1,hx.2⟩
  have hreg : closure (interior E) = E := by rw [hiE]; exact hEq.symm
  have kS := b.iOz he hdim hi
  refine ⟨(bDR ι κ L).of_isClosed_subset isClosed_closure hER,
    hER,?_,kS,hiE,hreg,?_⟩
  · apply Subset.antisymm (union_subset hER b.a0c)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inr hxD
    · exact Or.inl (subset_closure ⟨hx,hxD⟩)
  · rw [←kS]
    apply Subset.antisymm
    · intro x hx
      have hxE : x ∈ E := isClosed_closure.frontier_subset hx
      by_cases hxD : x ∈ D
      · exact Or.inl ⟨hxE,hxD⟩
      · exact Or.inr ⟨hxE,⟨subset_closure (hER hxE),fun hiR =>
          hx.2 (hiE.symm ▸ ⟨hiR,hxD⟩)⟩⟩
    · rintro x (hx | hx)
      · exact ⟨subset_closure hx.1,fun h => kfC h hx.2⟩
      · exact ⟨subset_closure hx.1,fun h => hx.2.2 (interior_mono hER h)⟩
theorem aiV.mKj
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qe L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    IsConnected (closure (p7 ι κ L \ D)) := by
  classical
  let R := p7 ι κ L
  let E := closure (R \ D)
  obtain ⟨hEc,hER,hunion,kS,_,_,_⟩ := b.bQQ he hdim hi
  obtain ⟨p,G,hp,hval,hpi,himage,cW,rP,aph,q7,ayS⟩ :=
    b.mLl he hdim hi
  have gML (z : P3) (hz : z ∈ sphere (0 : P2) 1 ×ˢ I) : z ∈ Cube := by
    have hh := sphere_subset_closedBall hz.1
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_le,abs_le] at hh
    exact ⟨hh,hz.2⟩
  have hs : E ∩ D = p '' (sphere (0 : P2) 1 ×ˢ I) := by
    rw [kS]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := himage.symm.subset (b.ball.isCompact.isClosed.frontier_subset hx.1)
      refine ⟨z,⟨?_,hz.2⟩,rfl⟩
      rw [mem_sphere_zero_iff_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      have aaOb : |z.1.1| ≤ 1 := abs_le.mpr hz.1.1
      have aaOc : |z.1.2| ≤ 1 := abs_le.mpr hz.1.2
      rcases (ayS _ hz).mp hx with h | h
      · rw [h,max_eq_left aaOc]
      · rw [h,max_eq_right aaOb]
    · rintro _ ⟨z,hz,rfl⟩
      apply (ayS _ (gML z hz)).mpr
      have hh := hz.1
      rw [mem_sphere_zero_iff_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hh
      rcases le_total |z.1.1| |z.1.2| with h | h
      · exact Or.inr (by simpa only [max_eq_right h] using hh)
      · exact Or.inl (by simpa only [max_eq_left h] using hh)
  have hED : IsConnected (E ∩ D) := by
    rw [hs]
    exact ((isConnected_sphere (by simp; norm_num) (0 : P2) zero_le_one).prod
      (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))).image p
        (hp.continuousOn.mono (fun z hz => gML z hz))
  let : ConnectedSpace ((κ → ℝ) ⧸ L.toAddSubgroup) :=
    QuotientAddGroup.mk_surjective.connectedSpace QuotientAddGroup.continuous_mk
  have hR : IsConnected R :=
    ((convex_closedBall (0 : ι → ℝ) 1).isConnected
      ⟨0,mem_closedBall_self zero_le_one⟩).prod isConnected_univ
  obtain ⟨x,hxE,hxD⟩ := hED.nonempty
  have hcomp : E = connectedComponentIn E x := by
    apply Subset.antisymm _ (connectedComponentIn_subset _ _)
    intro y hy
    apply (Topology.qVD hEc.isClosed
      b.ball.isCompact.isClosed (b.ball.aJn ▸ b.ball.cDZ.closure)
      hED hxE hy).mp
    rw [hunion,hR.isPreconnected.connectedComponentIn (hER hxE)]
    exact hER hy
  change IsConnected E
  rw [hcomp]
  exact ⟨⟨x,mem_connectedComponentIn hxE⟩,isPreconnected_connectedComponentIn⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Square" => Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
local notation "Cube" => Set.prod Square (Icc (-1 : ℝ) 1)
local notation "OpenCube" => Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1)
theorem qRO
    {X : Type*} [Qb X] (S : Set X) (p : P3 → X)
    (Q : Qa X V3) (H : V3 ≃ᴬ[ℝ] P3)
    (J : Set V3) (hJQ : J ⊆ Q.target)
    (hQT : Q.target = H ⁻¹' OpenCube)
    (ae5 : ∀ y, Q.symm y = p (H y)) (t : ℝ)
    (w7 : ∀ z ∈ Square ×ˢ {t}, p z ∈ S → H.symm z ∈ J) :
    S ∩ p '' (Square ×ˢ {t}) =
      Q.symm '' ((Q '' (S ∩ Q.source) ∩ J) ∩ {x | (H x).2 = t}) := by
  apply Subset.antisymm
  · rintro _ ⟨hzS,z,hz,rfl⟩
    have hzJ := w7 z hz hzS
    have hzQ := hJQ hzJ
    have hv : Q.symm (H.symm z) = p z := by
      rw [ae5,H.apply_symm_apply]
    refine ⟨H.symm z,⟨⟨⟨Q.symm (H.symm z),
      ⟨hv.symm ▸ hzS,Q.map_target hzQ⟩,Q.right_inv hzQ⟩,hzJ⟩,?_⟩,hv⟩
    change (H (H.symm z)).2 = t
    simpa only [H.apply_symm_apply,mem_singleton_iff] using hz.2
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyx⟩ := hx.1.1
    have hxS : Q.symm x ∈ S := by
      rw [← hyx,Q.left_inv hy.2]
      exact hy.1
    have xQ := hQT.subset (hJQ hx.1.2)
    refine ⟨hxS,⟨H x,⟨?_,hx.2⟩,(ae5 x).symm⟩⟩
    exact ⟨⟨xQ.1.1.1.le,xQ.1.1.2.le⟩,⟨xQ.1.2.1.le,xQ.1.2.2.le⟩⟩
theorem aaBZ
    {X : Type*} [Qb X] (S : Set X) (p : P3 → X)
    (Q : Qa X V3) (H : V3 ≃ᴬ[ℝ] P3)
    (J : Set V3) (hJQ : J ⊆ Q.target)
    (hQT : Q.target = H ⁻¹' OpenCube)
    (ae5 : ∀ y, Q.symm y = p (H y)) (t : ℝ)
    (w7 : ∀ z ∈ Square ×ˢ {t}, p z ∈ S → H.symm z ∈ J)
    (hempty : (Q '' (S ∩ Q.source) ∩ J) ∩ {x | (H x).2 = t} = ∅) :
    Disjoint S (p '' (Square ×ˢ {t})) := by
  rw [disjoint_iff_inter_eq_empty,
    qRO S p Q H J hJQ hQT ae5 t w7,
    hempty,image_empty]
theorem aaBY
    {X : Type*} [Qb X] {S T : Set X} (p : P3 → X)
    (hp : InjOn p Cube) (Q : Qa X V3)
    (H : V3 ≃ᴬ[ℝ] P3) {J : Set V3} (hJQ : J ⊆ Q.target)
    (hQT : Q.target = H ⁻¹' OpenCube)
    (ae5 : ∀ y, Q.symm y = p (H y))
    (K : Set P3) (hK : K ⊆ Cube)
    (w7 : ∀ z ∈ K, p z ∈ S → H.symm z ∈ J)
    (hTS : T ⊆ S ∪ Q.symm '' J) :
    ∀ z ∈ K, p z ∈ T → H.symm z ∈ J := by
  intro z hz hzT
  rcases hTS hzT with hzS | hzJ
  · exact w7 z hz hzS
  · obtain ⟨y,hy,hyz⟩ := hzJ
    have hyO := hQT.subset (hJQ hy)
    have mIJ : H y ∈ Cube :=
      ⟨⟨⟨hyO.1.1.1.le,hyO.1.1.2.le⟩,⟨hyO.1.2.1.le,hyO.1.2.2.le⟩⟩,
        ⟨hyO.2.1.le,hyO.2.2.le⟩⟩
    have heq : H y = z := hp mIJ (hK hz) ((ae5 y).symm.trans hyz)
    rw [← heq,H.symm_apply_apply]
    exact hy
theorem aiV.aaBW
    {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Finite β]
    {L : Submodule ℤ (κ → ℝ)} [Qe L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 2)
    (S : β → Set (lY ι κ L)) (s : ∀ j, oG e (S j))
    (hdis : Pairwise fun j k => Disjoint (S j) (S k))
    (hSR : ∀ j, S j ⊆ interior (p7 ι κ L)) :
    ∃ (p : P3 → lY ι κ L)
      (Q : Qa (lY ι κ L) V3)
      (J : SimplicialComplex ℝ V3) (t : ℝ),
      t ∈ Ioo (-(1/2 : ℝ)) (1/2) ∧
      e5 e p Cube ∧ InjOn p Cube ∧ p '' Cube = D ∧
      Q.source = interior D ∧ Q.target = bbq ⁻¹' OpenCube ∧
      (∀ y, Q.symm y = p (bbq y)) ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      J.faces.Finite ∧ J.space ⊆ Q.target ∧ Convex ℝ J.space ∧
      MapsTo Q.symm J.space (interior (p7 ι κ L)) ∧
      (∀ z ∈ Cube, z.2 ∈ Ioo (-(1/2 : ℝ)) (1/2) → p z ∈ ⋃ j, S j →
        bbq.symm z ∈ interior J.space) ∧
      (∀ z ∈ Cube, (|z.1.1| = 1 ∨ |z.1.2| = 1) →
        p z ∈ frontier (p7 ι κ L)) ∧
      MapsTo p OpenCube (interior (p7 ι κ L)) ∧
      asa
        ((Q '' ((⋃ j, S j) ∩ Q.source) ∩ J.space) ∩ {x | (bbq x).2 = t}) ∧
      ((Q '' ((⋃ j, S j) ∩ Q.source) ∩ J.space) ∩
        {x | (bbq x).2 = t}) ⊆ interior J.space ∧
      (∀ w ∈ (Q '' ((⋃ j, S j) ∩ Q.source) ∩ J.space) ∩
        {x | (bbq x).2 = t},
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : Qa V3 P3,
            w ∈ B.source ∧ B.source ⊆ O ∩ interior J.space ∧ B w = 0 ∧
            k7 B B.source ∧ k7 B.symm B.target ∧
            (∀ x ∈ B.source, Q.symm x ∈ ⋃ j, S j ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source, (bbq x).2 - t = (B x).1.1) ∧
      ((⋃ j, S j) ∩ p '' (Square ×ˢ {t}) = Q.symm ''
        ((Q '' ((⋃ j, S j) ∩ Q.source) ∩ J.space) ∩ {x | (bbq x).2 = t})) ∧
      (∀ z ∈ Cube, p z ∈ frontier (p7 ι κ L) ↔
        |z.1.1| = 1 ∨ |z.1.2| = 1) := by
  have aNE : IsClosed (⋃ j, S j) :=
    isClosed_iUnion_of_finite fun j => (s j).isCompact.isClosed
  have hSU : (⋃ j, S j) ⊆ interior (p7 ι κ L) := iUnion_subset hSR
  obtain ⟨p,Q,J,hp,hpi,hpD,hQs,hQt,bs3,hQ,hJ,hJQ,bze,hJR,sW,hall,ayS,hinner,kZ⟩ :=
    b.aaB2 he hdim hi aNE hSU
  let A : V3 →ᵃ[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp
      bbq.toContinuousAffineMap).toAffineMap
  obtain ⟨t,ht,_,hpres,mD⟩ :=
    aaBM S s hdis Q hQ J hJ hJQ A
      (show -(1/2 : ℝ) < 1/2 by norm_num) sW
  refine ⟨p,Q,J,t,ht,hp,hpi,hpD,hQs,hQt,bs3,hQ,hJ,hJQ,bze,hJR,hall,ayS,hinner,
    hpres,fun x hx => sW x hx.1 (hx.2 ▸ ht),mD,?_,kZ⟩
  apply qRO _ p Q bbq J.space hJQ hQt bs3 t
  intro z hz hzS
  have hzt : z.2 = t := hz.2
  apply interior_subset (hall z ⟨hz.1,?_⟩ (hzt ▸ ht) hzS)
  constructor <;> linarith [ht.1,ht.2]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Cube" => closedBall (0 : V3) 1
local notation "Sphere" => sphere (0 : V3) 1
theorem qWw
    {E : Type*} [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {B r d q : Set E} (hB : c8 V3 B r)
    (hd : c8 (ℝ × ℝ) d q) (hdB : d ⊆ B) (hdr : d ∩ r = q) :
    ∃ C : Bool → Set E,
      (∀ b, c8 V3 (C b) ((C b ∩ r) ∪ d)) ∧
      C false ∪ C true = B ∧ C false ∩ C true = d := by
  classical
  obtain ⟨D,hD,hDq⟩ := hd.aXz (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hd2 : c8 V2 d q :=
    ⟨hd.1,Disk,isCompact_closedBall _ _,convex_closedBall _ _,
      ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩,D,hD,hDq⟩
  obtain ⟨G,f,j,hG,hf,hGf,hGr,hjd,_,P,_,hopen,hPL,_,_⟩ :=
    aaQq hB hd2 hdB hdr
      (fun _ : Empty => (∅ : Set E)) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  obtain ⟨C,s,hC,hunion,hinter,_,hmark⟩ := P.aaQr hopen hPL
  obtain ⟨p,hp,hGp⟩ := hG.symm
  have hpB : MapsTo p Cube B := fun x hx =>
    (hGp ⟨x,hx⟩) ▸ (G.symm ⟨x,hx⟩).property
  have hpi : InjOn p Cube := by
    intro x hx y hy heq
    have hh : G.symm ⟨x,hx⟩ = G.symm ⟨y,hy⟩ :=
      Subtype.ext (by simpa only [hGp] using heq)
    exact congrArg Subtype.val (G.symm.injective hh)
  have hpf (x : E) (hx : x ∈ B) : p (f x) = x := by
    have hfx : f x ∈ Cube := (hGf ⟨x,hx⟩) ▸ (G ⟨x,hx⟩).property
    rw [←hGp ⟨f x,hfx⟩]
    have hGx : (⟨f x,hfx⟩ : Cube) = G ⟨x,hx⟩ := Subtype.ext (hGf ⟨x,hx⟩).symm
    rw [hGx,G.symm_apply_apply]
  have aSN : p '' Cube = B := by
    apply Subset.antisymm (image_subset_iff.mpr hpB)
    intro x hx
    exact ⟨G ⟨x,hx⟩,(G ⟨x,hx⟩).property,by rw [hGf]; exact hpf x hx⟩
  have hprim : p '' Sphere = r := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [←hGp ⟨x,sphere_subset_closedBall hx⟩,hGr,G.apply_symm_apply,
        frontier_closedBall _ one_ne_zero]
      exact hx
    · intro x hx
      refine ⟨G ⟨x,hB.1 hx⟩, ?_, ?_⟩
      · rw [←frontier_closedBall _ one_ne_zero]
        exact (hGr _).mp hx
      · rw [hGf]
        exact hpf x (hB.1 hx)
  have hcenter : p '' (j '' Disk) = d := by
    rw [hjd,←image_comp]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      simpa only [Function.comp_apply,hpf x (hdB hx)] using hx
    · intro x hx
      exact ⟨x,hx,hpf x (hdB hx)⟩
  have kfT (b : Bool) : C b ⊆ Cube := by
    intro x hx
    apply hunion.subset
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  refine ⟨fun b => p '' C b, ?_, ?_, ?_⟩
  · intro b
    have hb := (hC b).aqT hp (kfT b) hpi
    have hbound : p '' s b = ((p '' C b) ∩ r) ∪ d := by
      rw [hmark b,image_union,hcenter,hpi.image_inter (kfT b) sphere_subset_closedBall,hprim]
    rw [hbound] at hb
    exact hb.aaQs (by simp [Module.finrank_prod])
  · rw [←image_union,hunion,aSN]
  · rw [←hpi.image_inter (kfT false) (kfT true),hinter,hcenter]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem c40
    {E X : Type*} [Qc E] [Qf ℝ E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) {T : Set E} {S : Set X}
    (hsub : T ⊆ convexHull ℝ (s : Set E))
    (aar : g '' T = S ∩ (g '' convexHull ℝ (s : Set E)))
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) : x ∈ T ↔ g x ∈ S := by
  constructor
  · exact fun hxT => (aar.subset (mem_image_of_mem g hxT)).1
  · intro hxS
    obtain ⟨y,hy,hyx⟩ := aar.symm.subset ⟨hxS,mem_image_of_mem g hx⟩
    have he := hgi (K.convexHull_subset_space hs (hsub hy)) (K.convexHull_subset_space hs hx) hyx
    exact he ▸ hy
theorem mMP
    {E X : Type*} [Qc E] [Qf ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) {T : Set E} {S : Set X}
    (hsub : T ⊆ convexHull ℝ (s : Set E))
    (aar : g '' T = S ∩ (g '' convexHull ℝ (s : Set E)))
    (e : ℝ →ᴬ[ℝ] E) (hes : ({e 0,e 1} : Finset E) ⊆ s)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (ha : e a ∈ T) (hb : e b ∈ T) (o8 : Disjoint (e '' Ioo a b) T) :
    e a ∈ g ⁻¹' S ∧ e b ∈ g ⁻¹' S ∧ Disjoint (e '' Ioo a b) (g ⁻¹' S) := by
  have hmaps : e '' Icc (0 : ℝ) 1 ⊆ convexHull ℝ (s : Set E) := by
    rw [iPX]
    apply convexHull_mono
    simpa only [Finset.coe_insert,Finset.coe_singleton] using
      (show (({e 0,e 1} : Finset E) : Set E) ⊆ (s : Set E) from hes)
  refine ⟨(aar.subset (mem_image_of_mem g ha)).1,
    (aar.subset (mem_image_of_mem g hb)).1,disjoint_left.mpr ?_⟩
  rintro x ⟨t,ht,rfl⟩ htS
  have cPq : e t ∈ convexHull ℝ (s : Set E) :=
    hmaps (mem_image_of_mem e ⟨ha0.trans ht.1.le,ht.2.le.trans hb1⟩)
  have htT := (c40 K g hgi hs hsub aar cPq).mpr htS
  exact disjoint_left.mp o8 (mem_image_of_mem e ht) htT
theorem aaTO
    {E X : Type*} [Qc E] [Qf ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s u : Finset E} (hs : s ∈ K.faces) (hu : u ∈ K.faces)
    {T V : Set E} {S : Set X}
    (hT : T ⊆ convexHull ℝ (s : Set E)) (hV : V ⊆ convexHull ℝ (u : Set E))
    (aaTP : g '' T = S ∩ (g '' convexHull ℝ (s : Set E)))
    (aaTQ : g '' V = S ∩ (g '' convexHull ℝ (u : Set E)))
    (e f : ℝ →ᴬ[ℝ] E) (he : Function.Injective e) (hf : Function.Injective f)
    (heK : ({e 0,e 1} : Finset E) ∈ K.faces)
    (hfK : ({f 0,f 1} : Finset E) ∈ K.faces)
    (hes : ({e 0,e 1} : Finset E) ⊆ s) (hfu : ({f 0,f 1} : Finset E) ⊆ u)
    {a b c d : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hd1 : d ≤ 1)
    (ha : e a ∈ T) (hb : e b ∈ T) (hc : f c ∈ V) (hd : f d ∈ V)
    (hab : Disjoint (e '' Ioo a b) T) (hcd : Disjoint (f '' Ioo c d) V)
    (nZ : ((e '' Ioo a b) ∩ (f '' Ioo c d)).Nonempty) :
    ({e 0,e 1} : Finset E) = {f 0,f 1} ∧
      e '' Icc a b = f '' Icc c d ∧ g '' (e '' Icc a b) = g '' (f '' Icc c d) := by
  obtain ⟨ha',hb',hab'⟩ := mMP K g hgi hs hT aaTP
    e hes ha0 hb1 ha hb hab
  obtain ⟨hc',hd',e1R⟩ := mMP K g hgi hu hV aaTQ
    f hfu hc0 hd1 hc hd hcd
  obtain ⟨u6,kH⟩ := aaTR K e f he hf heK hfK
    ha0 hb1 hc0 hd1 ha' hb' hc' hd' hab' e1R nZ
  exact ⟨u6,kH,congrArg (fun A => g '' A) kH⟩
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaTN
    {E κ : Type*} [Qb E] [Finite κ] {F T : Set E}
    [Finite (ConnectedComponents (F \ T : Set E))]
    (M W Z : κ → Set E) (hMi : Function.Injective M)
    (j8 : ∀ k, M k ∩ T = W k ∪ Z k)
    (hcomp : ∀ k x, x ∈ M k \ (W k ∪ Z k) →
      connectedComponentIn (F \ T) x = M k \ (W k ∪ Z k) ∧
      closure (connectedComponentIn (F \ T) x) = M k)
    (lC : ∀ k, ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M k,
      (∀ x, (G x : E) ∈ W k ↔ (x : ℝ × ℝ).2 = 0) ∧
      (∀ x, (G x : E) ∈ Z k ↔ (x : ℝ × ℝ).2 = 1))
    {n c : ℕ} (hcard : Nat.card κ + c = n) (hc : c ≤ 3)
    (hcount : Nat.card (ConnectedComponents (F \ T : Set E)) = n + 1) :
    ∃ exceptional : Set (ConnectedComponents (F \ T : Set E)),
      exceptional.Finite ∧ exceptional.ncard ≤ 4 ∧
      (∀ x : (F \ T : Set E), ConnectedComponents.mk x ∉ exceptional ↔
        ∃! k, (x : E) ∈ M k \ T) ∧
      (∀ k x, x ∈ M k \ T →
        x ∈ F \ T ∧ closure (connectedComponentIn (F \ T) x) = M k) := by
  classical
  choose G hGW hGZ using lC
  let z : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ⟨(1/2,1/2),by norm_num⟩
  let point : κ → E := fun k => G k z
  have hpoint (k : κ) : point k ∈ M k \ (W k ∪ Z k) := by
    refine ⟨(G k z).property,?_⟩
    rintro (hW | hZ)
    · have h := (hGW k z).mp hW
      norm_num [z] at h
    · have h := (hGZ k z).mp hZ
      norm_num [z] at h
  have hdiff (k : κ) : M k \ T = M k \ (W k ∪ Z k) := by
    rw [←j8 k]
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  have h9P (k : κ) : point k ∈ F \ T :=
    connectedComponentIn_subset _ _ ((hcomp k _ (hpoint k)).1.symm.subset (hpoint k))
  let f : κ → ConnectedComponents (F \ T : Set E) :=
    fun k => ConnectedComponents.mk ⟨point k,h9P k⟩
  have hcoe (x y : (F \ T : Set E)) :
      ConnectedComponents.mk x = ConnectedComponents.mk y ↔
        (x : E) ∈ connectedComponentIn (F \ T) y := by
    rw [ConnectedComponents.coe_eq_coe',connectedComponentIn_eq_image y.property]
    constructor
    · exact fun h => mem_image_of_mem Subtype.val h
    · rintro ⟨z,hz,he⟩
      have hzx : z = x := Subtype.ext he
      rwa [hzx] at hz
  have hfmem (x : (F \ T : Set E)) (k : κ) :
      ConnectedComponents.mk x = f k ↔ (x : E) ∈ M k \ T := by
    rw [hcoe x ⟨point k,h9P k⟩,(hcomp k _ (hpoint k)).1,←hdiff k]
  have adD (k : κ) (x : E) (hx : x ∈ M k \ T) :
      x ∈ F \ T ∧ closure (connectedComponentIn (F \ T) x) = M k := by
    have hx' := (hdiff k).subset hx
    exact ⟨connectedComponentIn_subset _ _ ((hcomp k x hx').1.symm.subset hx'),
      (hcomp k x hx').2⟩
  have hunique (x : E) (i j : κ) (hi : x ∈ M i \ T) (hj : x ∈ M j \ T) : i = j :=
    hMi ((adD i x hi).2.symm.trans (adD j x hj).2)
  have hfi : Function.Injective f := by
    intro i j he
    exact hunique (point i) i j ((hdiff i).symm.subset (hpoint i))
      ((hfmem ⟨point i,h9P i⟩ j).mp he)
  let exceptional : Set (ConnectedComponents (F \ T : Set E)) := (range f)ᶜ
  have hbound : exceptional.ncard ≤ 4 := by
    have hsum := ncard_add_ncard_compl (range f)
    rw [ncard_range_of_injective hfi] at hsum
    change Nat.card κ + exceptional.ncard = Nat.card (ConnectedComponents (F \ T : Set E)) at hsum
    omega
  refine ⟨exceptional,toFinite _,hbound,?_,adD⟩
  intro x
  constructor
  · intro hx
    have da1 : ConnectedComponents.mk x ∈ range f := not_not.mp hx
    obtain ⟨k,hk⟩ := da1
    have hxk := (hfmem x k).mp hk.symm
    exact ⟨k,hxk,fun j hj => hunique x j k hj hxk⟩
  · rintro ⟨k,hk,_⟩ hx
    exact hx ⟨k,((hfmem x k).mpr hk).symm⟩
theorem aaTt
    {E ι κ : Type*} [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] [Finite κ]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (d r : ι → Set E) (hd : ∀ i, c8 ℝ (d i) (r i))
    (hsub : ∀ i, d i ⊆ convexHull ℝ (s : Set E))
    (lW : ∀ i, r i = d i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)))
    (hdis : Pairwise fun i j => Disjoint (d i) (d j))
    (M W Z : κ → Set E) (hMi : Function.Injective M)
    (j8 : ∀ k, M k ∩ (⋃ i, d i) = W k ∪ Z k)
    (hcomp : ∀ k x, x ∈ M k \ (W k ∪ Z k) →
      connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ i, d i) x = M k \ (W k ∪ Z k) ∧
      closure (connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ i, d i) x) = M k)
    (lC : ∀ k, ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M k,
      (∀ x, (G x : E) ∈ W k ↔ (x : ℝ × ℝ).2 = 0) ∧
      (∀ x, (G x : E) ∈ Z k ↔ (x : ℝ × ℝ).2 = 1))
    {c : ℕ} (hcard : Nat.card κ + c = Nat.card ι) (hc : c ≤ 3) :
    ∃ exceptional : Set (ConnectedComponents (convexHull ℝ (s : Set E) \ ⋃ i, d i : Set E)),
      exceptional.Finite ∧ exceptional.ncard ≤ 4 ∧
      (∀ x : (convexHull ℝ (s : Set E) \ ⋃ i, d i : Set E), ConnectedComponents.mk x ∉ exceptional ↔
        ∃! k, (x : E) ∈ M k \ ⋃ i, d i) ∧
      (∀ k x, x ∈ M k \ ⋃ i, d i →
        x ∈ convexHull ℝ (s : Set E) \ ⋃ i, d i ∧
        closure (connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ i, d i) x) = M k) := by
  classical
  choose p q hpq hpqr using fun i => (hd i).brT
  obtain ⟨hfinite,hcount,_⟩ := aaP4
    (aaPW s (K.indep hs) hs3) d p q
    (fun i => hpqr i ▸ hd i) hpq hsub (fun i => (hpqr i).symm.trans (lW i)) hdis
  let := hfinite
  exact aaTN M W Z hMi j8 hcomp lC hcard hc hcount
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cpf
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem qUh
    {X E : Type*} [Qb X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {c : P2 → E} (hc : fF c source) (hci : InjOn c source)
    {B S : Set E} (hcS : MapsTo c source S) (hBS : B ⊆ S)
    (aIF : B ∩ (c '' aow true) = c '' arm 1)
    {f : E → X} (hf : ContinuousOn f S) (hfi : InjOn f S)
    {τ : C3 → X} {R T C Sigma : Set X}
    (p8 : ∀ p ∈ source, f (c p) = τ ((p.2, p.2), p.1))
    (hT : ∀ z ∈ iG, τ z ∈ T ↔ z.1.2 = -z.1.1)
    (hfR : MapsTo f S R)
    (hcap : C ∩ (f '' S) = f '' B)
    (hCS : f '' B ⊆ Sigma) (hSC : Sigma ⊆ C ∪ T) :
    ∃ p : I × I → X, Continuous p ∧ (∀ z, p z ∈ R) ∧
      (∀ t : I, p (t, ⟨0, by norm_num⟩) ∈ f '' B) ∧
      (∀ z, p z ∈ Sigma ↔ (z.2 : ℝ) = 0) ∧
      (∀ z, p z = f (c ((z.1 : ℝ), 1 - (z.2 : ℝ) / 2))) ∧
      range p = f '' (c '' (I ×ˢ Icc (1 / 2 : ℝ) 1)) := by
  let q : I × I → P2 := fun z ↦ ((z.1 : ℝ), 1 - (z.2 : ℝ) / 2)
  have hqc : Continuous q := by fun_prop
  have hq (z : I × I) : q z ∈ aow true := by
    refine ⟨z.1.property, ?_⟩
    change 0 ≤ 1 - (z.2 : ℝ) / 2 ∧ 1 - (z.2 : ℝ) / 2 ≤ 1
    constructor <;> linarith [z.2.property.1, z.2.property.2]
  have hqS (z : I × I) : q z ∈ source := bNo true (hq z)
  let p : I × I → X := fun z ↦ f (c (q z))
  have hp : Continuous p := hf.comp_continuous (hc.continuousOn.comp_continuous hqc hqS)
    (fun z ↦ hcS (hqS z))
  have hp0 (t : I) : p (t, ⟨0, by norm_num⟩) ∈ f '' B := by
    have ht : c ((t : ℝ), 1) ∈ B :=
      (aIF.superset ⟨((t : ℝ), 1), ⟨t.property, rfl⟩, rfl⟩).1
    exact ⟨c ((t : ℝ), 1), ht, by simp only [p, q, zero_div, sub_zero]⟩
  have hpT (z : I × I) : p z ∉ T := by
    change f (c (q z)) ∉ T
    rw [p8 _ (hqS z), hT _ ⟨⟨(hqS z).2, (hqS z).2⟩, (hqS z).1⟩]
    change ¬ (1 - (z.2 : ℝ) / 2 = -(1 - (z.2 : ℝ) / 2))
    intro h
    linarith [z.2.property.2]
  have kZ (z : I × I) : p z ∈ Sigma ↔ (z.2 : ℝ) = 0 := by
    constructor
    · intro hz
      have hzC := (hSC hz).resolve_right (hpT z)
      have hzB := hcap.subset ⟨hzC, ⟨c (q z), hcS (hqS z), rfl⟩⟩
      obtain ⟨x, hx, hxp⟩ := hzB
      have heq : x = c (q z) := hfi (hBS hx) (hcS (hqS z)) hxp
      have hcB : c (q z) ∈ B := heq ▸ hx
      obtain ⟨r, hr, hrc⟩ := aIF.subset ⟨hcB, ⟨q z, hq z, rfl⟩⟩
      have hrS : r ∈ source := ⟨hr.1, by rw [show r.2 = 1 from hr.2]; norm_num⟩
      have heq' := hci hrS (hqS z) hrc
      have ju : 1 = 1 - (z.2 : ℝ) / 2 :=
        (show r.2 = 1 from hr.2).symm.trans (congrArg Prod.snd heq')
      linarith
    · intro hz
      have hzero : z.2 = (⟨0, by norm_num⟩ : I) := Subtype.ext hz
      have bgZ : z = (z.1, (⟨0, by norm_num⟩ : I)) := Prod.ext rfl hzero
      rw [bgZ]
      exact hCS (hp0 z.1)
  refine ⟨p, hp, fun z ↦ hfR (hcS (hqS z)), hp0, kZ, fun _ ↦ rfl, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    refine ⟨c (q z), ⟨q z, ⟨z.1.property, ?_⟩, rfl⟩, rfl⟩
    change 1 / 2 ≤ 1 - (z.2 : ℝ) / 2 ∧ 1 - (z.2 : ℝ) / 2 ≤ 1
    constructor <;> linarith [z.2.property.1, z.2.property.2]
  · rintro _ ⟨x, ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩, rfl⟩
    have hs : 2 * (1 - u) ∈ I := by constructor <;> linarith [hu.1, hu.2]
    refine ⟨(⟨t, ht⟩, ⟨2 * (1 - u), hs⟩), ?_⟩
    change f (c (t, 1 - 2 * (1 - u) / 2)) = f (c (t, u))
    congr 2
    ring_nf
end PoincareMT.aY.dO.Annuli.cpf
end
