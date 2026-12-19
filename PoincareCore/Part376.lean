/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part373
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qx2 (data : ayn M P p e)
    (j : data.ends.aE1) {q : S2}
    (hq : q ∈ aQL data.ends (.inl j)) :
    inner Real (M.v : E3) (g q) ≤ data.ends.adT := by
  let A := data.ends.lower j.1.1 j.1.2 j.2
  apply A.mrf j.2.le le_rfl
  change q ∈ A.region ∪ _ at hq
  exact hq.elim Or.inr Or.inl
theorem qx3 (data : ayn M P p e)
    (j : data.ends.aLu) {q : S2}
    (hq : q ∈ aQL data.ends (.inr j)) :
    data.ends.adM ≤ inner Real (M.v : E3) (g q) := by
  let A := data.ends.upper j.1.1 j.1.2 j.2
  have hcap : q ∈ A.bGK data.ends.adM := by
    change q ∈ A.region ∪ _ at hq
    rw [A.cnr] at hq
    exact hq.elim Or.inr Or.inl
  rw [A.mrh] at hcap
  have hh := A.reflected.mrf
    (neg_le_neg j.2.le) le_rfl hcap
  simpa only [Poincare.Geometry.Euclidean.aWU, neg_le_neg_iff] using hh
theorem zPS
    (R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (v : E3) (b : Real)
    (hR : EqOn R id {y | b ≤ inner Real v y}) {y : E3}
    (hy : inner Real v y ≤ b) : inner Real v (R y) ≤ b := by
  by_contra h
  have hfix := hR (show R y ∈ {z | b ≤ inner Real v z} from (lt_of_not_ge h).le)
  have heq : R y = y := R.injective hfix
  rw [heq] at h
  exact h hy
theorem zPT
    (data : ayn M P p e)
    (E eAz fry : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aRv : ∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y)
    {mvK mvL : Set E3} (hKl : IsCompact mvK) (hKu : IsCompact mvL)
    (hRl : ∀ y ∉ mvK, eAz y = y)
    (hRu : ∀ y ∉ mvL, fry y = y)
    {c : Real} (hlc : data.ends.adT ≤ c) (hcu : c ≤ data.ends.adM)
    (fkC : EqOn eAz id {y | c ≤ inner Real (M.v : E3) y})
    (etb : EqOn fry id {y | inner Real (M.v : E3) y ≤ c})
    (zPU : EqOn eAz id (data.toalJ.flatten ⁻¹'
      data.toalJ.aqh))
    (zPV : EqOn fry id (data.toalJ.flatten ⁻¹'
      data.toalJ.aqh))
    (jG : ∀ j : data.ends.aE1,
      eAz '' ((E ∘ g) '' aQL data.ends (.inl j)) =
        data.toalJ.flatten.symm ''
          data.toalJ.awq (data.labels.symm (.inl j)))
    (j4 : ∀ j : data.ends.aLu,
      fry '' ((E ∘ g) '' aQL data.ends (.inr j)) =
        data.toalJ.flatten.symm ''
          data.toalJ.awq (data.labels.symm (.inr j))) :
    ∃ K : Set E3, IsCompact K ∧
      ∃ R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, R y = y) ∧
        EqOn R id (data.toalJ.flatten ⁻¹'
          data.toalJ.aqh) ∧
        ∀ i, R '' ((E ∘ g) '' aQL data.ends (data.labels i)) =
          data.toalJ.flatten.symm ''
            data.toalJ.awq i := by
  refine ⟨mvK ∪ mvL, hKl.union hKu, eAz.trans fry, ?_, ?_, ?_⟩
  · intro y hy
    change fry (eAz y) = y
    rw [hRl y (fun h => hy (Or.inl h)), hRu y (fun h => hy (Or.inr h))]
  · intro y hy
    change fry (eAz y) = y
    rw [zPU hy, id_eq, zPV hy, id_eq]
  · intro i
    change (fry ∘ eAz) '' _ = _
    rw [image_comp]
    cases agN : data.labels i with
    | inl j =>
      have hi : data.labels.symm (.inl j) = i := by rw [← agN, data.labels.symm_apply_apply]
      rw [jG, hi]
      conv_rhs => rw [← image_id (data.toalJ.flatten.symm ''
        data.toalJ.awq i)]
      apply image_congr
      intro y hy
      rw [← hi, ← jG j] at hy
      obtain ⟨x, ⟨q, hq, rfl⟩, rfl⟩ := hy
      apply etb
      apply zPS eAz _ _ fkC
      have hh : inner Real (M.v : E3) ((E ∘ g) q) ≤ data.ends.adT := by
        simpa only [comp_apply, aRv] using qx2 data j hq
      exact hh.trans hlc
    | inr j =>
      have hi : data.labels.symm (.inr j) = i := by rw [← agN, data.labels.symm_apply_apply]
      have nT : eAz '' ((E ∘ g) '' aQL data.ends (.inr j)) =
          (E ∘ g) '' aQL data.ends (.inr j) := by
        conv_rhs => rw [← image_id ((E ∘ g) '' aQL data.ends (.inr j))]
        apply image_congr
        rintro y ⟨q, hq, rfl⟩
        apply fkC
        exact hcu.trans (by
          simpa only [comp_apply, aRv] using qx3 data j hq)
      rw [nT, j4, hi]
theorem zPW
    (data : ayn M P p e)
    (H E F R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    {K L : Set E3} (hK : IsCompact K) (hL : IsCompact L)
    (arE : ∀ y ∉ K, F y = y)
    (brA : EqOn F id data.toalJ.aqh)
    (bxR : ∀ i, F '' (H '' data.toalJ.C i) =
      (data.toalJ.flatten ∘ E ∘ g) ''
        aQL data.ends (data.labels i))
    (bfi : ∀ y ∉ L, R y = y)
    (mvM : EqOn R id (data.toalJ.flatten ⁻¹'
      data.toalJ.aqh))
    (b0t : ∀ i, R '' ((E ∘ g) '' aQL data.ends (data.labels i)) =
      data.toalJ.flatten.symm '' data.toalJ.awq i) :
    ∃ S : Set E3, IsCompact S ∧
      ∃ H₂ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ S, H₂ y = y) ∧ EqOn H₂ id data.toalJ.aqh ∧
        ∀ i, H₂ '' (H '' data.toalJ.C i) =
          data.toalJ.awq i := by
  let d := data.toalJ
  let H₂ := F.trans (d.flatten.symm.trans (R.trans d.flatten))
  have hH₂ (y : E3) : H₂ y = d.flatten (R (d.flatten.symm (F y))) := rfl
  refine ⟨K ∪ d.flatten '' L, hK.union (hL.image d.flatten.continuous), H₂, ?_, ?_, ?_⟩
  · intro y hy
    rw [hH₂, arE y (fun hh => hy (Or.inl hh))]
    have hnot : d.flatten.symm y ∉ L := fun hh =>
      hy (Or.inr ⟨d.flatten.symm y, hh, d.flatten.apply_symm_apply y⟩)
    rw [bfi _ hnot, d.flatten.apply_symm_apply]
  · intro y hy
    rw [hH₂, brA hy, id_eq]
    have hh : d.flatten.symm y ∈ d.flatten ⁻¹' d.aqh := by
      change d.flatten (d.flatten.symm y) ∈ d.aqh
      rwa [d.flatten.apply_symm_apply]
    rw [mvM hh, id_eq, d.flatten.apply_symm_apply]
  · intro i
    change (d.flatten ∘ R ∘ d.flatten.symm ∘ F) '' (H '' d.C i) = d.awq i
    rw [image_comp, image_comp, image_comp, bxR]
    have hcancel : d.flatten.symm '' ((d.flatten ∘ E ∘ g) ''
        aQL data.ends (data.labels i)) =
        (E ∘ g) '' aQL data.ends (data.labels i) := by
      rw [image_image]
      exact image_congr (fun q _ => d.flatten.symm_apply_apply (E (g q)))
    rw [hcancel, b0t, image_image]
    change (fun y => d.flatten (d.flatten.symm y)) '' d.awq i = d.awq i
    simp only [Diffeomorph.apply_symm_apply, image_id']
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
