/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part312
import PoincareCore.Part313
import PoincareCore.Part315
local notation:max "Qa" => Diffeomorph
local notation:max "Qb" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open adw ahp Poincare.Geometry.Euclidean Poincare.Geometry.Manifold
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qxH
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves) (i : Fin 3)
    (E Q : Qa (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aRv : ∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y)
    (a4m : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (bGq : ∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, Q y = y)
    (lP : ∀ D ∈ data.ends.caps,
      EqOn (Q ∘ E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    {w : Real} (hw : 0 < w)
    (hconstant : match data.labels i with
      | .inl j => ∀ z ∈ Icc (data.ends.adT - w) data.ends.adT,
          range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (Q (E (g ((data.ends.lower j.1.1 j.1.2 j.2).chart (q, z)))))) =
          range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (Q (E (g (a01 data i q)))))
      | .inr j => ∀ z ∈ Icc data.ends.adM (data.ends.adM + w),
          range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (Q (E (g ((data.ends.upper j.1.1 j.1.2 j.2).chart (q, z)))))) =
          range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (Q (E (g (a01 data i q)))))) :
    ∃ v : E3, ∃ b c l s : Real, ∃ hs : s ≠ 0,
      ((v = (M.v : E3) ∧ b = data.ends.adT ∧ c = data.ends.adT ∧
          l < c ∧ s < 0 ∧ ∃ j, data.labels i = Sum.inl j) ∨
        (v = -(M.v : E3) ∧ b = -data.ends.adM ∧ c = data.ends.adM ∧
          c < l ∧ 0 < s ∧ ∃ j, data.labels i = Sum.inr j)) ∧
      ∃ τ : Real, 0 < τ ∧
      ∃ B : (Hemisphere.Plane (M.v : E3)) ≃ₘ[Real] (Hemisphere.Plane (M.v : E3)),
      ∃ F : Qa (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, F y = y) ∧
        (∀ y, b - τ ≤ inner Real v y → F y = Q y) ∧
        B '' sphere (0 : Hemisphere.Plane (M.v : E3)) 1 =
          range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (Q (E (g (a01 data i q))))) ∧
        F '' ((E ∘ g) '' aQL data.ends (data.labels i)) =
          (agE (norm_eq_of_mem_sphere M.v) l s hs B ''
            ah3 (M.v : E3)) ∪
          (fun z : Real × Hemisphere.Plane (M.v : E3) => z.1 • (M.v : E3) + (z.2 : E3)) ''
            (uIcc l c ×ˢ range (fun q : S1 =>
              (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
                (Q (E (g (a01 data i q)))))) := by
  let g' : S2 → E3 := Q ∘ E ∘ g
  let J := E.trans Q
  have hg0 := M.tree.bhS hg
  have hg' : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g' := by
    apply bj0 (J.contMDiff.comp hg0.contMDiff)
      (J.injective.comp hg0.isEmbedding.injective)
    intro q
    rw [mfderiv_comp q (J.contMDiff.mdifferentiable (by simp) _)
      (hg0.contMDiff.mdifferentiable (by simp) _)]
    exact (J.mfderivToContinuousLinearEquiv (by simp) (g q)).injective.comp
      (ccE hg0 q)
  have ju (q : S2) : inner Real (M.v : E3) (g' q) =
      inner Real (M.v : E3) (g q) := (a4m _).trans (aRv _)
  have acP : ∀ q ∈ P.core, data.ends.height =ᶠ[𝓝 q]
      (fun p => inner Real (M.v : E3) (g' p)) := by
    simpa only [ju] using data.ends.cUo
  have hsupport (R : Qa (𝓡 3) (𝓡 3) E3 E3 ∞)
      (S : Set E3) (hS : IsCompact S) (hfix : ∀ y ∉ S, R y = y) :
      ∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, (Q.trans R) y = y := by
    obtain ⟨K, hK, a16⟩ := bGq
    refine ⟨K ∪ S, hK.union hS, ?_⟩
    intro y hy
    change R (Q y) = y
    rw [a16 y (fun hh => hy (Or.inl hh)), hfix y (fun hh => hy (Or.inr hh))]
  generalize agN : data.labels i = j at hconstant ⊢
  rcases j with j | j
  · let A := (data.ends.lower j.1.1 j.1.2 j.2).eAv
      (lP j.1.1 j.1.2) ju
    have lW (q : S1) : a01 data i q = A.chart (q, data.ends.adT) := by
      simp only [a01, agN]
      rfl
    have hc : ∀ z ∈ Icc (data.ends.adT - w) data.ends.adT,
        range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (g' (A.chart (q, z)))) =
        range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (g' (A.chart (q, data.ends.adT)))) := by
      have lC : A.chart = (data.ends.lower j.1.1 j.1.2 j.2).chart := rfl
      simpa only [lW, g', Function.comp_apply, lC] using hconstant
    obtain ⟨l, u, hl, hu, huw, hsep, B, S, hS, R, hB, hfix, kF, himage⟩ :=
      qxb A hg'
        (data.ends.fq5 j.1.1 j.1.2).1.le j.2 acP hw hc
    have hcap : aQL data.ends (.inl j) = A.bGK data.ends.adT := by
      change A.region ∪ _ = _
      exact union_comm _ _
    refine ⟨M.v, data.ends.adT, data.ends.adT, l, j.1.1.scale, j.1.1.aIq,
      Or.inl ⟨rfl, rfl, rfl, hl.trans j.2, A.b7p, j, rfl⟩,
      u / 4, by positivity, j.1.1.aBK.trans B.symm, Q.trans R,
      hsupport R S hS hfix, ?_, ?_, ?_⟩
    · intro y hy
      exact kF (Q y) (by rw [a4m]; exact hy)
    · simpa only [lW, g', Function.comp_apply, eAv] using hB
    · rw [hcap, uIcc_of_le (hl.le.trans j.2.le)]
      simpa only [Diffeomorph.coe_trans, g', image_image, lW,
        Function.comp_apply, eAv] using himage
  · let A := (data.ends.upper j.1.1 j.1.2 j.2).eAv
      (lP j.1.1 j.1.2) ju
    have lW (q : S1) : a01 data i q = A.chart (q, data.ends.adM) := by
      simp only [a01, agN]
      rfl
    have hc : ∀ z ∈ Icc data.ends.adM (data.ends.adM + w),
        range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (g' (A.chart (q, z)))) =
        range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (g' (A.chart (q, data.ends.adM)))) := by
      have lC : A.chart = (data.ends.upper j.1.1 j.1.2 j.2).chart := rfl
      simpa only [lW, g', Function.comp_apply, lC] using hconstant
    obtain ⟨l, u, hl, hu, huw, hsep, B, S, hS, R, hB, hfix, kF, himage⟩ :=
      zOh A hg'
        (data.ends.fq5 j.1.1 j.1.2).2.le j.2 acP hw hc
    have hcap : aQL data.ends (.inr j) = A.bGK data.ends.adM := by
      change A.region ∪ _ = _
      rw [A.cnr, blD.bGK, union_comm]
      rfl
    refine ⟨-(M.v : E3), -data.ends.adM, data.ends.adM, l,
      j.1.1.scale, j.1.1.aIq,
      Or.inr ⟨rfl, rfl, rfl, j.2.trans hl, A.iO, j, rfl⟩,
      u / 4, by positivity, j.1.1.aBK.trans B.symm, Q.trans R,
      hsupport R S hS hfix, ?_, ?_, ?_⟩
    · intro y hy
      change R (Q y) = Q y
      apply kF
      rw [a4m]
      rw [inner_neg_left] at hy
      linarith
    · simpa only [lW, g', Function.comp_apply, eAv] using hB
    · rw [hcap, uIcc_of_ge (j.2.le.trans hl.le)]
      simpa only [Diffeomorph.coe_trans, g', image_image, lW,
        Function.comp_apply, eAv] using himage
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
def dWC
    (Φ : Real → Real → Qa (𝓡 2) (𝓡 2) E2 E2 ∞) :
    Real → Real → Qa (𝓡 2) (𝓡 2) E2 E2 ∞ :=
  fun t z => Φ t (-z)
theorem j7Q
    (Φ : Real → Real → Qa (𝓡 2) (𝓡 2) E2 E2 ∞)
    (t : Real) (y : E3) :
    ayP (dWC Φ) t (Rz y) =
      Rz (ayP Φ t y) := by
  change Saddle.toE3 (Φ t (-(Rz y 2)) (Saddle.toE2 (Rz y))) (Rz y 2) = _
  simp only [j7J, neg_neg]
  rfl
theorem qwr
    (Φ : Real → Real → Qa (𝓡 2) (𝓡 2) E2 E2 ∞)
    (t : Real) (S : Set E3) :
    ayP (dWC Φ) t '' (Rz '' S) =
      Rz '' (ayP Φ t '' S) := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨ayP Φ t z, ⟨z, hz, rfl⟩,
      (j7Q Φ t z).symm⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨Rz z, ⟨z, hz, rfl⟩, ?_⟩
    exact j7Q Φ t z
theorem qwj
    (Φ : Real → Real → Qa (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2)) :
    ContDiff Real ∞ (fun q : Real × Real × E2 =>
      dWC Φ q.1 q.2.1 q.2.2) := by
  exact hΦ.comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd)))
theorem qwk
    (Φ : Real → Real → Qa (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2)) :
    ContDiff Real ∞ (fun q : Real × Real × E2 =>
      (dWC Φ q.1 q.2.1).symm q.2.2) := by
  exact hΦ.comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd)))
theorem zM7
    (Φ : Real → Real → Qa (𝓡 2) (𝓡 2) E2 E2 ∞)
    {U : Set E3} (hfix : ∀ t, EqOn (ayP Φ t) id U) :
    ∀ t, EqOn (ayP (dWC Φ) t) id (Rz '' U) := by
  rintro t _ ⟨x, hx, rfl⟩
  rw [j7Q, hfix t hx]
  rfl
theorem j7M (S T : Set E3) :
    Rz '' (S ∩ T) = Rz '' S ∩ Rz '' T :=
  Set.image_inter Rz.injective
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Poincare.Geometry.Manifold Poincare.Geometry.Manifold.ahV
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem zBY
    (k : S1 → E3) (hk : ContMDiff (𝓡 1) (𝓡 3) ∞ k)
    (hki : Injective k) (hkd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 3) k q))
    (z : Real) (hz : ∀ q, k q 2 = z) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Saddle.toE2 ∘ k) := by
  have hp : ContMDiff (𝓡 3) (𝓡 2) ∞ Saddle.toE2 := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
  have hl : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun x => Saddle.toE3 x z) := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
    · exact contDiff_const
  have heq : (fun x => Saddle.toE3 x z) ∘ (Saddle.toE2 ∘ k) = k := by
    funext q
    ext i
    fin_cases i <;> simp [Saddle.toE2, Saddle.toE3, hz, Function.comp_def]
  apply bj0 (hp.comp hk)
  · intro q r hqr
    apply hki
    rw [← heq]
    exact congrArg (fun x => Saddle.toE3 x z) hqr
  · intro q
    have hd := hkd q
    rw [← heq, mfderiv_comp q ((hl _).mdifferentiableAt (by simp))
      (((hp.comp hk) q).mdifferentiableAt (by simp))] at hd
    intro u v huv
    apply hd
    exact congrArg (mfderiv (𝓡 2) (𝓡 3) (fun x => Saddle.toE3 x z)
      ((Saddle.toE2 ∘ k) q)) huv
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zBZ
    (hg : g ∈ M.tree.leaves) (d : alJ M P p e)
    (hunique : ∀ q ∈ P.core,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (M.v : E3) (g q)) q = 0 → q = p)
    (hcount : Nat.card d.ends.aE1 = 2)
    {z : Real} (hz : z ∈ Ico d.ends.adT (inner Real (M.v : E3) (g p))) :
    ∃ C : Fin 2 → S1 → E2,
      (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
      Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
      (⋃ i, range (C i)) = d.A z := by
  classical
  let h : S2 → Real := fun q => inner Real (M.v : E3) (g q)
  have hge := M.tree.bhS hg
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp hge.contMDiff
  have l7 (q : S2) (hq : h q ∈ Icc d.ends.adT z) :
      mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0 := by
    intro hc
    have dq9 : q ∈ P.core := d.ends.j6l
      ⟨hq.1, by
        rw [d.bYj]
        change h q ≤ h p + d.eta
        linarith [hq.2, hz.2, d.aIP]⟩
    have hqp := hunique q dq9 hc
    subst q
    exact hz.2.not_ge hq.2
  obtain ⟨U, _, _, _, kL, hreg, V, δ, Φ, _, _, _, _, _, _, _, ao2⟩ :=
    f2X hh hz.1 l7
  let := ahu hh U hreg 1 d.ends.adT
  let := ahu hh U hreg 1 z
  obtain ⟨T, _⟩ := ao2 z ⟨hz.1, le_rfl⟩
  let E : Fin 2 ≃ d.ends.aE1 :=
    (Fintype.equivFinOfCardEq (by simpa only [← Nat.card_eq_fintype_card] using hcount)).symm
  let a (i : Fin 2) (q : S1) : akZ h U d.ends.adT :=
    ⟨⟨d.ends.bhT (E i) q,
      (inter_eq_right.mp (kL _ ⟨le_rfl, hz.1⟩)) (d.ends.gN1 (E i) q)⟩,
      d.ends.gN1 (E i) q⟩
  have ha (i : Fin 2) : ContMDiff (𝓡 1) (𝓡 1) ∞ (a i) := by
    intro q
    apply (cxU hh 1 _ U hreg (a i) q).mpr
    exact (d.ends.eeN (E i)).1 q
  have had (i : Fin 2) (q : S1) : Injective (mfderiv (𝓡 1) (𝓡 1) (a i) q) := by
    have hd := (d.ends.eeN (E i)).2.2 q
    change Injective (mfderiv (𝓡 1) (𝓡 2)
      (aai h U d.ends.adT ∘ a i) q) at hd
    rw [mfderiv_comp q ((aTb hh U hreg 1 _ _).mdifferentiableAt
      (by simp)) (((ha i) q).mdifferentiableAt (by simp))] at hd
    intro u v huv
    apply hd
    exact congrArg (mfderiv (𝓡 1) (𝓡 2) (aai h U d.ends.adT) (a i q)) huv
  let s (i : Fin 2) : S1 → S2 := aai h U z ∘ T ∘ a i
  have hs (i : Fin 2) : ContMDiff (𝓡 1) (𝓡 2) ∞ (s i) :=
    (aTb hh U hreg 1 z).comp (T.contMDiff.comp (ha i))
  have hsd (i : Fin 2) (q : S1) : Injective (mfderiv (𝓡 1) (𝓡 2) (s i) q) := by
    dsimp [s]
    rw [mfderiv_comp q ((aTb hh U hreg 1 z _).mdifferentiableAt
      (by simp)) (((T.contMDiff.comp (ha i)) q).mdifferentiableAt (by simp)),
      mfderiv_comp q ((T.contMDiff _).mdifferentiableAt (by simp))
        (((ha i) q).mdifferentiableAt (by simp))]
    exact (eGW hh U hreg 1 z _).comp
      ((T.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (had i q))
  have hsi : Injective (fun x : Fin 2 × S1 => s x.1 x.2) := by
    rintro ⟨i, q⟩ ⟨j, r⟩ heq
    have hT : T (a i q) = T (a j r) := Subtype.ext (Subtype.ext heq)
    have hc := congrArg (aai h U d.ends.adT) (T.injective hT)
    have hpair := d.ends.gN2 (a₁ := (E i, q)) (a₂ := (E j, r)) hc
    exact Prod.ext (E.injective (congrArg Prod.fst hpair))
      (congrArg (fun x : d.ends.aE1 × S1 => x.2) hpair)
  have ju (i : Fin 2) (q : S1) : h (s i q) = z := (T (a i q)).property
  have hcover : (⋃ i, range (s i)) = {q : S2 | h q = z} := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, r, rfl⟩ := by simpa only [mem_iUnion, mem_range] using hq
      exact ju i r
    · intro hq
      let qz : akZ h U z :=
        ⟨⟨q, (inter_eq_right.mp (kL z ⟨hz.1, le_rfl⟩)) hq⟩, hq⟩
      have nW := (T.symm qz).property
      have hmem : aai h U d.ends.adT (T.symm qz) ∈
          ⋃ i, range (d.ends.bhT i) := by
        rw [d.ends.ezM]
        exact nW
      obtain ⟨j, r, hr⟩ := by simpa only [mem_iUnion, mem_range] using hmem
      refine mem_iUnion.mpr ⟨E.symm j, r, ?_⟩
      have heq : a (E.symm j) r = T.symm qz := by
        apply Subtype.ext
        apply Subtype.ext
        simpa only [a, E.apply_symm_apply, aai] using hr
      change aai h U z (T (a (E.symm j) r)) = q
      rw [heq, T.apply_symm_apply]
      rfl
  let k (i : Fin 2) : S1 → E3 := d.flatten ∘ g ∘ s i
  let C (i : Fin 2) : S1 → E2 := Saddle.toE2 ∘ k i
  have hk (i : Fin 2) : ContMDiff (𝓡 1) (𝓡 3) ∞ (k i) :=
    d.flatten.contMDiff.comp (hge.contMDiff.comp (hs i))
  have hkd (i : Fin 2) (q : S1) : Injective (mfderiv (𝓡 1) (𝓡 3) (k i) q) := by
    dsimp [k]
    rw [mfderiv_comp q ((d.flatten.contMDiff _).mdifferentiableAt (by simp))
      (((hge.contMDiff.comp (hs i)) q).mdifferentiableAt (by simp)),
      mfderiv_comp q ((hge.contMDiff _).mdifferentiableAt (by simp))
        (((hs i) q).mdifferentiableAt (by simp))]
    exact (d.flatten.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      ((ccE hge _).comp (hsd i q))
  have ezQ (i : Fin 2) (q : S1) : k i q 2 = z :=
    ((d.bjF (d.D (g (s i q)))).trans (d.brz _)).trans (ju i q)
  have jU (i : Fin 2) (q : S1) : Saddle.toE3 (C i q) z = k i q := by
    ext j
    fin_cases j <;> simp [C, Saddle.toE2, Saddle.toE3, ezQ, Function.comp_def]
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    apply zBY (k i) (hk i) _ (hkd i) z (ezQ i)
    exact d.flatten.injective.comp (hge.isEmbedding.injective.comp
      (fun q r hqr => congrArg Prod.snd (hsi (a₁ := (i,q)) (a₂ := (i,r)) hqr)))
  · intro x y hxy
    apply hsi
    apply hge.isEmbedding.injective
    apply d.flatten.injective
    exact (jU x.1 x.2).symm.trans ((congrArg (fun x => Saddle.toE3 x z) hxy).trans
      (jU y.1 y.2))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, q, rfl⟩ := by simpa only [mem_iUnion, mem_range] using hx
      change Saddle.toE3 (C i q) z ∈ d.flatten '' range g
      rw [jU]
      exact mem_image_of_mem _ (mem_range_self (s i q))
    · rintro ⟨_, ⟨q, rfl⟩, hqx⟩
      have hq : h q = z := by
        have hc := congrArg (fun y : E3 => y 2) hqx
        rw [show d.flatten (g q) 2 = h q from
          (d.bjF (d.D (g q))).trans (d.brz _)] at hc
        exact hc
      have hmem : q ∈ ⋃ i, range (s i) := hcover.symm ▸ hq
      obtain ⟨i, r, hr⟩ := by simpa only [mem_iUnion, mem_range] using hmem
      refine mem_iUnion.mpr ⟨i, r, ?_⟩
      change Saddle.toE2 (d.flatten (g (s i r))) = x
      rw [hr, hqx]
      ext j
      fin_cases j <;> rfl
end Poincare.Manifold.kG.akl.Terminal
end
end
