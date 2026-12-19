/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part344
import PoincareCore.Part347
import PoincareCore.Part345
import PoincareCore.Part346
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zAa
    (d : alJ M P p e) (s : eYr d)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (hsize : 2 * d.r < Real.sqrt d.scale * d.aPi)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    (bQv : Set E2) (eeE : IsOpen bQv)
    (f2V : Saddle.toE2 '' (((d.flatten ∘ g) '' (e '' agC d.r)) ∩
      {y : E3 | y 2 = inner Real (M.v : E3) (g p)}) ⊆ bQv) :
    let c := inner Real (M.v : E3) (g p)
    ∃ (δ : Real) (C K O N : Set E2) (V : Set E3),
      0 < δ ∧ δ ≤ d.delta ∧ IsCompact C ∧ C ⊆ bQv ∧ IsCompact K ∧ IsOpen O ∧
      C ⊆ O ∧ Disjoint K O ∧ IsOpen N ∧ C ⊆ N ∧ N ⊆ bQv ∧ IsOpen V ∧
      (d.flatten ∘ g) '' (e '' agC d.r) ⊆ V ∧
      (∀ t ∈ Icc (-δ) δ,
        {x : E2 | Saddle.toE3 x (c + t) ∈
          (d.flatten ∘ g) '' (e '' agC d.r)} ⊆ C) ∧
      (∀ t ∈ Icc (-δ) δ, ∀ x, Saddle.toE3 x (c + t) ∈ V → x ∈ C) ∧
      (∀ t ∈ Icc (-δ) δ, d.A (c + t) \ C = d.A c \ C) ∧
      (∀ t ∈ Icc (-δ) δ, d.A (c + t) ∩ N = d.B (c + t) ∩ N) ∧
      ∃ Psi : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Psi 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Psi z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Psi z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Psi t x = x) ∧
        (∀ t x, x ∈ O → Psi t x = x) ∧
        ∀ t ∈ Icc (-δ) δ, Psi t '' (d.B c \ C) = d.B (c + t) \ C := by
  classical
  let c := inner Real (M.v : E3) (g p)
  let J := bjE d
  let D := cKS d
  let G := qrC d
  let gc : S2 → E3 := fun q => J (g q)
  let h : S2 → Real := fun q => inner Real (M.v : E3) (d.aa7 q)
  obtain ⟨E, qrD, hE0, hEp, hE, hEi, bWQ, mp6, zDa⟩ :=
    zCE d hsize zF
  obtain ⟨hh, hcenter, _, hunique, hconnected⟩ :=
    qro d zF
  change h (d.ap8 0) = c at hcenter
  have zDb (x : E2) (hx : x ∈ E.source) :
      h (E x) = h (d.ap8 0) - x 0 ^ 2 + x 1 ^ 2 := by
    rw [hcenter]
    exact zDa x hx
  have bgb (q : S2) : G q 2 = 1 * (h q - h (d.ap8 0)) := by
    change bjE d (d.aa7 q) 2 = _
    rw [f25, one_mul, hcenter]
  obtain ⟨U, hU, zDc, zDd⟩ :=
    Saddle.Nested.mpC hg.contMDiff.continuous
      hg.isEmbedding.injective
      d.aa7 J d.iO d.r_pos.le hsize d.eeR
      d.dsa d.matching
  have hgr : range gc = J '' range g := by
    simp only [gc, ← Function.comp_def, range_comp]
  have agh : (G '' sphere (0 : E3) 1) ∩ U = range gc ∩ U := by
    rw [hgr]
    exact zDd.symm
  have hQU : gc '' (e '' agC d.r) ⊆ U := by
    simpa only [gc, image_image, Function.comp_apply] using zDc
  have hQN : Saddle.toE2 '' (((D ∘ gc) '' (e '' agC d.r)) ∩
      {y : E3 | y 2 = 0}) ⊆ bQv := by
    rintro _ ⟨_, ⟨⟨q, hq, rfl⟩, a9a⟩, rfl⟩
    have zDe : d.flatten (g q) 2 = c := by
      change cKS d (bjE d (g q)) 2 = 0 at a9a
      rw [eYs, f25] at a9a
      change d.frame (d.D (g q)) 2 = c
      rw [d.bjF]
      exact sub_eq_zero.mp a9a
    have r8 : Saddle.toE2 ((D ∘ gc) q) = Saddle.toE2 (d.flatten (g q)) := by
      change Saddle.toE2 (cKS d (bjE d (g q))) = _
      rw [eYs, zC3]
      rfl
    rw [r8]
    exact f2V ⟨d.flatten (g q), ⟨⟨q, hq, rfl⟩, zDe⟩, rfl⟩
  have hmatch (x : E2) (hx : x ∈ agC d.r) :
      G (E x) = gc (e (Real.sqrt 1 • x)) := by
    change J (d.aa7 (E x)) = J (g (e (Real.sqrt 1 • x)))
    simpa only [Real.sqrt_one, one_smul] using congrArg J (mp6 x (qrD hx))
  obtain ⟨δ, C, K, O, N, V, hδ, zDf, hC, eeF, hK, hO, hCO, hKO,
      hN, hCN, f2W, hV, hQV, cip, hVC, hsource, iG4,
      Psi, bWb, aMq, iG5, hfix, eYi, aJy⟩ :=
    Saddle.Nested.zyl G D
      (mqB d)
      (zC5 d s.qqW)
      hh hunique hconnected E hE0 hEp hE hEi zDb d.r_pos (by norm_num : (0 : Real) < 1)
      qrD bgb gc (J.continuous.comp hg.contMDiff.continuous)
      (J.injective.comp hg.isEmbedding.injective) e hmatch
      hU agh (by simpa only [Real.sqrt_one, one_mul] using hQU)
      d.strips d.a s.eYw s.eYx d.b s.qqV s.iHJ
      (by simpa only [Real.sqrt_one, one_mul] using s.qqX)
      d.avI
      (fun i z hz => mqA d s i
        ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
      (fun i z hz => qp0 d s i z
        (mqA d s i
          ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩))
      (fun i x hx t ht => qp1 d s i x hx t
        (Ioo_subset_Icc_self ht))
      (j50 d)
      (fun t ht => by
        simpa only [Real.sqrt_one, one_mul, D, gc, J, Function.comp_def] using
          zzo d s t ht)
      bQv eeE (by simpa only [Real.sqrt_one, one_mul] using hQN)
  simp only [Real.sqrt_one, one_mul] at hQV cip
  have f3k (t : Real) : {x : E2 | Saddle.toE3 x t ∈ range (D ∘ gc)} = d.A (c + t) :=
    zC6 d t
  have qrE (t : Real) :
      {x : E2 | Saddle.toE3 x t ∈ (G.trans D) '' sphere (0 : E3) 1} = d.B (c + t) :=
    zC7 d t
  have aUu (t : Real) (ht : t ∈ Icc (-δ) δ) : d.A (c + t) \ C = d.A c \ C := by
    have H := hsource t ht
    change {x : E2 | Saddle.toE3 x t ∈ range (D ∘ gc)} \ C =
      {x : E2 | Saddle.toE3 x 0 ∈ range (D ∘ gc)} \ C at H
    simpa only [f3k, add_zero] using H
  have zDg (t : Real) (ht : t ∈ Icc (-δ) δ) :
      d.A (c + t) ∩ N = d.B (c + t) ∩ N := by
    have H := iG4 t ht
    change {x : E2 | Saddle.toE3 x t ∈ range (D ∘ gc)} ∩ N =
      {x : E2 | Saddle.toE3 x t ∈ (G.trans D) '' sphere (0 : E3) 1} ∩ N at H
    simpa only [f3k, qrE] using H
  have qoh (t : Real) (ht : t ∈ Icc (-δ) δ) :
      Psi t '' (d.B c \ C) = d.B (c + t) \ C := by
    have H := aJy t ht
    change Psi t '' ({x : E2 | Saddle.toE3 x 0 ∈ (G.trans D) '' sphere (0 : E3) 1} \ C) =
      {x : E2 | Saddle.toE3 x t ∈ (G.trans D) '' sphere (0 : E3) 1} \ C at H
    simpa only [qrE, add_zero] using H
  let Z := d.frame.symm.trans J
  have zDh (q : S2) : Z (d.flatten (g q)) = (D ∘ gc) q := by
    change J (d.frame.symm (d.frame (d.D (g q)))) =
      cKS d (bjE d (g q))
    rw [Diffeomorph.symm_apply_apply, eYs]
  have zDi (x : E2) (t : Real) : Z (Saddle.toE3 x (c + t)) = Saddle.toE3 x t := by
    exact (iHP d _ x t).mpr
      (d.frame.apply_symm_apply (Saddle.toE3 x (c + t)))
  have qrF : (d.flatten ∘ g) '' (e '' agC d.r) ⊆ Z ⁻¹' V := by
    rintro _ ⟨q, hq, rfl⟩
    change Z (d.flatten (g q)) ∈ V
    rw [zDh]
    exact hQV ⟨q, hq, rfl⟩
  have qrG (t : Real) (ht : t ∈ Icc (-δ) δ) (x : E2)
      (hx : Saddle.toE3 x (c + t) ∈ Z ⁻¹' V) : x ∈ C := by
    apply hVC t ht x
    change Z (Saddle.toE3 x (c + t)) ∈ V at hx
    rwa [zDi] at hx
  exact ⟨δ, C, K, O, N, Z ⁻¹' V, hδ, zDf, hC, eeF, hK, hO, hCO, hKO,
    hN, hCN, f2W, hV.preimage Z.continuous, qrF,
    fun t ht x hx => qrG t ht x (qrF hx), qrG,
    aUu, zDg, Psi, bWb, aMq, iG5, hfix, eYi, qoh⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
private theorem rqz {aJY aYs u : ℝ}
    (hm : 0 < aJY) (hp : 0 < aYs) (hsum : aJY + aYs < 64)
    (hu : -aJY ≤ u ∧ u ≤ aYs) (theta : ℝ) :
    (theta : C0) - (u : C0) = theta ↔ u = 0 := by
  have huI : u ∈ Ico (-aJY) (-aJY + 4 * 16) := by
    exact ⟨hu.1, by linarith [hu.2]⟩
  have hzI : (0 : ℝ) ∈ Ico (-aJY) (-aJY + 4 * 16) := by
    constructor <;> linarith
  constructor
  · intro h
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico huI hzI).mp
    have hu0 : (u : C0) = 0 := sub_eq_self.mp h
    simpa using hu0
  · rintro rfl
    simp
private theorem ab2g {aJY aYs u theta alpha : ℝ}
    (hm : 0 < aJY) (hu : -aJY ≤ u ∧ u ≤ aYs)
    (aeB : aYs < theta - alpha) (aec : aJY < 64 - (theta - alpha)) :
    (theta : C0) - (u : C0) ∈ AddCircle.nV (4 * 16) alpha theta ↔ 0 ≤ u := by
  have huI : theta - u ∈ Ico alpha (alpha + 4 * (16 : ℝ)) := by
    constructor <;> linarith [hu.1, hu.2]
  constructor
  · rintro ⟨t, ht, htu⟩
    have htI : t ∈ Ico alpha (alpha + 4 * (16 : ℝ)) := by
      exact ⟨ht.1, by linarith [ht.2]⟩
    rw [← AddCircle.coe_sub] at htu
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico htI huI).mp htu
    linarith [ht.2]
  · intro h
    exact ⟨theta - u, ⟨by linarith [hu.2], by linarith⟩, AddCircle.coe_sub _ _ _⟩
theorem uY.ab2f {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {j : V2 → X0} (P : uY e R j)
    (hR : IsCompact R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X0) ⁻¹' P.acw))
    {U : Set X0} (hU : IsOpen U) (hSU : P.wR ⊆ U)
    (theta : ℝ) {f : X0 → ℝ} (hf : ContinuousOn f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (zW : ∀ x ∈ U, rG phi x = (theta : C0) - (f x : C0))
    (hpos : ∀ x ∈ U, x ∈ interior R ↔ 0 < f x)
    (hzero : ∀ x ∈ U, x ∈ frontier R ↔ f x = 0)
    {aJY aYs : ℝ} (hm : 0 < aJY) (hp : 0 < aYs)
    (hsum : aJY + aYs < 64)
    (hbound : ∀ x ∈ U, -aJY ≤ f x ∧ f x ≤ aYs) :
    ∃ (G : C(unitInterval × X0, X0)) (N : Set X0),
      IsCompact N ∧ j3 e N ∧ P.wR ⊆ interior N ∧ N ⊆ U ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior N → G (t, x) = q5 phi x) ∧
      (fun x => (Q0 (G (1, x))).2) ⁻¹' {(theta : C0)} =
        (rG phi ⁻¹' {(theta : C0)} \ P.acw) ∪ P.agy ∧
      (∀ c : C0, c ∉ AddCircle.nV (4 * 16) (theta - aYs) (theta + aJY) →
        ∀ t : unitInterval, (fun x => (Q0 (G (t, x))).2) ⁻¹' {c} =
          rG phi ⁻¹' {c}) ∧
      (∀ alpha : ℝ, aYs < theta - alpha → aJY < 64 - (theta - alpha) →
        R = rG phi ⁻¹' AddCircle.nV (4 * 16) alpha theta →
        (fun x => (Q0 (G (1, x))).2) ⁻¹' AddCircle.nV (4 * 16) alpha theta =
          P.vY) ∧
      let g : C(X0, X0) := ⟨fun x => G (1, x),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      aa8 e d
        (acD (Fin 0) (Fin 3) L0 (bda g)) ∧
        Nonempty (phi.HomotopyRel (bda g) B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel (bda g) B0) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  obtain ⟨A, hA, hSA, hAU, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have heA : j3 e A := ⟨he.cover, he.compatible, hA.isClosed, kF⟩
  let r := max aJY aYs
  have hr : 0 < r := lt_of_lt_of_le hm (le_max_left _ _)
  have aDS (x : X0) (hx : x ∈ U) : |f x| ≤ r := by
    apply abs_le.mpr
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans (hbound x hx).1
    · exact (hbound x hx).2.trans (le_max_right _ _)
  obtain ⟨a0, i0o, ha0, m9J, m9K, i0p⟩ :=
    he.rqy hR heA hA hU hAU hf asx
      (fun x hx => hpos x (hAU hx)) (fun x hx => hzero x (hAU hx))
      hr (fun x hx => aDS x (hAU hx))
  obtain ⟨b0, N, hN, heN, hSN, hNA, iqm, hb0, m9L, _, _, m9M, m9N⟩ :=
    P.rqj hR he hopen isOpen_interior hSA i0o ha0
      (fun x => (i0p x).2.1) (fun x => (i0p x).1) hr m9K
  let clip : ℝ → ℝ := fun u => min aYs (max (-aJY) u)
  have cdp (u : ℝ) (hu : -aJY ≤ u ∧ u ≤ aYs) : clip u = u := by
    simp only [clip, max_eq_right hu.1, min_eq_right hu.2]
  have cWX (u : ℝ) : -aJY ≤ clip u ∧ clip u ≤ aYs := by
    exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have dhX (u : ℝ) : 0 < clip u ↔ 0 < u := by
    simp only [clip, lt_min_iff, lt_max_iff, hp, true_and,
      not_lt.mpr (neg_nonpos.mpr hm.le), false_or]
  have cdq (u : ℝ) : clip u < 0 ↔ u < 0 := by
    simp only [clip, min_lt_iff, max_lt_iff, not_lt.mpr hp.le, false_or,
      neg_lt_zero.mpr hm, true_and]
  have dhY (u : ℝ) : clip u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hnp : ¬ 0 < u := fun hu => (dhX u).mpr hu |>.ne' h
      have hnn : ¬ u < 0 := fun hu => (cdq u).mpr hu |>.ne h
      linarith
    · rintro rfl
      exact cdp 0 ⟨by linarith, hp.le⟩
  let a : X0 → ℝ := clip ∘ a0
  let b : X0 → ℝ := clip ∘ b0
  have hac : Continuous a := continuous_const.min (continuous_const.max i0o)
  have hbc : Continuous b := continuous_const.min (continuous_const.max iqm)
  have ha (i : ι) : k7 (a ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 aYs) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-aJY))
        (e i).open_target).max (ha0 i))
  have hb (i : ι) : k7 (b ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 aYs) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-aJY))
        (e i).open_target).max (hb0 i))
  have haf : EqOn a f A := by
    intro x hx
    change clip (a0 x) = f x
    rw [m9J hx]
    exact cdp _ (hbound x (hAU hx))
  have aHQ (x : X0) : -aJY ≤ a x ∧ a x ≤ aYs := cWX (a0 x)
  have e1a (x : X0) : -aJY ≤ b x ∧ b x ≤ aYs := cWX (b0 x)
  have hba : EqOn b a (interior N)ᶜ := fun _ hx => congrArg clip (m9L hx)
  have bl4 (x : X0) : x ∉ P.vY ↔ b x < 0 :=
    (m9M x).trans (cdq (b0 x)).symm
  have aDA : b ⁻¹' {0} = (frontier R \ P.acw) ∪ P.agy := by
    ext x
    exact (dhY (b0 x)).trans (Set.ext_iff.mp m9N x)
  let w : C(X0, ℝ) := ⟨fun x => a x - b x, hac.sub hbc⟩
  have hw (i : ι) : k7 (w ∘ (e i).symm) (e i).target :=
    ((ha i).add (hb i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  have ara (x : X0) (hx : x ∉ interior N) : w x = 0 := sub_eq_zero.mpr (hba hx).symm
  obtain ⟨G, eis, aoQ, a7m, i0q, dh4⟩ :=
    jw.rpI hd F w hw ara
  have hNU : N ⊆ U := hNA.trans (interior_subset.trans hAU)
  have hnormal (x : X0) (hx : x ∈ interior N) : (Q0 (G (1, x))).2 = (theta : C0) - (b x : C0) := by
    have hxA : x ∈ A := interior_subset (hNA (interior_subset hx))
    rw [i0q, zW x (hAU hxA)]
    change (theta : C0) - (f x : C0) + ((a x - b x : ℝ) : C0) = _
    rw [← haf hxA, AddCircle.coe_sub]
    abel
  have htime (t : unitInterval) (x : X0) (hx : x ∈ interior N) :
      (Q0 (G (t, x))).2 ∈ AddCircle.nV (4 * 16) (theta - aYs) (theta + aJY) := by
    let u := (1 - (t : ℝ)) * a x + (t : ℝ) * b x
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have fSA := aHQ x
    have m9O := e1a x
    have hu : -aJY ≤ u ∧ u ≤ aYs := by
      dsimp only [u]
      constructor
      · nlinarith [mul_nonneg ht1 (show 0 ≤ a x + aJY by linarith),
          mul_nonneg ht0 (show 0 ≤ b x + aJY by linarith)]
      · nlinarith [mul_nonneg ht1 (sub_nonneg.mpr fSA.2),
          mul_nonneg ht0 (sub_nonneg.mpr m9O.2)]
    refine ⟨theta - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
    rw [eis, fyi]
    change ((theta - u : ℝ) : C0) = rG phi x + (((t : ℝ) * (a x - b x) : ℝ) : C0)
    have hxA : x ∈ A := interior_subset (hNA (interior_subset hx))
    rw [zW x (hAU hxA), ← haf hxA, ← AddCircle.coe_sub, ← AddCircle.coe_add]
    congr 1
    dsimp only [u]
    ring
  have hUC : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR :=
    P.b7A.symm.subset.trans sdiff_subset
  refine ⟨G, N, hN, heN, hSN, hNU, aoQ, a7m, ?_, ?_, ?_, dh4⟩
  · ext x
    change (Q0 (G (1, x))).2 = (theta : C0) ↔
      (rG phi x = (theta : C0) ∧ x ∉ P.acw) ∨ x ∈ P.agy
    by_cases hx : x ∈ interior N
    · rw [hnormal x hx, rqz hm hp hsum (e1a x)]
      have hxU := hNU (interior_subset hx)
      have aCe : x ∈ frontier R ↔ rG phi x = (theta : C0) := by
        rw [zW x hxU, rqz hm hp hsum (hbound x hxU)]
        exact hzero x hxU
      have hz : b x = 0 ↔ (x ∈ frontier R ∧ x ∉ P.acw) ∨ x ∈ P.agy :=
        Set.ext_iff.mp aDA x
      exact hz.trans (or_congr (and_congr aCe Iff.rfl) Iff.rfl)
    · rw [a7m 1 x hx]
      have bcT : x ∉ P.acw := fun h => hx (hSN (hUC h))
      have arW : x ∉ P.agy := fun h => hx (hSN (hEC h))
      change rG phi x = (theta : C0) ↔ _
      simp only [bcT, arW, not_false_eq_true, and_true, or_false]
  · intro c hc t
    ext x
    change (Q0 (G (t, x))).2 = c ↔ rG phi x = c
    by_cases hx : x ∈ interior N
    · have hnew := htime t x hx
      have hold := htime 0 x hx
      rw [aoQ] at hold
      exact iff_of_false (fun h => hc (h ▸ hnew)) (fun h => hc (h ▸ hold))
    · rw [a7m t x hx]
      rfl
  · intro alpha o8 eHC csn
    ext x
    change (Q0 (G (1, x))).2 ∈ AddCircle.nV (4 * 16) alpha theta ↔ x ∈ P.vY
    by_cases hx : x ∈ interior N
    · rw [hnormal x hx, ab2g hm (e1a x) o8 eHC]
      constructor
      · intro h
        by_contra hn
        exact (not_lt_of_ge h) ((bl4 x).mp hn)
      · exact fun h => le_of_not_gt (fun hn => (bl4 x).mpr hn h)
    · rw [a7m 1 x hx]
      change rG phi x ∈ AddCircle.nV (4 * 16) alpha theta ↔
        x ∈ R \ P.acw
      exact (Set.ext_iff.mp csn x).symm.trans
        (and_iff_left (fun h => hx (hSN (hUC h)))).symm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab5j
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (hI : alo e R)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (aJO : ∀ side : Bool,
      let N := R ∩ aau phi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    (bUb : ∀ s ∈ ({a, b} : Set ℝ),
      ∀ x : ↥(R ∩ aau phi ⁻¹' {(s : C0)}),
        Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(R ∩ aau phi ⁻¹' {(s : C0)}), X0)) x))
    {theta : ℝ} (lX : theta ∈ ({a, b} : Set ℝ))
    {S : Set X0} (hSne : S.Nonempty)
    (hS : S ⊆ R ∩ aau phi ⁻¹' {(theta : C0)})
    (xO : ∀ x ∈ S, connectedComponentIn
      (R ∩ aau phi ⁻¹' {(theta : C0)}) x = S)
    (lW : Disjoint S (frontier R)) (sph : oG e S) :
    ∃ (psi : C(H0, H0)) (K : Set X0) (G : C(unitInterval × X0, X0)),
      IsCompact K ∧ K ⊆ interior R ∧ S ⊆ interior K ∧
      (∃ SK : Set X0, Nonempty (adW e K SK)) ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior K →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).1.2 = (Q0 (q5 phi x)).1.2) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty ((q5 phi).HomotopyRel
        (q5 psi) (interior R)ᶜ) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      Disjoint S (R ∩ aau psi ⁻¹' {(theta : C0)}) ∧
      Disjoint ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
        (R ∩ aau phi ⁻¹' {(b : C0)})) (frontier K) ∧
      (∀ s ∈ ({a, b} : Set ℝ),
        R ∩ aau psi ⁻¹' {(s : C0)} =
          (R ∩ aau phi ⁻¹' {(s : C0)}) \ K) ∧
      (∀ side : Bool,
        let N := R ∩ aau psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b)
        j3 e N ∧ frontier N = (N ∩ frontier R) ∪
          ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
            (R ∩ aau psi ⁻¹' {(b : C0)})) ∧
        ∀ s ∈ ({a, b} : Set ℝ),
          ∃ hSN : R ∩ aau psi ⁻¹' {(s : C0)} ⊆ N,
            ∀ x, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
      ∀ s ∈ ({a, b} : Set ℝ),
        let P := R ∩ aau psi ⁻¹' {(s : C0)}
        ∃ hsub : P ⊆ R ∩ aau phi ⁻¹' {(s : C0)},
          (∀ x, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hsub) x)) ∧
          ∀ x : P,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) ∧
            Function.Injective (FundamentalGroup.map
              (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X0)) x) := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hR : IsCompact R :=
    a09.of_isClosed_subset hI.1.closed (subset_univ _)
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := ⟨(ha.trans hab).le, by linarith⟩
  obtain ⟨other, hpair, fx9⟩ : ∃ other : C0,
      (((theta : C0) = (a : C0) ∧ other = (b : C0)) ∨
        ((theta : C0) = (b : C0) ∧ other = (a : C0))) ∧
      frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) =
        ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩
          frontier R) ∪
          ((R ∩ aau phi ⁻¹' {(theta : C0)}) ∪
            (R ∩ aau phi ⁻¹' {other})) := by
    rcases lX with rfl | rfl
    · exact ⟨(b : C0), Or.inl ⟨rfl, rfl⟩, (aJO false).2⟩
    · exact ⟨(a : C0), Or.inr ⟨rfl, rfl⟩, by
        simpa only [Bool.false_eq_true, if_false, union_comm] using (aJO false).2⟩
  obtain ⟨D, K, SK, _, ⟨ball⟩, _, hK, hKR, _, hSK, _, _, lower, upper,
      jG, horder, j4, dvm, cMX, fq⟩ :=
    ab5g e phi hI ha hab hb hpair
      (aJO false).1 fx9 hSne hS xO lW sph isOpen_univ (subset_univ S)
  have dvn (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      (s : C0) ∉ AddCircle.nV p lower upper := by
    rintro ⟨z, hz, hzs⟩
    have hzI : z ∈ Ico (0 : ℝ) (0 + p) :=
      ⟨(jG.trans_le hz.1).le, by linarith [hz.2]⟩
    rcases hs with rfl | rfl
    · exact dvm (((AddCircle.coe_eq_coe_iff_of_mem_Ico hzI haI).mp hzs) ▸ hz)
    · exact cMX (((AddCircle.coe_eq_coe_iff_of_mem_Ico hzI hbI).mp hzs) ▸ hz)
  obtain ⟨psi, G, hzero, hone, nT, hnormal, jU, aad, aXE, auY, hq, hq2,
      hrange, aQt⟩ := jw.ab5r hd F ball
    lower upper jG horder j4
    (by intro x hx; rw [← fq]; exact mem_image_of_mem _ hx)
  have gcY (x : X0) (hx : x ∉ K) :
      q5 psi x = q5 phi x :=
    (hone x).symm.trans (nT 1 x (fun hi => hx (interior_subset hi)))
  have kO (x : X0) (hx : x ∈ K) :
      aau psi x ≠ (a : C0) ∧
        aau psi x ≠ (b : C0) :=
    ⟨fun h => dvn a (Or.inl rfl) (h ▸ hrange x hx),
      fun h => dvn b (Or.inr rfl) (h ▸ hrange x hx)⟩
  have ana (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      R ∩ aau psi ⁻¹' {(s : C0)} =
        (R ∩ aau phi ⁻¹' {(s : C0)}) \ K := by
    rw [aQt (s : C0) (dvn s hs)]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have aHS (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      Disjoint (R ∩ aau phi ⁻¹' {(s : C0)}) (frontier K) := by
    apply disjoint_left.mpr
    intro x hx hxK
    rw [ball.frontier_eq] at hxK
    have cVE : aau phi x ∈ AddCircle.nV p lower upper := by
      rw [← fq]
      exact mem_image_of_mem _ hxK
    exact dvn s hs (hx.2 ▸ cVE)
  have c5X (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      ∀ x : ↥(R ∩ aau psi ⁻¹' {(s : C0)}),
        Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(R ∩ aau psi ⁻¹' {(s : C0)}), X0)) x) := by
    rw [ana s hs]
    exact FundamentalGroup.m8L
      hK.isClosed (aHS s hs) (fun x => bUb s hs x)
  have cMc {P T : Set X0} (hPT : P ⊆ T)
      (hinj : ∀ x : P, Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X0)) x)) :
      ∀ x : P, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hPT) x) := by
    intro x
    have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X0)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X0)).comp
          (ContinuousMap.inclusion hPT) := rfl
    have h := hinj x
    rw [heq, FundamentalGroup.map_comp] at h
    exact Function.Injective.of_comp h
  have naJ := ab5m phi psi
    hR ha hab (by simpa only [zero_add] using hb) aJO hK.isClosed hKR gcY kO
  refine ⟨psi, K, G, hK, hKR, hSK, ⟨SK, ⟨ball⟩⟩, hzero, hone, nT, hnormal, jU,
    aad, aXE, auY, ?_, hq, hq2, ?_, ?_, ana, ?_, ?_⟩
  · exact ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hzero
      map_one_left := hone
      prop' := by
        intro t x hx
        exact nT t x (fun hi => hx (hKR (interior_subset hi))) }⟩
  · rw [ana theta lX]
    exact disjoint_left.mpr fun x hx hy => hy.2 (interior_subset (hSK hx))
  · exact disjoint_union_left.mpr ⟨aHS a (Or.inl rfl), aHS b (Or.inr rfl)⟩
  · intro side
    obtain ⟨he, hf⟩ := naJ side
    refine ⟨he, hf, ?_⟩
    intro s hs
    have hSN : R ∩ aau psi ⁻¹' {(s : C0)} ⊆
        R ∩ aau psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b) := by
      intro x hx
      apply he.closed.frontier_subset
      rw [hf]
      apply Or.inr
      rcases hs with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    exact ⟨hSN, cMc hSN (c5X s hs)⟩
  · intro s hs
    have hsub : R ∩ aau psi ⁻¹' {(s : C0)} ⊆
        R ∩ aau phi ⁻¹' {(s : C0)} := by
      rw [ana s hs]
      exact sdiff_subset
    have hi := cMc hsub (c5X s hs)
    exact ⟨hsub, hi, fun x => ⟨cMc inter_subset_left (c5X s hs) x,
      c5X s hs x⟩⟩
end PoincareMT.aY
end
