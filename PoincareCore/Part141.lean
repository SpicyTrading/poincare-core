/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PoincareCore.Part134
import PoincareCore.Part132
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem zRs
    (P : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hfix : ∀ p : S1, P p = p)
    {a b : Real} (hab : a < b)
    {U : Set E2} (hU : IsOpen U) (dG1 : sphere (0 : E2) 1 ⊆ U) :
    ∃ ε : Real, 0 < ε ∧ ε < 1 ∧
      ∃ S : Set E2, IsCompact S ∧ S ⊆ U ∧
      ∃ G : Diffeomorph 𝓘(Real, Real × E2) 𝓘(Real, Real × E2)
          (Real × E2) (Real × E2) ∞,
        (∀ z, (G z).1 = z.1) ∧
        (∀ t x, t ≤ a → G (t, x) = (t, x)) ∧
        (∀ t x, x ∉ S → G (t, x) = (t, x)) ∧
        (∀ t (p : S1), G (t, (p : E2)) = (t, (p : E2))) ∧
        ∀ t x, b ≤ t → |‖x‖ - 1| < ε → G (t, P x) = (t, x) := by
  obtain ⟨ε, hε, hε1, S, hS, hSU, Φ, hΦ0, hΦ, bJO, k4d, zRt⟩ :=
    zRu P hfix hU dG1
  let β : Real → Real := fun t => Real.smoothTransition ((t - a) / (b - a))
  have hβ : ContDiff Real ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have zRv (t : Real) : β t ∈ Icc (0 : Real) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have dos (t : Real) (ht : t ≤ a) : β t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)
  have fHf (t : Real) (ht : b ≤ t) : β t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
  have hΦm : ContMDiff (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : Real × E2 => Φ z.1 z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΦ.contMDiff
  have hΦi := Poincare.Manifold.eYp Φ hΦm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦi
  let G : Diffeomorph 𝓘(Real, Real × E2) 𝓘(Real, Real × E2)
      (Real × E2) (Real × E2) ∞ := {
    toEquiv := {
      toFun := fun z => (z.1, (Φ (β z.1)).symm z.2)
      invFun := fun z => (z.1, Φ (β z.1) z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
    contMDiff_toFun := (contDiff_fst.prodMk
      (hΦi.contDiff.comp ((hβ.comp contDiff_fst).prodMk contDiff_snd))).contMDiff
    contMDiff_invFun := (contDiff_fst.prodMk
      (hΦ.comp ((hβ.comp contDiff_fst).prodMk contDiff_snd))).contMDiff }
  refine ⟨ε, hε, hε1, S, hS, hSU, G, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro t x ht
    change (t, (Φ (β t)).symm x) = (t, x)
    rw [dos t ht]
    congr 1
    apply (Φ 0).injective
    change Φ 0 ((Φ 0).symm x) = Φ 0 x
    rw [(Φ 0).apply_symm_apply, hΦ0]
  · intro t x hx
    change (t, (Φ (β t)).symm x) = (t, x)
    congr 1
    apply (Φ (β t)).injective
    change Φ (β t) ((Φ (β t)).symm x) = Φ (β t) x
    rw [(Φ (β t)).apply_symm_apply, bJO _ _ hx]
  · intro t p
    change (t, (Φ (β t)).symm p) = (t, (p : E2))
    congr 1
    apply (Φ (β t)).injective
    change Φ (β t) ((Φ (β t)).symm p) = Φ (β t) p
    rw [(Φ (β t)).apply_symm_apply, k4d _ (zRv t) p]
  · intro t x ht hx
    change (t, (Φ (β t)).symm (P x)) = (t, x)
    rw [fHf t ht]
    congr 1
    rw [← zRt x hx, (Φ 1).symm_apply_apply]
end Poincare.Manifold.kG
end
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
private abbrev z (x : E) : E × ℝ := (x, 0)
private abbrev a : E × ℝ := (0, 1)
variable (K L : SimplicialComplex ℝ E) (J : SimplicialComplex ℝ (E × ℝ))
  (q7 : ∀ s, s ∈ J.faces ↔
    (∃ t ∈ K.faces, s = t.image z) ∨ s = {a} ∨
      ∃ t ∈ L.faces, s = insert a (t.image z))
include q7
theorem abZF
    (s : Finset E) (hsc : s.card = 2) (hs : s ∉ L.faces) :
    {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t}.ncard =
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
  have he : {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t} =
      (fun t : Finset E => t.image z) ''
        {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t} := by
    ext t
    rw [mem_ofPred, gU9 K L J q7 s hsc t]
    constructor
    · intro h
      obtain ⟨u, hu, hc, hsu, he⟩ := h.resolve_right (fun h => hs h.1)
      exact ⟨u, ⟨hu, hc, hsu⟩, he.symm⟩
    · rintro ⟨u, ⟨hu, hc, hsu⟩, he⟩
      exact Or.inl ⟨u, hu, hc, hsu, he.symm⟩
  rw [he]
  apply ncard_image_of_injective
  intro s t h
  have hi : Function.Injective (z (E := E)) := fun _ _ h => congrArg Prod.fst h
  exact Finset.image_injective hi h
open Classical in
theorem rpt
    (M : SimplicialComplex ℝ E) (hdis : Disjoint L.space M.space)
    (s : Finset E) (hsc : s.card = 2)
    (hcount : {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
      if s ∈ L.faces ∨ s ∈ M.faces then 1 else 2) :
    {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t}.ncard =
      if s ∈ M.faces then 1 else 2 := by
  by_cases hs : s ∈ L.faces
  · have hsm : s ∉ M.faces := by
      intro hm
      obtain ⟨x, hx⟩ := L.nonempty_of_mem_faces hs
      exact disjoint_left.mp hdis (L.subset_space hs hx) (M.subset_space hm hx)
    rw [if_neg hsm]
    apply q7a K L J q7 s hsc
    simpa only [hs, true_or, if_true] using hcount
  · rw [abZF K L J q7 s hsc hs]
    simpa only [hs, false_or] using hcount
open Classical in
theorem abZj
    (M : SimplicialComplex ℝ E) (hdis : Disjoint L.space M.space)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces ∨ s ∈ M.faces then 1 else 2)
    (lW : ∀ v ∈ L.vertices,
      {t : Finset E | t ∈ L.faces ∧ t.card = 2 ∧ v ∈ t}.ncard = 2) :
    ∀ s ∈ J.faces, s.card = 2 →
      {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard ≤ 2 := by
  intro s hs hsc
  have rpy (u : Finset E) : (u.image z).card = u.card :=
    Finset.card_image_iff.mpr (fun _ _ _ _ h => congrArg Prod.fst h)
  have iZ8 (u : Finset E) : a ∉ u.image z := by
    rintro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact zero_ne_one (congrArg Prod.snd hx)
  rcases (q7 s).mp hs with ⟨u, hu, rfl⟩ | rfl | ⟨u, hu, rfl⟩
  · have huc : u.card = 2 := (rpy u).symm.trans hsc
    rw [rpt K L J q7 M hdis u huc
      (fq u hu huc)]
    split_ifs <;> omega
  · simp only [Finset.card_singleton] at hsc
    omega
  · have huc : u.card = 1 := by
      rw [Finset.card_insert_of_notMem (iZ8 u), rpy] at hsc
      omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp huc
    simp only [Finset.image_singleton]
    rw [q7b K L J q7, lW v hu]
end PoincareMT.aY.dO.Annuli
end
