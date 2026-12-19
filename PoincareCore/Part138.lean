/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part133
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
theorem zGX
    {a b l l₀ l₁ u₁ u₀ u : Real} (hab : a < b)
    (ezv : l ≤ l₀) (drV : l₀ < l₁) (ezw : l₁ ≤ u₁)
    (drW : u₁ < u₀) (ezx : u₀ ≤ u)
    {U : Set E2} (hU : IsOpen U)
    (f : Real × Real → E2) (hf : ContDiff Real ∞ f)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun s => f (t, s)) (Icc l u))
    (hder : ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, deriv (fun y => f (t, y)) s ≠ 0)
    (aX7 : ∀ t ∈ Icc a b, ∀ s ∈ Icc l l₁ ∪ Icc u₁ u,
      f (t, s) = f (a, s))
    (htrace : ∀ t ∈ Icc a b, ∀ s ∈ Icc l₁ u₁, f (t, s) ∈ U) :
    ∃ K O : Set E2, IsCompact K ∧ K ⊆ U ∧ IsOpen O ∧
      (fun s => f (a, s)) '' (Icc l l₀ ∪ Icc u₀ u) ⊆ O ∧ Disjoint K O ∧
      ∃ dQ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, dQ a x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
        (∀ t x, x ∉ K → dQ t x = x) ∧
        (∀ t x, x ∈ O → dQ t x = x) ∧
        ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, dQ t (f (a, s)) = f (t, s) := by
  have hmid : Icc l₁ u₁ ⊆ Icc l u :=
    Icc_subset_Icc (ezv.trans drV.le) (drW.le.trans ezx)
  have j6 : Icc l l₀ ∪ Icc u₀ u ⊆ Icc l u := by
    intro s hs
    rcases hs with hs | hs
    · exact ⟨hs.1, hs.2.trans (drV.le.trans (ezw.trans (drW.le.trans ezx)))⟩
    · exact ⟨(ezv.trans (drV.le.trans (ezw.trans drW.le))).trans hs.1, hs.2⟩
  have zGY : Icc l l₀ ∪ Icc u₀ u ⊆ Icc l l₁ ∪ Icc u₁ u := by
    intro s hs
    rcases hs with hs | hs
    · exact Or.inl ⟨hs.1, hs.2.trans drV.le⟩
    · exact Or.inr ⟨drW.le.trans hs.1, hs.2⟩
  let A := (fun s => f (a, s)) '' (Icc l l₀ ∪ Icc u₀ u)
  have hA : IsCompact A := (isCompact_Icc.union isCompact_Icc).image
    (hf.continuous.comp (continuous_const.prodMk continuous_id))
  let T := f '' (Icc a b ×ˢ Icc l₁ u₁)
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).image hf.continuous
  have hTA : Disjoint T A := by
    apply disjoint_left.mpr
    rintro x ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ ⟨v, hv, heq⟩
    have aap : s = v := hinj t ht (hmid hs) (j6 hv)
      (heq.symm.trans (aX7 t ht v (zGY hv)).symm)
    subst v
    rcases hv with hv | hv
    · exact (not_le_of_gt drV) (hs.1.trans hv.2)
    · exact (not_le_of_gt drW) (hv.1.trans hs.2)
  have hTU : T ⊆ U \ A := by
    rintro x hx
    refine ⟨?_, fun hxA => disjoint_left.mp hTA hx hxA⟩
    obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := hx
    exact htrace t ht s hs
  obtain ⟨K, hK, hTK, hKU⟩ := exists_compact_between hT (hU.sdiff hA.isClosed) hTU
  obtain ⟨oF, alb, c7N, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 2) hT.isClosed hTK (n := ⊤)
  obtain ⟨W, hW, hWc, cIi⟩ := zGW f hf hinj hder
  let V : Real × E2 → E2 := fun p => oF p.2 • W p
  have hV : ContDiff Real ∞ V := (oF.contMDiff.contDiff.comp contDiff_snd).smul hW
  have hVc : HasCompactSupport V := hWc.smul_left (f := fun p : Real × E2 => oF p.2)
  have hzero (t : Real) (x : E2) (hx : x ∉ K) : V (t, x) = 0 := by
    simp only [V, c7N x hx, zero_smul]
  have iIv (t : Real) (ht : t ∈ Icc a b) (s : Real) (hs : s ∈ Icc l u) :
      V (t, f (t, s)) = deriv (fun y => f (y, s)) t := by
    change oF (f (t, s)) • W (t, f (t, s)) = _
    rw [cIi t ht s hs]
    by_cases qtg : s ∈ Icc l₁ u₁
    · rw [alb.self_of_nhdsSet _ (show f (t, s) ∈ T from ⟨(t, s), ⟨ht, qtg⟩, rfl⟩),
        one_smul]
    · have hsend : s ∈ Icc l l₁ ∪ Icc u₁ u := by
        by_cases hleft : s ≤ l₁
        · exact Or.inl ⟨hs.1, hleft⟩
        · exact Or.inr ⟨le_of_not_ge (fun hright => qtg ⟨(lt_of_not_ge hleft).le, hright⟩), hs.2⟩
      have zGZ : deriv (fun y => f (y, s)) t = 0 :=
        ((hasDerivWithinAt_const t (Icc a b) (f (a, s))).congr_of_mem
          (fun y hy => aX7 y hy s hsend) ht).deriv_eq_zero (uniqueDiffOn_Icc hab t ht)
      rw [zGZ, smul_zero]
  obtain ⟨dQ, hi, hs, ho, hfix⟩ :=
    dr6 V hV hK hzero
  refine ⟨K, Kᶜ, hK, fun x hx => (hKU hx).1, hK.isClosed.isOpen_compl,
    (fun x hxA hxK => (hKU hxK).2 hxA), disjoint_compl_right, dQ a,
    hi a, hs a, hfix a, (fun t x hx => hfix a t x hx), ?_⟩
  intro t ht s hs
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  have zO (y : Real) : LipschitzWith L (fun x => V (y, x)) := by
    convert! hL.comp (LipschitzWith.prodMk_left y) using 1
    simp
  have abf (y : Real) : HasDerivAt (fun z => f (z, s))
      (deriv (fun z => f (z, s)) y) y :=
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y).hasDerivAt
  have heq := ODE_solution_unique zO
    (HasDerivAt.continuousOn (fun y _ => ho a (f (a, s)) y))
    (fun y _ => (ho a (f (a, s)) y).hasDerivWithinAt)
    (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun y hy => by
      change HasDerivWithinAt (fun z => f (z, s)) (V (y, f (y, s))) (Ici y) y
      rw [iIv y (Ico_subset_Icc_self hy) s hs]
      exact (abf y).hasDerivWithinAt)
    (hi a (f (a, s)))
  exact heq ht
end Poincare.Manifold.kG
end
end
