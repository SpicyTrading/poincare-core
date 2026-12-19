/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part233
import PoincareCore.Part234
local notation:max "Qa" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
theorem zPF
    {v : E3} (hv : ‖v‖ = 1)
    (A : Fin 2 → (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (a8Y : Disjoint (A 0 '' sphere (0 : Hemisphere.Plane v) 1) (A 1 '' sphere 0 1)) :
    ∃ σ : Equiv.Perm (Fin 2),
      A (σ 1) '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A (σ 0) '' ball 0 1 ∨
        Disjoint (A (σ 1) '' closedBall (0 : Hemisphere.Plane v) 1) (A (σ 0) '' closedBall 0 1) := by
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro hz; simp [hz] at hv)).repr
  let : Nontrivial (Hemisphere.Plane v) := Module.nontrivial_of_finrank_pos
    (R := Real) (by rw [J.toLinearEquiv.finrank_eq]; norm_num)
  have hdim : 1 < Module.rank Real (Hemisphere.Plane v) := by
    rw [← Module.finrank_eq_rank, J.toLinearEquiv.finrank_eq]
    norm_num
  rcases (A 0).toHomeomorph.f26 (A 1).toHomeomorph hdim a8Y
    with hd | h01 | h10
  · exact ⟨Equiv.refl _, Or.inr hd.symm⟩
  · refine ⟨Equiv.swap 0 1, Or.inl ?_⟩
    change A 0 '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A 1 '' ball 0 1 at h01
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using h01
  · exact ⟨Equiv.refl _, Or.inl h10⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
def reflected (D : adw v g B) :
    adw v (fun p => arS D.avY (g p)) ∅ where
  chart := D.chart
  source := D.source
  smooth := D.smooth
  bru := D.bru
  avY := D.avY
  center := -D.center
  scale := -D.scale
  aIq := neg_ne_zero.mpr D.aIq
  aBK := D.aBK
  parametrization := fun x => arS D.avY (D.parametrization x)
  da6 := by
    have h := (arS D.avY).contMDiff.comp D.da6.contMDiff
    exact contMDiff_iff_contDiff.mp h
  iJx := (arS D.avY).injective.comp D.iJx
  iJy := by
    intro x
    let R := arS D.avY
    have hchain := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 3) (I'' := 𝓡 3) x
      (R.contMDiff.mdifferentiable (by simp) _)
      (D.da6.contMDiff.mdifferentiable (by simp) x)
    have hinj := (R.mfderivToContinuousLinearEquiv (by simp) (D.parametrization x)).injective.comp
      (show Injective (mfderiv (𝓡 2) (𝓡 3) D.parametrization x) by
        rw [mfderiv_eq_fderiv]
        exact D.iJy x)
    change Injective ((mfderiv (𝓡 3) (𝓡 3) R (D.parametrization x)).comp
      (mfderiv (𝓡 2) (𝓡 3) D.parametrization x)) at hinj
    rw [← hchain] at hinj
    rw [mfderiv_eq_fderiv] at hinj
    exact hinj
  bGJ := fun x hx => congrArg (arS D.avY) (D.bGJ x hx)
  dWK := by
    intro x hx
    rw [aWU, D.dWK x hx]
  range_eq := by
    change (arS D.avY ∘ D.parametrization) '' closedBall (0 : E2) 1 = _
    rw [image_comp, D.range_eq]
    exact fC4 D.avY D.center D.scale
      D.aIq D.aBK _
  gN5 := by simp
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
namespace Reverse
theorem qzx
    {v : E3} (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hbound : ∀ y ∈ L '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1)
    {y : E3} (agL : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' sphere 0 1) :
    y ∉ L '' ball (0 : E3) 1 := by
  intro hy
  have r8 := mvI A L.toHomeomorph hbound hy
  obtain ⟨x, hx, hxy⟩ := r8
  obtain ⟨z, hz, hzy⟩ := agL
  have hxz : x = z := A.injective (hxy.trans hzy.symm)
  rw [hxz] at hx
  exact (ne_of_lt (mem_ball_zero_iff.mp hx)) (mem_sphere_zero_iff_norm.mp hz)
end Reverse
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zUn
    (B L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ayM)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ay8))
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (lP : g '' closedBall (0 : E2) 1 = S.aKt '' closedBall 0 1)
    (bBg : g '' closedBall (0 : E2) r ⊆ range S.ayM)
    (dfp : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    (nZ : (L '' sphere (0 : E3) 1) ∩ range S.ayM = g '' closedBall (0 : E2) r)
    (hbound : ∀ y ∈ L '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' closedBall 0 1 ∧
      |inner Real v y - (c - S.a)| ≤ 2 * S.s) :
    L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 := by
  have bBh := Reverse.qzy S.A B L
    (S.aKt '' closedBall 0 1) ((fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1))
    (c - S.a) (2 * S.s) (hB.trans S.ez2)
    (by rw [← lP]; exact (image_mono (closedBall_subset_closedBall hr.le)).trans dfp)
    hbound (by
      rintro y ⟨p, _, rfl⟩ r8 hh
      apply S.j8A (mem_range_self p) r8
      obtain ⟨hl, hu⟩ := abs_le.mp hh
      exact abs_le.mpr ⟨by linarith [S.ccG, S.a_pos],
        by linarith [S.ccG, S.a_pos]⟩)
  have mwR : L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 ∨
      (B '' closedBall (0 : E3) 1) ∩ (L '' closedBall (0 : E3) 1) =
        g '' closedBall (0 : E2) r := by
    simpa only [hB, inter_comm (range S.ayM), nZ] using bBh
  obtain ⟨q0, hq0⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2))).mpr
    (show (0 : Real) ≤ 1 by norm_num)
  let q : S1 := ⟨q0, hq0⟩
  let line : Real → E3 := fun t => (c + t) • v + (S.γ q : E3)
  let C := line '' Ioo (-S.a + S.s) S.a
  have htop : -S.a + S.s ∈ Ioo (-S.ε) S.ε :=
    ⟨by linarith [S.bgd, S.s_pos, S.a_pos],
      by linarith [S.bgd, S.ccG, S.a_pos]⟩
  have edf : line (-S.a + S.s) ∈ g '' closedBall (0 : E2) 1 := by
    rw [lP]
    change (c + (-S.a + S.s)) • v + (S.γ q : E3) ∈ _
    rw [← S.cylinder q _ htop]
    exact (S.j8C q htop).mpr
      ⟨by linarith [S.s_pos], le_rfl⟩
  have a4g : line (-S.a + S.s) ∈ closure C := by
    have hc : Continuous line := (continuous_const.add continuous_id).smul continuous_const
      |>.add continuous_const
    apply hc.continuousWithinAt.mem_closure_image
    rw [closure_Ioo (by linarith [S.ccG, S.a_pos] : -S.a + S.s ≠ S.a)]
    exact ⟨le_rfl, by linarith [S.ccG, S.a_pos]⟩
  apply Reverse.qzz B L g hg hgi hgd hr
    (hB.symm ▸ bBg) dfp mwR edf a4g
  · rintro y ⟨t, ht, rfl⟩
    have hte : t ∈ Ioo (-S.ε) S.ε :=
      ⟨htop.1.trans ht.1, by linarith [ht.2, S.bgd, S.a_pos]⟩
    change line t ∉ B '' closedBall (0 : E3) 1
    rw [show line t = S.D (f (S.T (q, t))) from (S.cylinder q t hte).symm]
    exact S.qzA B hB kO q ht.1 ht.2.le
  · rintro y ⟨t, _, rfl⟩
    apply Reverse.qzx S.A L
      (fun y hy => (hbound y hy).1)
    have hc : S.γ q ∈ S.A '' sphere (0 : Hemisphere.Plane v) 1 := by
      rw [S.dGY]
      exact mem_range_self q
    simpa [line, Hemisphere.Plane,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero] using hc
  · exact ⟨v, mem_sphere_zero_iff_norm.mpr S.avY⟩
theorem zUo
    (B L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ay8)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ayM))
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (lP : g '' closedBall (0 : E2) 1 = S.aKs '' closedBall 0 1)
    (bBg : g '' closedBall (0 : E2) r ⊆ range S.ay8)
    (dfp : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    (nZ : (L '' sphere (0 : E3) 1) ∩ range S.ay8 = g '' closedBall (0 : E2) r)
    (hbound : ∀ y ∈ L '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' closedBall 0 1 ∧
      |inner Real v y - (c + S.a)| ≤ 2 * S.s) :
    L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 := by
  have bBh := Reverse.qzy S.A B L
    (S.aKs '' closedBall 0 1) ((fun p => S.D (f p)) '' (S.apw '' closedBall 0 1))
    (c + S.a) (2 * S.s) (hB.trans S.ez3)
    (by rw [← lP]; exact (image_mono (closedBall_subset_closedBall hr.le)).trans dfp)
    hbound (by
      rintro y ⟨p, _, rfl⟩ r8 hh
      apply S.j8A (mem_range_self p) r8
      obtain ⟨hl, hu⟩ := abs_le.mp hh
      exact abs_le.mpr ⟨by linarith [S.ccG, S.a_pos],
        by linarith [S.ccG, S.a_pos]⟩)
  have mwR : L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 ∨
      (B '' closedBall (0 : E3) 1) ∩ (L '' closedBall (0 : E3) 1) =
        g '' closedBall (0 : E2) r := by
    simpa only [hB, inter_comm (range S.ay8), nZ] using bBh
  obtain ⟨q0, hq0⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2))).mpr
    (show (0 : Real) ≤ 1 by norm_num)
  let q : S1 := ⟨q0, hq0⟩
  let line : Real → E3 := fun t => (c + t) • v + (S.γ q : E3)
  let C := line '' Ioo (-S.a) (S.a - S.s)
  have htop : S.a - S.s ∈ Ioo (-S.ε) S.ε :=
    ⟨by linarith [S.bgd, S.ccG, S.a_pos],
      by linarith [S.bgd, S.s_pos, S.a_pos]⟩
  have edf : line (S.a - S.s) ∈ g '' closedBall (0 : E2) 1 := by
    rw [lP]
    change (c + (S.a - S.s)) • v + (S.γ q : E3) ∈ _
    rw [← S.cylinder q _ htop]
    exact (S.j8D q htop).mpr
      ⟨le_rfl, by linarith [S.s_pos]⟩
  have a4g : line (S.a - S.s) ∈ closure C := by
    have hc : Continuous line := (continuous_const.add continuous_id).smul continuous_const
      |>.add continuous_const
    apply hc.continuousWithinAt.mem_closure_image
    rw [closure_Ioo (by linarith [S.ccG, S.a_pos] : -S.a ≠ S.a - S.s)]
    exact ⟨by linarith [S.ccG, S.a_pos], le_rfl⟩
  apply Reverse.qzz B L g hg hgi hgd hr
    (hB.symm ▸ bBg) dfp mwR edf a4g
  · rintro y ⟨t, ht, rfl⟩
    have hte : t ∈ Ioo (-S.ε) S.ε :=
      ⟨by linarith [ht.1, S.bgd, S.a_pos], ht.2.trans htop.2⟩
    change line t ∉ B '' closedBall (0 : E3) 1
    rw [show line t = S.D (f (S.T (q, t))) from (S.cylinder q t hte).symm]
    exact S.qzB B hB kO q ht.1.le ht.2
  · rintro y ⟨t, _, rfl⟩
    apply Reverse.qzx S.A L
      (fun y hy => (hbound y hy).1)
    have hc : S.γ q ∈ S.A '' sphere (0 : Hemisphere.Plane v) 1 := by
      rw [S.dGY]
      exact mem_range_self q
    simpa [line, Hemisphere.Plane,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero] using hc
  · exact ⟨v, mem_sphere_zero_iff_norm.mpr S.avY⟩
end aAp
end Poincare.Manifold.kG
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.aAp
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
private theorem qzF {y : E3}
    (hy : y ∈ range (fun p => S.D (f p)))
    (ju : |inner Real v y - c| ≤ 2 * S.a)
    (r8 : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' closedBall 0 1) :
    ∃ q : S1, S.D (f (S.T (q, inner Real v y - c))) = y := by
  let t := inner Real v y - c
  have ht : t ∈ Icc (-(2 * S.a)) (2 * S.a) := abs_le.mp ju
  obtain ⟨z, hz, hzy⟩ := r8
  have adH : y ∈
      (fun x : Hemisphere.Plane v => (c + t) • v + (S.A x : E3)) '' closedBall 0 1 := by
    refine ⟨z, hz, ?_⟩
    have heq := (Poincare.Geometry.Euclidean.aDg S.avY).apply_symm_apply y
    change inner Real v y • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) = y at heq
    rw [← hzy] at heq
    rw [show c + t = inner Real v y by dsimp [t]; ring]
    exact heq
  obtain ⟨p, ⟨q, rfl⟩, heq⟩ := (S.iHV t ht) ▸
    (show y ∈ ((fun x : Hemisphere.Plane v => (c + t) • v + (S.A x : E3)) ''
      closedBall 0 1) ∩ range (fun p => S.D (f p)) from ⟨adH, hy⟩)
  exact ⟨q, heq⟩
theorem zUt {y : E3}
    (ju : |inner Real v y - c| ≤ 2 * S.a)
    (r8 : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' closedBall 0 1)
    (j8 : inner Real v y < c + S.a) :
    y ∉ (fun p => S.D (f p)) '' (S.apw '' closedBall 0 1) := by
  rintro ⟨p, hp, rfl⟩
  obtain ⟨q, heq⟩ := S.qzF (mem_range_self p) ju r8
  have hpoint := S.ezZ.isEmbedding.injective heq
  have hpt : S.T (q, inner Real v (S.D (f p)) - c) ∈ S.apw '' closedBall 0 1 :=
    hpoint.symm ▸ hp
  by_cases ht : inner Real v (S.D (f p)) - c ≤ -S.a
  · exact disjoint_left.mp S.eeW
      (S.qzp q (by
        have hh := (abs_le.mp ju).1
        linarith [S.bgd, S.a_pos]) ht) hpt
  · exact S.qzk q ⟨lt_of_not_ge ht, by linarith⟩ hpt
theorem zUu {y : E3}
    (ju : |inner Real v y - c| ≤ 2 * S.a)
    (r8 : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' closedBall 0 1)
    (j8 : c - S.a < inner Real v y) :
    y ∉ (fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1) := by
  rintro ⟨p, hp, rfl⟩
  obtain ⟨q, heq⟩ := S.qzF (mem_range_self p) ju r8
  have hpoint := S.ezZ.isEmbedding.injective heq
  have hpt : S.T (q, inner Real v (S.D (f p)) - c) ∈ S.ap9 '' closedBall 0 1 :=
    hpoint.symm ▸ hp
  by_cases ht : S.a ≤ inner Real v (S.D (f p)) - c
  · exact disjoint_left.mp S.eeW hpt
      (S.qzq q (by
        have hh := (abs_le.mp ju).2
        linarith [S.bgd, S.a_pos]) ht)
  · exact S.qzj q ⟨by linarith, lt_of_not_ge ht⟩ hpt
end Poincare.Manifold.kG.aAp
end
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem z9b
    {n : ℕ} {pieces : Fin n → l5.{u}}
    (S : aAG pieces (aN5 F T hT P Set.univ)) :
    ∃ m : ℕ, ∃ beta : Fin m → Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞,
      Nonempty (aAG
        (Fin.append pieces (fun j => bwE.{u} (beta j)))
          (F.slice (F.event T hT).kQ)) := by
  classical
  obtain ⟨H⟩ := z9c F T hT P
  let R := S.trans H.z9d
  have hnext : ∀ s ⊆ H.fr6, s.Nonempty →
      ∃ i ∈ s, ∃ beta : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞,
        Nonempty (a66 (aN5 F T hT P s)
          (bwE.{u} beta) (aN5 F T hT P (s \ {i}))) := by
    intro s hs hnonempty
    obtain ⟨i, hi⟩ := hnonempty
    have hsub : s \ {i} ⊆ H.fr6 := Set.diff_subset.trans hs
    have hin : i ∉ s \ {i} := by simp
    have aap := H.z9e (s \ {i}) hsub i (hs hi)
    have bVI : insert i (s \ {i}) = s := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · simp [hji]
    obtain ⟨beta, hK⟩ := z9f F T hT P (s \ {i}) i hin aap
    rw [bVI] at hK
    exact ⟨i, hi, beta, hK⟩
  obtain ⟨m, beta, ⟨Q⟩⟩ := z9g (aN5 F T hT P)
    H.fr6 (Set.toFinite _) hnext R
  exact ⟨m, beta, eZC Q (z9h F T hT P)⟩
end PoincareMT.M38
end
