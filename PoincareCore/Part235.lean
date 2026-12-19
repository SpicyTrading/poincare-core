/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Interval.Set.Infinite
import PoincareCore.Part229
import PoincareCore.Part230
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := EuclideanSpace Real (Fin 3)
theorem mvC
    {v : E3} (hv : ‖v‖ = 1)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {a b s w : Real} (hs : s < 0) (hw : 0 < w)
    (B N Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN : EqOn N Q {y | b ≤ inner Real v y})
    {E : Set E3}
    (hE : N '' E =
      agE hv a s hs.ne A '' ah3 v ∪
        aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b)
    (hB : B '' sphere (0 : E3) 1 = E ∪
      Q.symm '' (agE hv b w hw.ne' A '' ah3 v)) :
    ∀ y ∈ (B.trans N) '' sphere (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 := by
  intro y hy
  change y ∈ (N ∘ B) '' sphere (0 : E3) 1 at hy
  rw [image_comp, hB, image_union, hE] at hy
  rcases hy with (hy | hy) | ⟨z, ⟨u, hu, rfl⟩, rfl⟩
  · exact (Reverse.dWF hv a s hs.ne A hy).2.1
  · rw [eAr] at hy
    obtain ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩ := hy
    simpa [Hemisphere.Plane,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
      using image_mono sphere_subset_closedBall hx
  · have ju : b ≤ inner Real v (Q.symm u) := by
      have hhu := (Reverse.dWF hv b w hw.ne' A hu).1
      have hinv : inner Real v (Q.symm u) = inner Real v u := by
        rw [← hQ (Q.symm u), Q.apply_symm_apply]
      rw [hinv]
      have hh := mul_nonneg hhu hw.le
      rw [div_mul_cancel₀ _ hw.ne'] at hh
      linarith
    rw [hN ju, Q.apply_symm_apply]
    exact (Reverse.dWF hv b w hw.ne' A hu).2.1
theorem zPf
    {v : E3} (hv : ‖v‖ = 1)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {a b s w : Real} (hab : a < b) (hs : s < 0) (hw : 0 < w)
    (N Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN : EqOn N Q {y | b ≤ inner Real v y})
    {E : Set E3}
    (hE : N '' E =
      agE hv a s hs.ne A '' ah3 v ∪
        aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b)
    {y : E3} (hy : y ∈ E) (ju : inner Real v y = b) :
    y ∈ Q.symm '' (agE hv b w hw.ne' A '' ah3 v) := by
  have hNy : N y = Q y := hN ju.ge
  have hh : inner Real v (N y) = b := by rw [hNy, hQ, ju]
  have hc : N y ∈ aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b := by
    have hm := mem_image_of_mem N hy
    rw [hE] at hm
    rcases hm with ⟨z, hz, heq⟩ | hm
    · have c3b := cUy hz
      have hle : inner Real v (N y) ≤ a := by
        rw [← heq, bKP]
        nlinarith
      exact (hab.not_ge (hh ▸ hle)).elim
    · exact hm
  rw [eAr] at hc
  obtain ⟨⟨t, x⟩, ⟨_, ⟨q, hq, rfl⟩⟩, heq⟩ := hc
  have ht : t = b := by
    rw [← heq] at hh
    change inner Real v (aDg hv (t, A q)) = b at hh
    rw [cF8] at hh
    exact hh
  subst t
  have lW : N y ∈ (fun x : Hemisphere.Plane v => b • v + (A x : E3)) '' sphere 0 1 :=
    ⟨q, hq, heq⟩
  have sO := eY7 hv b w hw.ne' A
    (show (0 : Real) ∈ Ico 0 1 by constructor <;> norm_num)
  simp only [mul_zero, add_zero] at sO
  rw [← sO] at lW
  exact ⟨N y, lW.1, by rw [hNy, Q.symm_apply_apply]⟩
theorem qxP
    {v : E3} (hv : ‖v‖ = 1)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {a b s w : Real} (hab : a < b) (hs : s < 0) (hw : 0 < w)
    (B N Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN : EqOn N Q {y | b ≤ inner Real v y})
    {E rE : Set E3} (aRv : ∀ y ∈ E, inner Real v y ≤ b)
    (hE : N '' E =
      agE hv a s hs.ne A '' ah3 v ∪
        aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b)
    (hB : B '' sphere (0 : E3) 1 = E ∪
      Q.symm '' (agE hv b w hw.ne' A '' ah3 v))
    (sW : ∀ y ∈ rE, b ≤ inner Real v y)
    (kO : ∀ y ∈ rE, inner Real v y ≤ b + 2 * w →
      (Hemisphere.Plane v).orthogonalProjectionOnto (Q y) ∉ A '' ball 0 1) :
    (B '' closedBall (0 : E3) 1) ∩ rE ⊆
      Q.symm '' (agE hv b w hw.ne' A '' ah3 v) := by
  apply zPg A B N Q hB hN
    (mvC hv A hs hw B N Q hQ hN hE hB)
    (zPh hv b w hw A B Q hQ aRv hB) sW kO
  rintro y ⟨hy, cDs⟩
  exact zPf hv A hab hs hw N Q hQ hN hE hy
    (le_antisymm (aRv y hy) (sW y cDs))
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab6T {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (he : j3 e R) :
    let q : C(R, C0) := (wM phi).comp
      ⟨Subtype.val, continuous_subtype_val⟩
    ∃ Z : Set C0, Z.Finite ∧ ∀ theta ∉ Z,
      (∀ x : R, q x = theta →
        ∃ (a : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
          (T : OpenPartialHomeomorph X0 V3),
          (a : C0) = theta ∧ ell.contLinear v = 1 ∧
          (x : X0) ∈ T.source ∧ ell (T x) = 0 ∧
          (∀ i, (e i).symm.trans T ∈ jz V3) ∧
          (∀ y : R, (y : X0) ∈ T.source → q y = ((ell (T y) + a : ℝ) : C0)) ∧
          ∀ y : R, (y : X0) ∈ T.source → (q y = theta ↔ ell (T y) = 0)) ∧
      ∀ x : R, (x : X0) ∈ frontier R → q x = theta →
        ∃ (a : ℝ) (psi ell : V3 →ᴬ[ℝ] ℝ) (u v : V3)
          (T : OpenPartialHomeomorph X0 V3),
          (a : C0) = theta ∧ psi.contLinear u = 1 ∧
          ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (x : X0) ∈ T.source ∧ ell (T x) = 0 ∧ psi (T x) = 0 ∧
          (∀ i, (e i).symm.trans T ∈ jz V3) ∧
          (∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y)) ∧
          (∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) ∧
          (∀ y : R, (y : X0) ∈ T.source → q y = ((ell (T y) + a : ℝ) : C0)) ∧
          ∀ y : R, (y : X0) ∈ T.source → (q y = theta ↔ ell (T y) = 0) := by
  classical
  intro q
  choose i K w hK hxG hxK hKt hw hlift using
    rsW e d hd phi jw
  let U : X0 → Set X0 := fun x => (e (i x)).source ∩ e (i x) ⁻¹' interior (K x).space
  have hU (x : X0) : IsOpen (U x) :=
    (e (i x)).continuousOn.isOpen_inter_preimage (e (i x)).open_source isOpen_interior
  obtain ⟨s, hs⟩ := a09.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxG x, hxK x⟩)
  choose G psi u KB wB hu m97 amE m98 hKB hKtB hwB aRQ hGB m99 fx0 using
    fun x : frontier R => ab6U
      e d hd phi jw he x x.property
  let UB : frontier R → Set X0 :=
    fun x => (G x).source ∩ G x ⁻¹' interior (KB x).space
  have hUB (x : frontier R) : IsOpen (UB x) :=
    (G x).continuousOn.isOpen_inter_preimage (G x).open_source isOpen_interior
  have cW : IsCompact (frontier R) :=
    a09.of_isClosed_subset isClosed_frontier (subset_univ _)
  obtain ⟨sB, hsB⟩ := cW.elim_finite_subcover UB hUB
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, m97 ⟨x, hx⟩, m98 ⟨x, hx⟩⟩)
  let Z : Set C0 :=
    (⋃ j : s, (fun z => (w j z : C0)) '' (K j).vertices) ∪
    (⋃ j : sB, (fun z => (wB j z : C0)) '' (KB j).vertices)
  have hZ : Z.Finite :=
    (finite_iUnion fun j : s => ((K j).asy (hK j)).image _).union
      (finite_iUnion fun j : sB => ((KB j).asy (hKB j)).image _)
  refine ⟨Z, hZ, ?_⟩
  intro theta lX
  constructor
  · intro x hxt
    obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp (hs (mem_univ (x : X0)))
    have hvalue : (w j (e (i j) x) : C0) = theta := by
      have h := hlift j (e (i j) x) (interior_subset hxj.2)
      rw [(e (i j)).left_inv hxj.1] at h
      exact h.symm.trans hxt
    have hreg : ∀ z ∈ (K j).vertices, w j z ≠ w j (e (i j) x) := by
      intro z hz heq
      apply lX
      exact Or.inl (mem_iUnion.mpr
        ⟨⟨j, hjs⟩, z, hz, (congrArg (fun r : ℝ => (r : C0)) heq).trans hvalue⟩)
    obtain ⟨a, ell, v, T, ha, hv, hxT, hzero, hT, oA, oW⟩ :=
      acr.m7I e p q (e (i j))
        (fun k => he.compatible k (i j)) (K j) (hK j) (w j) (hw j)
        (fun y hy hyK => by
          have h := hlift j (e (i j) y) hyK
          rwa [(e (i j)).left_inv hy] at h)
        x hxj.1 hxj.2 hreg
    refine ⟨a, ell, v, T, ha.trans hxt, hv, hxT, hzero, hT, oA, ?_⟩
    intro y hy
    simpa only [hxt] using oW y hy
  · intro x hx hxt
    obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp (hsB hx)
    have hvalue : (wB j (G j x) : C0) = theta :=
      (fx0 j x hxj.1 (interior_subset hxj.2)).symm.trans hxt
    have hreg : ∀ z ∈ (KB j).vertices, wB j z ≠ wB j (G j x) := by
      intro z hz heq
      apply lX
      exact Or.inr (mem_iUnion.mpr
        ⟨⟨j, hjs⟩, z, hz, (congrArg (fun r : ℝ => (r : C0)) heq).trans hvalue⟩)
    obtain ⟨a, ell, v, T, ha, hv, hpv, hxT, hzero, aad, hT, hTR, hTB, oA, oW⟩ :=
      acr.m7J e p q (G j) (hGB j)
        (psi j) (u j) (hu j) (m99 j) (KB j) (hKB j) (aRQ j) (wB j) (hwB j)
        (fun y hy hyK => fx0 j y hy hyK) x hx hxj.1 hxj.2 hreg
    refine ⟨a, psi j, ell, u j, v, T, ha.trans hxt, hu j, hv, hpv,
      hxT, hzero, aad, hT, hTR, hTB, oA, ?_⟩
    intro y hy
    simpa only [hxt] using oW y hy
end PoincareMT.aY
end
