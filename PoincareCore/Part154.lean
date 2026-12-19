/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import Mathlib.Topology.Connected.Clopen
import PoincareCore.Part149
import PoincareCore.Part150
import PoincareCore.Part148
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Manifold Poincare.Geometry.Euclidean
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
theorem zRc
    {v : E3} (hv : ‖v‖ = 1)
    (γ : S1 → Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (A B : Qg 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (hA : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    {a b : Real} (hab : a < b) :
    ∃ J : Hemisphere.Plane v ≃ₗᵢ[Real] E2,
      ∃ q : Qg (𝓡 1) (𝓡 1) S1 S1 ∞,
        ∃ ε : Real, 0 < ε ∧ ε < 1 ∧
          ∃ Q : Qg 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
              (Hemisphere.Plane v) (Hemisphere.Plane v) ∞,
            ∃ D : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
              (∀ y, inner Real v (D y) = inner Real v y) ∧
              (∀ y, inner Real v y ≤ a → D y = y) ∧
              (∀ (t : Real) (p : S1), D (t • v + (γ p : E3)) = t • v + (γ p : E3)) ∧
              (∀ p : S1, Q (γ p) = γ p) ∧
              (∀ (t : Real) (x : Hemisphere.Plane v), b ≤ t →
                D (t • v + (x : E3)) = t • v + (Q x : E3)) ∧
              ∀ (p : S1) (ρ : Real), |ρ - 1| < ε →
                Q (B (ρ • J.symm (q p))) = A (ρ • J.symm p) := by
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro h; simp [h] at hv)).repr
  let j := J.toContinuousLinearEquiv.toDiffeomorph
  let A₂ := (j.symm.trans A).trans j
  let B₂ := (j.symm.trans B).trans j
  let γ₂ : S1 → E2 := J ∘ γ
  have hγ₂ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ₂ := by
    apply bj0 (j.contMDiff.comp hγ.contMDiff)
      (J.injective.comp hγ.isEmbedding.injective)
    intro p
    change Injective (mfderiv (𝓡 1) (𝓡 2) (j ∘ γ) p)
    rw [mfderiv_comp p (j.contMDiff.mdifferentiable (by simp) _)
      (hγ.contMDiff.mdifferentiable (by simp) _)]
    exact (j.mfderivToContinuousLinearEquiv (by simp) (γ p)).injective.comp
      ((hγ.isImmersion.isImmersionAt p).drR (by simp))
  have hA₂ : A₂ '' sphere (0 : E2) 1 = range γ₂ := by
    change (J ∘ A ∘ J.symm) '' sphere (0 : E2) 1 = range (J ∘ γ)
    rw [image_comp, image_comp, J.symm.image_sphere, map_zero, hA, range_comp]
  have hB₂ : B₂ '' sphere (0 : E2) 1 = range γ₂ := by
    change (J ∘ B ∘ J.symm) '' sphere (0 : E2) 1 = range (J ∘ γ)
    rw [image_comp, image_comp, J.symm.image_sphere, map_zero, hB, range_comp]
  obtain ⟨q, _, ε, hε, hε1, Q₂, G, cvQ, mtN, j8l, qyC, fGH⟩ :=
    zRE γ₂ hγ₂ A₂ B₂ hA₂ hB₂ hab
  let Q := (j.trans Q₂).trans j.symm
  let C := (((ContinuousLinearEquiv.refl Real Real).prodCongr
    J.symm.toContinuousLinearEquiv).trans (aDg hv)).toDiffeomorph
  have hC (z : Real × E2) : C z = z.1 • v + (J.symm z.2 : E3) := rfl
  have aHi (y : E3) : C.symm y =
      (inner Real v y, J ((Hemisphere.Plane v).orthogonalProjectionOnto y)) := rfl
  have hCh (z : Real × E2) : inner Real v (C z) = z.1 :=
    congrArg Prod.fst (C.symm_apply_apply z)
  let D := (C.symm.trans G).trans C
  have hD (z : Real × E2) : D (C z) = C (G z) := by
    change C (G (C.symm (C z))) = _
    rw [C.symm_apply_apply]
  have hpoint (t : Real) (x : Hemisphere.Plane v) : C (t, J x) = t • v + (x : E3) := by
    rw [hC, J.symm_apply_apply]
  refine ⟨J, q, ε, hε, hε1, Q, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    change inner Real v (C (G (C.symm y))) = _
    rw [hCh, cvQ]
    rfl
  · intro y hy
    change C (G (C.symm y)) = y
    rw [aHi, mtN _ _ hy]
    exact C.apply_symm_apply y
  · intro t p
    rw [← hpoint t (γ p), hD]
    change C (G (t, γ₂ p)) = _
    rw [j8l]
    rfl
  · intro p
    have hq : Q₂ (γ₂ p) = γ₂ p := by
      have h := j8l b p
      rw [qyC b _ le_rfl] at h
      exact congrArg Prod.snd h
    change J.symm (Q₂ (γ₂ p)) = γ p
    rw [hq]
    exact J.symm_apply_apply _
  · intro t x ht
    rw [← hpoint t x, hD, qyC t _ ht, hC]
    rfl
  · intro p ρ hρ
    apply J.injective
    change J (J.symm (Q₂ (J (B (ρ • J.symm (q p)))))) = J (A (ρ • J.symm p))
    rw [J.apply_symm_apply]
    have h := fGH p ρ hρ
    change Q₂ (J (B (J.symm (ρ • (q p : E2))))) =
      J (A (J.symm (ρ • (p : E2)))) at h
    simpa only [map_smul] using h
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open Poincare.Geometry.Euclidean
private theorem qzv {v : E3} (hv : ‖v‖ = 1)
    (t : Real) (q : Hemisphere.Plane v) :
    ‖t • v + (q : E3)‖ ^ 2 = t ^ 2 + ‖q‖ ^ 2 := by
  rw [norm_add_sq_real]
  simp [norm_smul, Real.norm_eq_abs, hv, inner_smul_left,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.property]
def j8B {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] Hemisphere.Plane w) : E3 ≃ₗᵢ[Real] E3 := by
  let L := ((aDg hv).symm.trans
    ((ContinuousLinearEquiv.refl Real Real).prodCongr J.toContinuousLinearEquiv)).trans
      (aDg hw)
  refine { L.toLinearEquiv with norm_map' := ?_ }
  intro x
  obtain ⟨⟨t, q⟩, rfl⟩ := (aDg hv).surjective x
  have hL : L (aDg hv (t, q)) = aDg hw (t, J q) := by
    change aDg hw
      (((ContinuousLinearEquiv.refl Real Real).prodCongr J.toContinuousLinearEquiv)
        ((aDg hv).symm (aDg hv (t, q)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  change ‖L (aDg hv (t, q))‖ = ‖aDg hv (t, q)‖
  rw [hL]
  have heq : ‖aDg hw (t, J q)‖ ^ 2 =
      ‖aDg hv (t, q)‖ ^ 2 := by
    rw [glm, glm,
      qzv hw, qzv hv, J.norm_map]
  nlinarith [norm_nonneg (aDg hw (t, J q)),
    norm_nonneg (aDg hv (t, q))]
theorem zUg {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] Hemisphere.Plane w) (t : Real)
    (q : Hemisphere.Plane v) :
    j8B hv hw J (t • v + (q : E3)) = t • w + (J q : E3) := by
  change aDg hw
    (((ContinuousLinearEquiv.refl Real Real).prodCongr J.toContinuousLinearEquiv)
      ((aDg hv).symm (aDg hv (t, q)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl
theorem zUh {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] Hemisphere.Plane w)
    (q : Hemisphere.Plane v) :
    j8B hv hw J (Hemisphere.toSphere hv q : E3) =
      (Hemisphere.toSphere hw (J q) : E3) := by
  let L := j8B hv hw J
  have hsum : L ((q : E3) + v) = (J q : E3) + w := by
    simpa only [one_smul, add_comm] using zUg hv hw J 1 q
  have hnorm : ‖(J q : E3) + w‖ = ‖(q : E3) + v‖ := by
    rw [← hsum, L.norm_map]
  change L (‖(q : E3) + v‖⁻¹ • ((q : E3) + v)) =
    ‖(J q : E3) + w‖⁻¹ • ((J q : E3) + w)
  rw [map_smul, hsum, hnorm]
theorem zUi
    (B₁ B₂ : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (m₁ m₂ : E2 → S2)
    (hi₁ : InjOn m₁ (closedBall 0 1)) (hi₂ : InjOn m₂ (closedBall 0 1))
    (hl₁ : ∀ x ∈ closedBall (0 : E2) 1,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m₁ x)
    (hl₂ : ∀ x ∈ closedBall (0 : E2) 1,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m₂ x) :
    ∃ D : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      D '' (B₁ '' closedBall (0 : E3) 1) = B₂ '' closedBall (0 : E3) 1 ∧
      ∀ x ∈ closedBall (0 : E2) 1, D (B₁ (m₁ x : E3)) = B₂ (m₂ x : E3) := by
  obtain ⟨J₁, H₁, hB₁, _, _, hm₁, _⟩ :=
    Rounding.Normalization.mtk B₁ m₁ hi₁ hl₁
  obtain ⟨J₂, H₂, hB₂, _, _, hm₂, _⟩ :=
    Rounding.Normalization.mtk B₂ m₂ hi₂ hl₂
  let hv := norm_eq_of_mem_sphere (m₁ 0)
  let hw := norm_eq_of_mem_sphere (m₂ 0)
  let L := j8B hv hw (J₁.symm.trans J₂)
  let P := L.toContinuousLinearEquiv.toDiffeomorph
  let D := (H₁.trans P).trans H₂.symm
  have frg : P '' closedBall (0 : E3) 1 = closedBall 0 1 := by
    change L '' closedBall (0 : E3) 1 = _
    simpa only [map_zero] using L.image_closedBall (0 : E3) 1
  refine ⟨D, ?_, ?_⟩
  · apply H₂.injective.image_injective
    change H₂ '' (D '' (B₁ '' closedBall (0 : E3) 1)) =
      H₂ '' (B₂ '' closedBall (0 : E3) 1)
    rw [hB₂, image_image]
    change (fun y => H₂ (H₂.symm (P (H₁ y)))) '' (B₁ '' closedBall (0 : E3) 1) = _
    simp only [H₂.apply_symm_apply]
    rw [← image_image, hB₁, frg]
  · intro x hx
    change H₂.symm (P (H₁ (B₁ (m₁ x : E3)))) = B₂ (m₂ x : E3)
    rw [hm₁ x hx]
    have hP : P (Hemisphere.toSphere hv (J₁ x) : E3) =
        (Hemisphere.toSphere hw (J₂ x) : E3) := by
      change L (Hemisphere.toSphere hv (J₁ x) : E3) = _
      rw [zUh]
      simp only [LinearIsometryEquiv.trans_apply, J₁.symm_apply_apply]
    rw [hP, ← hm₂ x hx, H₂.symm_apply_apply]
theorem mu2
    (B L : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Function.Injective g)
    (hgd : ∀ x, Function.Injective (fderiv Real g x))
    {r : Real} (hr : 0 < r)
    (hB : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hL : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    (p0 : S2) :
    ∃ D : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      D '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 ∧
      ∀ y ∈ g '' closedBall (0 : E2) r, D y = y := by
  obtain ⟨m, hmi, hml, hm, cou⟩ := frs B g hg hgi hgd
    hr hB p0
  obtain ⟨n, hni, hnl, hn, _⟩ := frs L g hg hgi hgd hr hL p0
  obtain ⟨D, hDB, dWJ⟩ := zUi B L m n hmi hni hml hnl
  refine ⟨D, hDB, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := cou.symm ▸ hy
  change D (B (m x : E3)) = B (m x : E3)
  rw [dWJ x hx, hn x hx, hm x hx]
end Poincare.Manifold.kG.Reverse
end
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem aarU
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hzero : f p 0 = 0)
    (hint : f p ∈ interior (f '' (K.jZ p).space)) :
    c8 (Fin 3 → ℝ)
      ((K.jZ p).space ∩ {x | 0 ≤ f x 0})
      (((K.link p).space ∩ {x | 0 ≤ f x 0}) ∪
        ((K.jZ p).space ∩ {x | f x 0 = 0})) ∧
    c8 (Fin 3 → ℝ)
      ((K.jZ p).space ∩ {x | f x 0 ≤ 0})
      (((K.link p).space ∩ {x | f x 0 ≤ 0}) ∪
        ((K.jZ p).space ∩ {x | f x 0 = 0})) := by
  classical
  let a : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (-f p)
  let g : E → (Fin 3 → ℝ) := fun x => a (f x)
  have hg : (K.jZ p).n9 g := hf.postcomp a.toContinuousAffineMap
  have hginj : InjOn g (K.jZ p).space := fun _ hx _ hy h =>
    hinj hx hy (a.injective h)
  have hgp : g p = 0 := by
    change -f p + f p = 0
    exact neg_add_cancel _
  have b7m (x : E) : g x 0 = f x 0 := by
    change -(f p 0) + f x 0 = f x 0
    rw [hzero, neg_zero, zero_add]
  have hgint : (0 : Fin 3 → ℝ) ∈ interior (g '' (K.jZ p).space) := by
    change (0 : Fin 3 → ℝ) ∈ interior ((a ∘ f) '' (K.jZ p).space)
    rw [image_comp]
    change (0 : Fin 3 → ℝ) ∈ interior (a.toHomeomorph '' (f '' (K.jZ p).space))
    rw [← a.toHomeomorph.image_interior]
    exact ⟨f p, hint, hgp⟩
  have aJo : p ∈ (K.jZ p).vertices := by
    change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
    exact ⟨hp, by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      exact hp⟩
  have ab8 : (K.jZ p).jZ p = K.jZ p := by
    ext s
    change ((s ∈ K.faces ∧ insert p s ∈ K.faces) ∧
      insert p s ∈ K.faces ∧ insert p (insert p s) ∈ K.faces) ↔
      s ∈ K.faces ∧ insert p s ∈ K.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have ace : (K.jZ p).link p = K.link p := by
    ext s
    change ((s ∈ K.faces ∧ insert p s ∈ K.faces) ∧ p ∉ s ∧
      insert p s ∈ K.faces ∧ insert p (insert p s) ∈ K.faces) ↔
      s ∈ K.faces ∧ p ∉ s ∧ insert p s ∈ K.faces
    simp only [Finset.insert_idem]
    tauto
  have bc1 : (K.link p).space ⊆ (K.jZ p).space :=
    zV (K.c4x p)
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hpos := hg.gTn
    (bnr hK p) hginj aJo ab8 hgp hgint
    (ContinuousLinearEquiv.refl ℝ _) (fun _ : Unit => L)
    (by exact ⟨fun _ => 1, fun _ => by norm_num [L]⟩)
  have hneg := hg.gTn
    (bnr hK p) hginj aJo ab8 hgp hgint
    (ContinuousLinearEquiv.refl ℝ _) (fun _ : Unit => -L)
    (by exact ⟨fun _ => -1, fun _ => by norm_num [L]⟩)
  simp only [ace, LinearMap.neg_apply, neg_nonneg, neg_eq_zero, L,
    LinearMap.proj_apply, b7m, forall_const, exists_const] at hpos hneg
  have lW (side : E → Prop) (hz : ∀ x, f x 0 = 0 → side x) :
      {x | x ∈ (K.jZ p).space ∧ side x ∧
        (x ∈ (K.link p).space ∨ f x 0 = 0)} =
      ((K.link p).space ∩ {x | side x}) ∪
        ((K.jZ p).space ∩ {x | f x 0 = 0}) := by
    ext x
    constructor
    · rintro ⟨hx, hs, hl | he⟩
      · exact Or.inl ⟨hl, hs⟩
      · exact Or.inr ⟨hx, he⟩
    · rintro (⟨hl, hs⟩ | ⟨hx, he⟩)
      · exact ⟨bc1 hl, hs, Or.inl hl⟩
      · exact ⟨hx, hz x he, Or.inr he⟩
  rw [lW (fun x => 0 ≤ f x 0) (fun x hx => by rw [hx])] at hpos
  rw [lW (fun x => f x 0 ≤ 0) (fun x hx => by rw [hx])] at hneg
  exact ⟨hpos, hneg⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem oG.qN7
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {S : Set X}
    (sS : oG e S) (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P A : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space)
    {Z : Set V3} {ε : ℝ} (H : aCl J.space Z ε)
    (hAs : A.space = H.map 1 '' P.space)
    {w : V3} (hw : w ∈ A.space) (hwJ : w ∈ interior J.space) :
    ∃ d q : Set V3, c8 V2 d q ∧ d ⊆ A.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : A.space → V3) ⁻¹' (d \ q)) := by
  have wL (y : V3) (hy : y ∈ A.space) : (H.map 1).symm y ∈ P.space := by
    obtain ⟨x, hx, rfl⟩ := hAs.subset hy
    simpa only [Homeomorph.symm_apply_apply] using hx
  have iMY : (H.map 1).symm w ∈ interior J.space := by
    by_contra hn
    have hfix := H.outside 1 ((H.map 1).symm w) hn
    rw [(H.map 1).apply_symm_apply] at hfix
    exact hn (hfix ▸ hwJ)
  obtain ⟨d, q, hd, hdP, hwd, hopen⟩ :=
    sS.f56 Q hQ J P hJ hJQ hP hPs (wL w hw) iMY
  obtain ⟨F, hF, aos⟩ := H.bno 1
  obtain ⟨f, hf, aeh⟩ := hF
  have apQ : fF (H.map 1) J.space := hf.congr
    (fun x hx => (aeh ⟨x, hx⟩).symm.trans (aos ⟨x, hx⟩))
  have hdJ : d ⊆ J.space := hdP.trans (hPs.subset.trans inter_subset_right)
  have himage := hd.aqT apQ hdJ (H.map 1).injective.injOn
  have hmem (T : Set V3) (y : V3) : y ∈ H.map 1 '' T ↔ (H.map 1).symm y ∈ T := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Homeomorph.symm_apply_apply] using hx
    · intro hy
      exact ⟨(H.map 1).symm y, hy, (H.map 1).apply_symm_apply y⟩
  refine ⟨H.map 1 '' d, H.map 1 '' q, himage,
    (image_mono hdP).trans hAs.symm.subset,
    ⟨(hmem d w).mpr hwd.1, fun h => hwd.2 ((hmem q w).mp h)⟩, ?_⟩
  let back : A.space → P.space := fun y => ⟨(H.map 1).symm y, wL y y.property⟩
  have e0s : Continuous back :=
    ((H.map 1).symm.continuous.comp continuous_subtype_val).subtype_mk _
  have heq : (Subtype.val : A.space → V3) ⁻¹' (H.map 1 '' d \ H.map 1 '' q) =
      back ⁻¹' ((Subtype.val : P.space → V3) ⁻¹' (d \ q)) := by
    ext y
    change ((y : V3) ∈ H.map 1 '' d ∧ (y : V3) ∉ H.map 1 '' q) ↔
      ((H.map 1).symm y ∈ d ∧ (H.map 1).symm y ∉ q)
    rw [hmem, hmem]
  rw [heq]
  exact hopen.preimage e0s
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
private theorem aavU
    {E κ : Type*} [Qd E] [Finite κ]
    (A : κ → Set E) (hclosed : ∀ i, IsClosed (A i))
    (hdisjoint : Pairwise fun i j => Disjoint (A i) (A j))
    {P D : Set E} (hP : P = ⋃ i, A i) (i : κ) (hD : D ⊆ A i)
    (hopen : IsOpen ((Subtype.val : A i → E) ⁻¹' D)) :
    IsOpen ((Subtype.val : P → E) ⁻¹' D) := by
  classical
  obtain ⟨O, hO, hOD⟩ := isOpen_induced_iff.mp hopen
  let bad : Set E := ⋃ j ∈ {j : κ | j ≠ i}, A j
  have hbad : IsClosed bad := (toFinite {j : κ | j ≠ i}).isClosed_biUnion
    (fun j _ => hclosed j)
  have hmem {x : E} (hx : x ∈ A i) : x ∈ O ↔ x ∈ D :=
    Set.ext_iff.mp hOD ⟨x, hx⟩
  have heq : (Subtype.val : P → E) ⁻¹' D =
      (Subtype.val : P → E) ⁻¹' (O ∩ badᶜ) := by
    ext x
    change (x : E) ∈ D ↔ (x : E) ∈ O ∩ badᶜ
    constructor
    · intro hx
      refine ⟨(hmem (hD hx)).mpr hx, ?_⟩
      intro aavV
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp aavV
      exact disjoint_left.mp (hdisjoint (Ne.symm hji)) (hD hx) hxj
    · rintro ⟨xQ, hxnot⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hP.subset x.property)
      have hji : j = i := by
        by_contra hne
        exact hxnot (mem_iUnion₂.mpr ⟨j, hne, hxj⟩)
      exact (hmem (hji ▸ hxj)).mp xQ
  rw [heq]
  exact (hO.inter hbad.isOpen_compl).preimage continuous_subtype_val
theorem qOt
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target)
    (hPs : P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space)
    {w : V3} (hw : w ∈ P.space) (hwJ : w ∈ interior J.space) :
    ∃ d q : Set V3, c8 V2 d q ∧ d ⊆ P.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q)) := by
  obtain ⟨P₀, _, a55, _, _, Pi, hPi, kc2, _, aavW⟩ :=
    f6k S sS hdisjoint Q hQ J hJ hJQ
  have dQf : P.space = ⋃ i, (Pi i).space :=
    (hPs.trans a55.symm).trans aavW
  obtain ⟨i, hwi⟩ := mem_iUnion.mp (dQf.subset hw)
  obtain ⟨d, q, hd, hdi, hwd, hopen⟩ :=
    (sS i).f56 Q hQ J (Pi i) hJ hJQ
      (hPi i).1 (hPi i).2.1 hwi hwJ
  have hclosed (j : κ) : IsClosed (Pi j).space :=
    ((Pi j).adC (hPi j).1).isClosed
  exact ⟨d, q, hd, hdi.trans ((subset_iUnion (fun j => (Pi j).space) i).trans
    dQf.symm.subset), hwd,
    aavU (fun j => (Pi j).space) hclosed kc2
      dQf i (sdiff_subset.trans hdi) hopen⟩
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace Set
local notation "V3" => (Fin 3 → ℝ)
theorem c8.aaRi
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    {B R : Set E} (hB : c8 V3 B R)
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, (P i).vH) (hi : ∀ i, Function.Injective (P i))
    (hsub : ∀ i, (P i).boundary ℝ ⊆ R) :
    ∃ D q : Set E, c8 (ℝ × ℝ) D q ∧ D ⊆ R ∧
      (⋃ i, (P i).boundary ℝ) ⊆ D \ q := by
  classical
  obtain ⟨G,hG,hGb⟩ := hB.aXz (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨_,K,_,_,hK,hKs⟩ := hB.aN8
  let H := G.aqz hB.1 isClosed_closedBall.frontier_subset hGb
  have hH : H.f8 :=
    hG.aqz hB.1 isClosed_closedBall.frontier_subset hGb K hK hKs
  have cVx := hH
  obtain ⟨f,hf,aeh⟩ := cVx
  obtain ⟨g,hg,ag6⟩ := hH.symm
  have hgf : LeftInvOn g f R := by
    intro x hx
    rw [←aeh ⟨x,hx⟩,←ag6,H.symm_apply_apply]
  have hfg : LeftInvOn f g (frontier (closedBall (0 : V3) 1)) := by
    intro x hx
    rw [←ag6 ⟨x,hx⟩,←aeh,H.apply_symm_apply]
  choose m Q hQi hQ hQB using fun i =>
    (P i).brO (hP i) (hi i) hf
      (hsub i) (hgf.injOn.mono (hsub i))
  obtain ⟨v,hv,hvQ⟩ := PoincareMT.aY.aaQv m Q
  let a := ⋃ i, (P i).boundary ℝ
  have ha : Qf a := isCompact_iUnion (fun i => (P i).bJ6)
  have haR : a ⊆ R := iUnion_subset hsub
  have haf : Qf (f '' a) := ha.image_of_continuousOn (hf.continuousOn.mono haR)
  have mL2 : f '' a ⊆ frontier (closedBall (0 : V3) 1) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [←aeh ⟨x,haR hx⟩]
    exact (H ⟨x,haR hx⟩).property
  have hvfa : v ∉ f '' a := by
    rintro ⟨x,hx,hxv⟩
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    exact hvQ (mem_iUnion.mpr ⟨i,(hQB i).symm.subset ⟨x,hxi,hxv⟩⟩)
  have c4V := hg
  obtain ⟨J,hJ,hJs,_⟩ := c4V
  obtain ⟨d,q,hd,hds,had,_⟩ := J.aaRk hJ
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hJs
    (F := ℝ × ℝ) (by simp [Module.finrank_prod]) ⟨v,hv⟩ haf mL2 hvfa
  refine ⟨g '' d,g '' q,hd.aqT hg hds hfg.injOn,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [←ag6 ⟨x,hds hx⟩]
    exact (H.symm ⟨x,hds hx⟩).property
  · intro x hx
    have hfx := had (mem_image_of_mem f hx)
    refine ⟨⟨f x,hfx.1,hgf (haR hx)⟩,?_⟩
    rintro ⟨y,hy,hyx⟩
    have hfy := congrArg f hyx
    rw [hfg (hds (hd.1 hy))] at hfy
    exact hfx.2 (hfy ▸ hy)
theorem c8.aaQ9
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι]
    {B R : Set E} (hB : c8 V3 B R)
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, (P i).vH) (hi : ∀ i, Function.Injective (P i))
    (hsub : ∀ i, (P i).boundary ℝ ⊆ R)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) :
    ∃ i d, c8 (ℝ × ℝ) d ((P i).boundary ℝ) ∧
      d ⊆ R ∧ d ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ := by
  obtain ⟨D,q,hD,hDR,hPD⟩ := hB.aaRi n P hP hi hsub
  obtain ⟨i,d,hd,hds,hdP⟩ := hD.aaQo n P hP hi
    (fun i => (subset_iUnion _ i).trans hPD) hdis
  exact ⟨i,d,hd,(hds.trans sdiff_subset).trans hDR,hdP⟩
end Set
end
section
set_option backward.isDefEq.respectTransparency false
open Set Geometry
namespace PoincareMT.aY
open Classical in
theorem ab3U
    {X E : Type*} [Qd X] [T2Space X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (F : X → E) (g : E → X) {S : Set X}
    (hFc : Continuous F) (hFi : Function.Injective F)
    (hKs : K.space = F '' S) (hgc : ContinuousOn g K.space)
    (hgi : InjOn g K.space) (hFg : ∀ z ∈ K.space, F (g z) = z)
    (hgS : g '' K.space = S) :
    ∃ (n : ℕ) (T : Fin n → Set X),
      (⋃ i, T i) = S ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∀ i, Qf (T i) ∧ IsPathConnected (T i) ∧
        (∀ x ∈ T i, connectedComponentIn S x = T i) ∧
        ∃ O : Set X, IsOpen O ∧ T i = S ∩ O := by
  classical
  let : Finite K.vertices := (K.asy hK).to_subtype
  let I := K.lJ.pZ.ConnectedComponent
  let : Fintype I := Fintype.ofFinite I
  let U (i : I) := g '' (K.abX i).space
  have hsub (i : I) : (K.abX i).space ⊆ K.space :=
    SimplicialComplex.zV (K.aqj i)
  have hUS (i : I) : U i ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hgS.subset ⟨z, hsub i hz, rfl⟩
  have hUK (i : I) : Qf (U i) :=
    ((K.abX i).adC
      (hK.subset (K.aqj i))).image_of_continuousOn (hgc.mono (hsub i))
  have dhF (i : I) : IsPathConnected (U i) :=
    (K.bD4 i).image' (hgc.mono (hsub i))
  have hUcover : (⋃ i, U i) = S := by
    change (⋃ i, g '' (K.abX i).space) = _
    rw [← image_iUnion, K.eCq]
    exact hgS
  have dIz : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have heq := hgi (hsub j hw) (hsub i hz) hwz
    exact disjoint_left.mp (K.c4W hij) hz (heq ▸ hw)
  have hFK (y : X) (hy : y ∈ S) : F y ∈ K.space := hKs.symm.subset ⟨y, hy, rfl⟩
  have hgF (y : X) (hy : y ∈ S) : g (F y) = y := hFi (hFg (F y) (hFK y hy))
  have xO (i : I) (x : X) (hx : x ∈ U i) : connectedComponentIn S x = U i := by
    apply Subset.antisymm
    · have hxS := hUS i hx
      have hxP : F x ∈ (K.abX i).space := by
        obtain ⟨z, hz, rfl⟩ := hx
        rw [hFg z (hsub i hz)]
        exact hz
      have hm := hFc.continuousOn.image_connectedComponentIn_subset hxS
      rw [← hKs, acr.iZ9 K hK i hxP] at hm
      intro y hy
      exact ⟨F y, hm ⟨y, hy, rfl⟩, hgF y (connectedComponentIn_subset S x hy)⟩
    · exact (dhF i).isConnected.isPreconnected.subset_connectedComponentIn hx (hUS i)
  have hopen (i : I) : ∃ O : Set X, IsOpen O ∧ U i = S ∩ O := by
    obtain ⟨O, hO, heq⟩ := rrm K hK i
    refine ⟨F ⁻¹' O, hO.preimage hFc, ?_⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hgS.subset ⟨z, hsub i hz, rfl⟩,
        by change F (g z) ∈ O; rw [hFg z (hsub i hz)]; exact (heq.symm.subset hz).2⟩
    · rintro ⟨hxS, xQ⟩
      exact ⟨F x, heq.subset ⟨hFK x hxS, xQ⟩, hgF x hxS⟩
  let r := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => U (r.symm i), ?_, ?_, ?_⟩
  · calc
      (⋃ i, U (r.symm i)) = ⋃ i, U i := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact mem_iUnion.mpr ⟨r.symm i, hi⟩
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact mem_iUnion.mpr ⟨r i, by simpa using hi⟩
      _ = S := hUcover
  · intro i j hij
    exact dIz (fun h => hij (r.symm.injective h))
  · intro i
    exact ⟨hUK (r.symm i), dhF (r.symm i), xO (r.symm i), hopen (r.symm i)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
private theorem rBV
    {U V : Set P2} {a b c : P2} (hU : c8 ℝ U {a, b})
    (hV : c8 ℝ V {b, c}) (hab : a ≠ b) (hbc : b ≠ c)
    (hUV : U ∩ V = {b}) : c8 ℝ (U ∪ V) {a, c} := by
  obtain ⟨p, hp, hp0, hp1⟩ := hU.aDH hab
  obtain ⟨q, hq, hq0, hq1⟩ := hV.aDH hbc
  exact mSq p q hp hq hp0 hp1 hq0 hq1 hUV
theorem acyZ
    {S T L R : Set P2} {a b x y : P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (hL : c8 ℝ L {x, a})
    (hR : c8 ℝ R {b, y})
    (ha : a ∈ frontier S) (hb : b ∈ frontier S)
    (hx : x ∈ frontier T) (hy : y ∈ frontier T)
    (hLS : L ∩ S = {a}) (hRS : R ∩ S = {b})
    (hLp : L \ {x} ⊆ interior T) (hRp : R \ {y} ⊆ interior T)
    (hLR : Disjoint L R) :
    ∃ D : dYY S T,
      D.x = x ∧ D.y = y ∧ D.a = a ∧ D.b = b ∧ D.left = L ∧ D.right = R := by
  have haS := hS.1 ha
  have hbS := hS.1 hb
  have hxS : x ∉ S := fun h ↦ hx.2 (hST h)
  have hyS : y ∉ S := fun h ↦ hy.2 (hST h)
  have hxL : x ∈ L := hL.1 (Or.inl rfl)
  have haL : a ∈ L := hL.1 (Or.inr rfl)
  have hbR : b ∈ R := hR.1 (Or.inl rfl)
  have hyR : y ∈ R := hR.1 (Or.inr rfl)
  have hab : a ≠ b := fun h ↦ disjoint_left.mp hLR haL (h ▸ hbR)
  have hxy : x ≠ y := fun h ↦ disjoint_left.mp hLR hxL (h ▸ hyR)
  have hxa : x ≠ a := fun h ↦ hxS (h ▸ haS)
  have hby : b ≠ y := fun h ↦ hyS (h ▸ hbS)
  obtain ⟨W, hW, hWS, hWq, hWp⟩ :=
    q3f hS ha hb hab
  have hLW : L ∩ W = {a} := by
    apply Subset.antisymm ((inter_subset_inter_right _ hWS).trans hLS.subset)
    rintro z rfl
    exact ⟨haL, hW.1 (Or.inl rfl)⟩
  have mSs : (L ∪ W) ∩ R = {b} := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, hzR⟩
      · exact (disjoint_left.mp hLR hz hzR).elim
      · exact hRS.subset ⟨hzR, hWS hz⟩
    · rintro z rfl
      exact ⟨Or.inr (hW.1 (Or.inr rfl)), hbR⟩
  have hxb : x ≠ b := fun h ↦ disjoint_left.mp hLR hxL (h ▸ hbR)
  have hZ := rBV
    (rBV hL hW hxa hab hLW) hR hxb hby mSs
  have hZS : ((L ∪ W) ∪ R) ∩ S = W := by
    ext z
    constructor
    · rintro ⟨(hz | hz) | hz, hzS⟩
      · exact (hLS.subset ⟨hz, hzS⟩) ▸ hW.1 (Or.inl rfl)
      · exact hz
      · exact (hRS.subset ⟨hz, hzS⟩) ▸ hW.1 (Or.inr rfl)
    · exact fun hz ↦ ⟨Or.inl (Or.inr hz), hWS hz⟩
  have hZp : ((L ∪ W) ∪ R) \ {x, y} ⊆ T \ frontier T := by
    rw [← hT.aYn rfl]
    intro z hz
    rcases hz.1 with (hzL | hzW) | hzR
    · exact hLp ⟨hzL, fun h ↦ hz.2 (Or.inl h)⟩
    · exact hST (hWS hzW)
    · exact hRp ⟨hzR, fun h ↦ hz.2 (Or.inr h)⟩
  have dlJ : S ⊆ T \ frontier T := by
    simpa only [hT.aYn rfl] using hST
  obtain ⟨A, B, U, V, u, v, hA, hB, hAB, mSy, hAU, hBV,
    hU, hV, hUV, gST, hu, hv, huv, mSz, huA, hvB, hSA, hSB, hup, hvp⟩ :=
    q3i hS hT dlJ hW hZ hab hxy ha hb hx hy hWp hZp hWS hZS
  have hLa : L ∩ frontier S = {a} := by
    apply Subset.antisymm
    · exact fun z hz ↦ hLS.subset ⟨hz.1, hS.1 hz.2⟩
    · rintro z rfl
      exact ⟨haL, ha⟩
  have hRb : R ∩ frontier S = {b} := by
    apply Subset.antisymm
    · exact fun z hz ↦ hRS.subset ⟨hz.1, hS.1 hz.2⟩
    · rintro z rfl
      exact ⟨hbR, hb⟩
  have hLx : L ∩ frontier T = {x} := by
    apply Subset.antisymm
    · intro z hz
      by_contra hn
      exact hz.2.2 (hLp ⟨hz.1, hn⟩)
    · rintro z rfl
      exact ⟨hxL, hx⟩
  have hRy : R ∩ frontier T = {y} := by
    apply Subset.antisymm
    · intro z hz
      by_contra hn
      exact hz.2.2 (hRp ⟨hz.1, hn⟩)
    · rintro z rfl
      exact ⟨hyR, hy⟩
  have hUS : Disjoint U S := disjoint_left.mpr fun z hz hs ↦
    (dlJ hs).2 (hUV.subset (Or.inl hz))
  have hVS : Disjoint V S := disjoint_left.mpr fun z hz hs ↦
    (dlJ hs).2 (hUV.subset (Or.inr hz))
  have dFm := rBU hS hA (huA ▸ hSA) hW
    (huA ▸ hu) hab (huA ▸ hup) hUS hLS hRS hWS haL hbR
  have hB' : c8 P2 B (V ∪ ((L ∪ W) ∪ R)) := by
    simpa only [union_comm] using hB
  have mSA : (frontier S ∩ B) \ {a, b} ⊆ B \ (V ∪ ((L ∪ W) ∪ R)) := by
    simpa only [hvB, union_comm] using hvp
  have dWT := rBU hS hB' (hvB ▸ hSB) hW
    (hvB ▸ hv) hab mSA hVS hLS hRS hWS haL hbR
  have kH (q r : Set P2) (hq : q ⊆ r) (p : P2) (hp : p ∈ q)
      (C : Set P2) (hC : C ∩ r = {p}) : q ∩ C = {p} := by
    apply Subset.antisymm
    · exact fun z hz ↦ hC.subset ⟨hz.2, hq hz.1⟩
    · rintro z rfl
      exact ⟨hp, (hC.symm.subset rfl).1⟩
  let D : dYY S T := {
    x := x, y := y, a := a, b := b
    outer := ![U, V], inner := ![u, v], left := L, right := R
    disk := ![A \ interior S, B \ interior S]
    bTI := by intro j; fin_cases j <;> assumption
    eaQ := by intro j; fin_cases j <;> assumption
    duc := hL
    dud := by simpa only [pair_comm] using hR
    xy_ne := hxy, mSt := hab, mSu := hxa, mSv := hby.symm
    kiu := hUV, kiw := huv, gUh := gST, q3g := mSz
    mSw := by
      intro j; fin_cases j
      · exact hUS.mono_right (fun z hz ↦ hS.1 (huv.subset (Or.inl hz)))
      · exact hVS.mono_right (fun z hz ↦ hS.1 (huv.subset (Or.inr hz)))
    eg3 := hLR
    kix := by
      intro j; fin_cases j
      · exact kH U _ (subset_union_left.trans hUV.subset) x (hU.1 (Or.inl rfl)) L hLx
      · exact kH V _ (subset_union_right.trans hUV.subset) x (hV.1 (Or.inl rfl)) L hLx
    kiy := by
      intro j; fin_cases j
      · exact kH U _ (subset_union_left.trans hUV.subset) y (hU.1 (Or.inr rfl)) R hRy
      · exact kH V _ (subset_union_right.trans hUV.subset) y (hV.1 (Or.inr rfl)) R hRy
    kiz := by
      intro j; fin_cases j
      · exact kH u _ (subset_union_left.trans huv.subset) a (hu.1 (Or.inl rfl)) L hLa
      · exact kH v _ (subset_union_right.trans huv.subset) a (hv.1 (Or.inl rfl)) L hLa
    kiA := by
      intro j; fin_cases j
      · exact kH u _ (subset_union_left.trans huv.subset) b (hu.1 (Or.inr rfl)) R hRb
      · exact kH v _ (subset_union_right.trans huv.subset) b (hv.1 (Or.inr rfl)) R hRb
    cV1 := by
      intro j; fin_cases j
      · change c8 P2 (A \ interior S) ((U ∪ u) ∪ (L ∪ R))
        simpa only [← huA] using dFm
      · change c8 P2 (B \ interior S) ((V ∪ v) ∪ (L ∪ R))
        simpa only [← hvB] using dWT
    cMr := by
      change (A \ interior S) ∪ (B \ interior S) = T \ interior S
      rw [← union_sdiff_distrib, hAB]
    ehK := by
      change (A \ interior S) ∩ (B \ interior S) = L ∪ R
      have hsd : (A \ interior S) ∩ (B \ interior S) = (A ∩ B) \ interior S := by
        ext z
        simp only [mem_inter_iff, mem_sdiff]
        tauto
      rw [hsd, mSy, hS.aYn rfl]
      ext z
      constructor
      · rintro ⟨(hzL | hzW) | hzR, hn⟩
        · exact Or.inl hzL
        · have bZG : z ∈ frontier S := by
            by_contra hno
            exact hn ⟨hWS hzW, hno⟩
          rcases hWq.subset ⟨hzW, bZG⟩ with rfl | rfl
          · exact Or.inl haL
          · exact Or.inr hbR
        · exact Or.inr hzR
      · intro hz
        refine ⟨hz.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr, ?_⟩
        rintro ⟨hzS, hn⟩
        rcases hz with hz | hz
        · exact hn ((hLS.subset ⟨hz, hzS⟩) ▸ ha)
        · exact hn ((hRS.subset ⟨hz, hzS⟩) ▸ hb) }
  exact ⟨D, rfl, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K K₀ K₁ : SimplicialComplex ℝ V} {j ajg : V → t.Carrier}
  {Q : Qb t.Carrier E}
  {B : Qb s.Carrier E} {J : SimplicialComplex ℝ E}
  {N : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
namespace bjO
variable (m : bjO step K K₀ K₁ j Q B J N R wS boundary)
def e3g : Set E := interior m.support.space ∩ m.bQZ.spaceᶜ
omit [FiniteDimensional ℝ V] in
theorem mWG : IsOpen m.e3g :=
  isOpen_interior.inter (m.bQZ.adC
    m.f9N).isClosed.isOpen_compl
theorem acxD
    (hK₀ : K₀ ≤ K) (hK₁ : K₁ ≤ K) (hji : InjOn j K.space)
    (heq : EqOn ajg (m.ambient 1 ∘ j) K₁.space)
    {x : V} (hx : x ∈ K₁.space) (ajL : x ∉ K₀.space) (hxQ : j x ∈ Q.source) :
    Q (ajg x) ∈ m.e3g := by
  have hsupport := m.ehh x hx ajL
  have jU := m.c48 heq hx hxQ (interior_subset hsupport)
  refine ⟨?_, ?_⟩
  · rw [jU]
    have himage := (m.coordinates.map 1).image_interior m.support.space
    have bgY := himage.trans (congrArg interior (m.coordinates.carrier 1))
    exact bgY.subset (mem_image_of_mem _ hsupport)
  · intro hw
    have nT := m.coordinates.a4Q 1 _ hw
    have aap := (m.coordinates.map 1).injective (jU.symm.trans nT.symm)
    rw [m.ci5] at hw
    obtain ⟨⟨_, ⟨⟨y, hy, rfl⟩, hyQ⟩, bx2⟩, _⟩ := hw
    have iUl := Q.injOn hxQ hyQ (aap.trans bx2.symm)
    have hxy := hji (SimplicialComplex.zV hK₁ hx)
      (SimplicialComplex.zV hK₀ hy) iUl
    exact ajL (hxy.symm ▸ hy)
theorem acxF
    (heq : EqOn ajg (m.ambient 1 ∘ j) K₁.space)
    {x : V} (hx : x ∈ K₁.space) (hxQ : j x ∈ Q.source)
    (acxG : Q (ajg x) ∈ m.support.space) :
    Q (j x) ∈ m.support.space ∧
      Q (ajg x) = m.coordinates.map 1 (Q (j x)) := by
  have hxC : Q (j x) ∈ m.support.space := by
    by_contra hn
    have hout : j x ∉ Q.symm '' m.support.space := by
      rintro ⟨z, hz, hzj⟩
      apply hn
      have hzQ := Q.right_inv (m.cVO hz)
      rw [hzj] at hzQ
      exact hzQ.symm ▸ hz
    have hext := m.exterior 1 (x := j x) hout
    have aap : ajg x = j x := (heq hx).trans hext
    exact hn (aap ▸ acxG)
  exact ⟨hxC, m.c48 heq hx hxQ hxC⟩
theorem mWH
    {face : Finset V}
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    (heq : EqOn ajg (m.ambient 1 ∘ j) K₁.space)
    (rBF : MapsTo j (convexHull ℝ (face : Set V)) Q.source)
    (acxH : MapsTo ajg (convexHull ℝ (face : Set V)) Q.source)
    (hval : ∀ x, Q x = B (step.projection (step.inclusion x)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {z : E} (hz : z ∈ m.e3g) :
    z ∈ m.coordinates.map 1 '' m.aJV.space ↔
      z ∈ B '' (((step.projection ∘ step.inclusion) ∘ ajg) ''
        convexHull ℝ (face : Set V) ∩ B.source) := by
  rw [m.dux]
  constructor
  · rintro ⟨w, hw, hwz⟩
    rw [m.ayU] at hw
    obtain ⟨⟨_, ⟨⟨q, cMD, rfl⟩, hqQ⟩, hqw⟩, hwJ⟩ := hw
    have bEZ : q ∉ K₀.space := by
      intro d6A
      have aZh : w ∈ m.bQZ.space := by
        rw [m.ci5]
        exact ⟨⟨j q, ⟨mem_image_of_mem _ d6A, hqQ⟩, hqw⟩, hwJ⟩
      exact hz.2 ((m.coordinates.a4Q 1 w aZh).symm.trans hwz ▸ aZh)
    have aRd := (hsucc.subset cMD).resolve_left bEZ
    have biv : Q (ajg q) = z :=
      (m.c48 heq cMD hqQ (hqw.symm ▸ hwJ)).trans
        ((congrArg (m.coordinates.map 1) hqw).trans hwz)
    exact ⟨step.projection (step.inclusion (ajg q)),
      ⟨mem_image_of_mem _ aRd, hmaps (acxH aRd)⟩,
      (hval (ajg q)).symm.trans biv⟩
  · rintro ⟨_, ⟨⟨q, aRd, rfl⟩, _⟩, hqz⟩
    have cMD := hsucc.symm.subset (Or.inr aRd)
    have jU : Q (ajg q) = z := (hval (ajg q)).trans hqz
    obtain ⟨hsupport, hvalue⟩ := m.acxF heq cMD
      (rBF aRd) (jU.symm ▸ interior_subset hz.1)
    refine ⟨Q (j q), ?_, hvalue.symm.trans jU⟩
    rw [m.ayU]
    exact ⟨⟨j q, ⟨mem_image_of_mem _ cMD, rBF aRd⟩, rfl⟩, hsupport⟩
theorem mWI
    (heq : EqOn ajg j K₀.space) (old : K₀.faces)
    {z : E} (hz : z ∈ m.e3g) :
    z ∈ (m.targets old).space ↔
      z ∈ B '' (((step.projection ∘ step.inclusion) ∘ ajg) ''
        convexHull ℝ (old.val : Set V) ∩ B.source) := by
  rw [m.dII heq old]
  exact and_iff_left (interior_subset hz.1)
end bjO
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {U V M ι : Type*} [Qa U] [Qc ℝ U]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.mWC
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    (hcard : ∀ c ∈ K.faces, c.card ≤ 3) (hK₀ : K₀ ≤ K)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    {Q : Qb t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    {B : Qb s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {N : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (m : bjO step K K₀ K₁ j Q B J N R wS boundary)
    (old : K₀.faces) {a b : Finset V3}
    (ha : a ∈ m.aJV.faces) (ha0 : a ∉ m.aH3.faces)
    (hb : b ∈ (m.targets old).faces) (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hspan : affineSpan ℝ (m.coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) = ⊤)
    {p : V3} (hpa : p ∈ intrinsicInterior ℝ
      (convexHull ℝ (m.coordinates.map 1 '' (a : Set V3))))
    (hpb : p ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)))
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qb V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ m.coordinates.map 1 '' m.aJV.space ↔ (H z).2 = 0) ∧
      ∀ z ∈ H.source, z ∈ (m.targets old).space ↔ (H z).1.1 = 0 := by
  classical
  let F := m.coordinates.map 1
  have hF : m.aJV.n9 F := fun c hc => m.bQ6 c (m.cw6 hc)
  let A := hF.afc F.injective.injOn
  have hAf : A.faces.Finite := hF.apx F.injective.injOn
    (m.duy.subset m.cw6)
  have hAs : A.space = F '' m.aJV.space := hF.akX F.injective.injOn
  have hAa : a.image F ∈ A.faces := by
    rw [hF.aq0 F.injective.injOn]
    exact ⟨a, ha, rfl⟩
  have c7n : (a.image F).card = 3 := (Finset.card_image_of_injective _ F.injective).trans ha3
  obtain ⟨_, _, _, _, hfree⟩ := m.e3a hK n8 hsucc hj hQ
  have dpe : ∀ c ∈ A.faces, a.image F ⊆ c → c = a.image F := by
    intro c hc hac
    rw [hF.aq0 F.injective.injOn] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    have had : a ⊆ d := (Finset.image_subset_image_iff F.injective).mp hac
    have hd0 : d ∉ m.aH3.faces := by
      intro hd0
      exact ha0 (m.aH3.down_closed hd0 had (m.aJV.nonempty_of_mem_faces ha))
    have hd3 := (hfree d hd hd0).2.trans (hcard _ n8)
    have heq : a = d := Finset.eq_of_subset_of_card_le had (by omega)
    exact congrArg (fun d : Finset V3 => d.image F) heq.symm
  have cRM : ∀ c ∈ (m.targets old).faces, b ⊆ c → c = b := by
    intro c hc hbc
    have hc3 := (m.eDw old c hc).trans (hcard _ (hK₀ old.property))
    exact (Finset.eq_of_subset_of_card_le hbc (by omega)).symm
  have mWD : affineSpan ℝ ((a.image F : Set V3) ∪ (b : Set V3)) = ⊤ := by
    simpa only [Finset.coe_image] using hspan
  have hpa' : p ∈ intrinsicInterior ℝ (convexHull ℝ (a.image F : Set V3)) := by
    simpa only [Finset.coe_image] using hpa
  obtain ⟨H, hpH, hHO, hH0, hH, hHi, hHA, hHB⟩ :=
    A.mWE (by simp) (m.targets old)
      hAf (m.cMA old) hAa hb c7n hb3 dpe cRM mWD hpa' hpb hO hpO
  refine ⟨H, hpH, hHO, hH0, hH, hHi, ?_, hHB⟩
  intro z hz
  rw [← hAs]
  exact hHA z hz
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.iUG
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK₀ : K₀ ≤ K)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {j ajg : V → t.Carrier} (hji : InjOn j K.space)
    {Q : Qb t.Carrier V3}
    (hjQ : MapsTo j (convexHull ℝ (face : Set V)) Q.source)
    {B : Qb s.Carrier V3}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    (old : K₀.faces) {x y : V}
    (hx : x ∈ convexHull ℝ (face : Set V)) (ajL : x ∉ K₀.space)
    (hy : y ∈ convexHull ℝ (old.val : Set V))
    (hpair : step.projection (step.inclusion (ajg x)) =
      step.projection (step.inclusion (ajg y))) :
    ajg x ∈ Q.source ∧ step.projection (step.inclusion (ajg y)) ∈ B.source ∧
      Q (ajg x) = B (step.projection (step.inclusion (ajg y))) ∧
      Q (ajg x) ∈ motion.support.space ∧
      Q (ajg x) ∈ motion.coordinates.map 1 '' motion.source.space ∧
      Q (ajg x) ∉ motion.bQZ.space ∧
      Q (ajg x) ∈ (motion.targets old).space := by
  have aPb : x ∈ K₁.space := hsucc.symm.subset (Or.inr hx)
  have hxQ := hjQ hx
  have hxC : Q (j x) ∈ motion.support.space :=
    interior_subset (motion.ehh x aPb ajL)
  have hvalue : Q (ajg x) = motion.coordinates.map 1 (Q (j x)) :=
    motion.c48 hnext aPb hxQ hxC
  have hwC : Q (ajg x) ∈ motion.support.space := by
    rw [hvalue]
    exact (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  have dIG : ajg x = Q.symm (motion.coordinates.map 1 (Q (j x))) :=
    (hnext aPb).trans (motion.dgU 1 hxQ)
  have cVN : ajg x ∈ Q.source := by
    rw [dIG]
    apply Q.map_target
    apply motion.cVO
    rwa [← hvalue]
  have hyB : step.projection (step.inclusion (ajg y)) ∈ B.source := by
    rw [← hpair]
    exact hmaps cVN
  have agh : Q (ajg x) = B (step.projection (step.inclusion (ajg y))) := by
    rw [hval, hpair]
  refine ⟨cVN, hyB, agh, hwC, ?_, ?_, ?_⟩
  · refine ⟨Q (j x), ?_, hvalue.symm⟩
    rw [motion.ayU]
    exact ⟨⟨j x, ⟨mem_image_of_mem j aPb, hxQ⟩, rfl⟩, hxC⟩
  · intro aZh
    have hfix : motion.coordinates.map 1 (Q (ajg x)) = Q (ajg x) :=
      motion.coordinates.a4Q 1 (Q (ajg x)) aZh
    have aap : Q (j x) = Q (ajg x) := (motion.coordinates.map 1).injective
      (hvalue.symm.trans hfix.symm)
    rw [motion.ci5] at aZh
    obtain ⟨⟨v, ⟨⟨cwP, iUH, rfl⟩, dIH⟩, jU⟩, _⟩ := aZh
    have hjx : j x = j cwP := Q.injOn hxQ dIH (aap.trans jU.symm)
    have hxx : x = cwP := hji (K.convexHull_subset_space n8 hx)
      (SimplicialComplex.zV hK₀ iUH) hjx
    exact ajL (hxx.symm ▸ iUH)
  · rw [motion.dII hold old]
    exact ⟨⟨step.projection (step.inclusion (ajg y)),
      ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ ajg) hy, hyB⟩,
      agh.symm⟩, hwC⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.iQM
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    {Q : Qb t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    {B : Qb s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    (cwQ : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (bXi : ∀ c ∈ A.faces, c.card ≤ 2)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces) :
    ∃ T : Finset (AffineSubspace ℝ V3),
      (∀ L ∈ T,
        (∃ a b : Finset V3, a ∈ motion.aJV.faces ∧
          b ∈ (motion.targets old).faces ∧
          L = affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
            affineSpan ℝ (b : Set V3)) ∧
        Module.finrank ℝ L.direction ≤ 1 ∧
        (boundary = true → Module.finrank ℝ L.direction = 0) ∧
        ((face.card ≤ 2 ∨ old.val.card ≤ 2) → Module.finrank ℝ L.direction = 0)) ∧
      ∀ w ∈ motion.coordinates.map 1 '' motion.source.space,
        w ∉ motion.bQZ.space → w ∈ (motion.targets old).space →
        ∃ L ∈ T, w ∈ L := by
  classical
  let candidates : Set (Finset V3 × Finset V3) :=
    motion.aJV.faces ×ˢ (motion.targets old).faces
  let overlap (p : Finset V3 × Finset V3) : AffineSubspace ℝ V3 :=
    affineSpan ℝ (motion.coordinates.map 1 '' (p.1 : Set V3)) ⊓
      affineSpan ℝ (p.2 : Set V3)
  let good : Set (Finset V3 × Finset V3) := candidates ∩
    {p | Module.finrank ℝ (overlap p).direction ≤ 1 ∧
      (boundary = true → Module.finrank ℝ (overlap p).direction = 0) ∧
      ((face.card ≤ 2 ∨ old.val.card ≤ 2) →
        Module.finrank ℝ (overlap p).direction = 0)}
  have hfinite : candidates.Finite :=
    (motion.duy.subset motion.cw6).prod (motion.cMA old)
  have adX : good.Finite := hfinite.subset inter_subset_left
  let T := (adX.image overlap).toFinset
  refine ⟨T, ?_, ?_⟩
  · intro L hL
    obtain ⟨p, hp, rfl⟩ := (adX.image overlap).mem_toFinset.mp hL
    exact ⟨⟨p.1, p.2, hp.1.1, hp.1.2, rfl⟩, hp.2⟩
  · intro w hsource hfree htarget
    obtain ⟨a, b, ha, ha0, hb, hwa, hwb, _, cpK, hrank⟩ :=
      motion.f9L old hsource hfree htarget
    obtain ⟨_, _, _, _, hbound⟩ :=
      motion.e3a hK n8 hsucc hj hQ
    have e3H := motion.mPD cwQ A bXi n8
      (hK₀ old.property) hmarked (hbound a ha ha0).2 cpK hrank
    have mZP : (a, b) ∈ good :=
      ⟨⟨ha, hb⟩, e3H.2.2.1, e3H.2.2.2.1, e3H.2.2.2.2.1⟩
    refine ⟨overlap (a, b), (adX.image overlap).mem_toFinset.mpr
      (mem_image_of_mem overlap mZP), ?_⟩
    exact ⟨convexHull_subset_affineSpan
      (s := motion.coordinates.map 1 '' (a : Set V3)) (intrinsicInterior_subset hwa),
      convexHull_subset_affineSpan (s := (b : Set V3)) (intrinsicInterior_subset hwb)⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acxB
    {s t : Stage e S f r C} (step : Step s t)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space => j x)) :
    ∃ (L : SimplicialComplex ℝ (V × V)) (G : SimplicialComplex ℝ V)
      (H : L.space ≃ₜ G.space),
      L.faces.Finite ∧ G.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        step.projection (step.inclusion (j z.1)) =
          step.projection (step.inclusion (j z.2)) ∧ z.1 ≠ z.2} ∧
      G.space = {x | x ∈ K.space ∧ ∃ y ∈ K.space, x ≠ y ∧
        step.projection (step.inclusion (j x)) = step.projection (step.inclusion (j y))} ∧
      H.f8 ∧ H.symm.f8 ∧ ∀ z : L.space, (H z : V) = z.val.1 := by
  obtain ⟨_, _, L, _, hL, _, hLs, _⟩ := step.kj3 K hK hj hji
  let p : K.space → s.Carrier := fun x => step.projection (step.inclusion (j x))
  have j4 : Function.Injective (fun x : K.space => step.inclusion (j x)) :=
    step.cTR.isEmbedding.injective.comp hji.injective
  have aiS (y : s.Carrier) : (p ⁻¹' {y}).Finite ∧ (p ⁻¹' {y}).ncard ≤ 2 := by
    have hfinite : (step.projection ⁻¹' {y}).Finite :=
      finite_of_ncard_pos (by rw [step.two y]; norm_num)
    have hbound := j4.mOm hfinite
    exact ⟨hbound.1, hbound.2.trans_eq (step.two y)⟩
  have fO : InjOn Prod.fst L.space := by
    intro z hz w hw heq
    rw [hLs] at hz hw
    let z' : K.space × K.space := (⟨z.1, hz.1⟩, ⟨z.2, hz.2.1⟩)
    let w' : K.space × K.space := (⟨w.1, hw.1⟩, ⟨w.2, hw.2.1⟩)
    have hz' : p z'.1 = p z'.2 ∧ z'.1 ≠ z'.2 :=
      ⟨hz.2.2.1, fun h => hz.2.2.2 (congrArg Subtype.val h)⟩
    have hw' : p w'.1 = p w'.2 ∧ w'.1 ≠ w'.2 :=
      ⟨hw.2.2.1, fun h => hw.2.2.2 (congrArg Subtype.val h)⟩
    have hzw : z' = w' := Function.rb6 (f := p)
      (fun y => (aiS y).1) (fun y => (aiS y).2)
      hz' hw'
      (Subtype.ext heq)
    exact Prod.ext heq (congrArg (fun q : K.space × K.space => (q.2 : V)) hzw)
  let first : V × V →ᴬ[ℝ] V := (ContinuousLinearMap.fst ℝ V V).toContinuousAffineMap
  have q7 := L.wY first
  let G := q7.afc fO
  have hG : G.faces.Finite := q7.apx fO hL
  have hGs : G.space = Prod.fst '' L.space := q7.akX fO
  have hPL := q7.afb hL
  obtain ⟨H₀, hH₀, f9D⟩ := hPL.akI fO
  let H : L.space ≃ₜ G.space := H₀.trans (Homeomorph.setCongr hGs.symm)
  have hH : H.f8 := hH₀.trans (Homeomorph.cD4 hGs.symm G hG hGs)
  refine ⟨L, G, H, hL, hG, hLs, ?_, hH, hH.symm, f9D⟩
  rw [hGs, hLs]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, z.2, hz.2.1, hz.2.2.2, hz.2.2.1⟩
  · rintro ⟨hx, y, hy, hne, heq⟩
    exact ⟨(x, y), ⟨hx, hy, heq, hne⟩, rfl⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.iTV
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {j ajg : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : InjOn j K.space)
    {Q : Qb t.Carrier E}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    {B : Qb s.Carrier E}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ E} {U : K.faces → Set t.Carrier}
    {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    {x y : V} (hx : x ∈ convexHull ℝ (face : Set V)) (ajL : x ∉ K₀.space)
    (hxQ : j x ∈ Q.source)
    (old : K₀.faces) (hy : y ∈ convexHull ℝ (old.val : Set V))
    (hxy : step.projection (step.inclusion (ajg x)) =
      step.projection (step.inclusion (ajg y))) :
    ∃ a b : Finset E,
      a ∈ motion.aJV.faces ∧ a ∉ motion.aH3.faces ∧
      b ∈ (motion.targets old).faces ∧
      Q (ajg x) ∈ intrinsicInterior ℝ
        (convexHull ℝ (motion.coordinates.map 1 '' (a : Set E))) ∧
      B (step.projection (step.inclusion (ajg y))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set E)) ∧
      a.card ≤ face.card ∧ b.card ≤ old.val.card ∧
      affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E) ∪ (b : Set E)) =
        motion.plane ∧
      Module.finrank ℝ ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E)) ⊓
        affineSpan ℝ (b : Set E)).direction) + Module.finrank ℝ motion.plane.direction =
        (a.card - 1) + (b.card - 1) := by
  have aPb : x ∈ K₁.space := hsucc.symm.subset (Or.inr hx)
  have hxC : Q (j x) ∈ motion.support.space :=
    interior_subset (motion.ehh x aPb ajL)
  have hxK : x ∈ K.space := K.convexHull_subset_space n8 hx
  let w := Q (ajg x)
  have c35 : w = motion.coordinates.map 1 (Q (j x)) :=
    motion.c48 hnext aPb hxQ hxC
  have hwC : w ∈ motion.support.space := by
    rw [c35]
    exact (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  have dIG : ajg x = Q.symm (motion.coordinates.map 1 (Q (j x))) :=
    (hnext aPb).trans (motion.dgU 1 hxQ)
  have cVN : ajg x ∈ Q.source := by
    rw [dIG]
    apply Q.map_target
    apply motion.cVO
    rw [← c35]
    exact hwC
  have hsource : w ∈ motion.coordinates.map 1 '' motion.source.space := by
    refine ⟨Q (j x), ?_, c35.symm⟩
    rw [motion.ayU]
    exact ⟨⟨j x, ⟨mem_image_of_mem j aPb, hxQ⟩, rfl⟩, hxC⟩
  have hfree : w ∉ motion.bQZ.space := by
    intro aZh
    have nT : motion.coordinates.map 1 w = w :=
      motion.coordinates.a4Q 1 w aZh
    have aap : Q (j x) = w := (motion.coordinates.map 1).injective
      (c35.symm.trans nT.symm)
    rw [motion.ci5] at aZh
    obtain ⟨⟨z, ⟨⟨cwP, fvT, rfl⟩, dIH⟩, hvalue⟩, _⟩ := aZh
    have hjx : j x = j cwP := Q.injOn hxQ dIH (aap.trans hvalue.symm)
    have hxx : x = cwP := hji hxK
      (SimplicialComplex.zV hK₀ fvT) hjx
    exact ajL (hxx.symm ▸ fvT)
  have agh : w = B (step.projection (step.inclusion (ajg y))) := by
    change Q (ajg x) = B (step.projection (step.inclusion (ajg y)))
    rw [hval, hxy]
  have htarget : w ∈ (motion.targets old).space := by
    rw [motion.dII hold old]
    refine ⟨⟨step.projection (step.inclusion (ajg y)), ?_, agh.symm⟩, hwC⟩
    refine ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ ajg) hy, ?_⟩
    have hyB := hmaps cVN
    change step.projection (step.inclusion (ajg x)) ∈ B.source at hyB
    rwa [hxy] at hyB
  obtain ⟨a, b, ha, ha0, hb, hwa, hwb, hspan, cpK, hrank⟩ :=
    motion.f9L old hsource hfree htarget
  obtain ⟨L, _, _, _, hbound⟩ :=
    motion.e3a hK n8 hsucc hj hQ
  refine ⟨a, b, ha, ha0, hb, hwa, ?_, (hbound a ha ha0).2, cpK, hspan, hrank⟩
  rw [← agh]
  exact hwb
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem arZ.mZK
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] {aqs : Set E}
    {e : ι → Qb X V3} {f : E → X} {R : Set X} {x y : E}
    (C : arZ e f aqs R x y) :
    ∃ D : arZ e f aqs R x y, x ∈ D.left ∧ y ∈ D.right := by
  rcases C.labels with h | h
  · exact ⟨C, h⟩
  let L : V3 ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 1)
  have hL0 (z : V3) : L z 0 = z 1 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hL1 (z : V3) : L z 1 = z 0 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hL2 (z : V3) : L z 2 = z 2 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
      Equiv.swap_apply_def, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  let T := C.chart.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hTs : T.source = C.chart.source := by
    ext z
    simp [T]
  have hTv (z : X) : T z = L (C.chart z) := rfl
  have hPL (k : ι) : (e k).symm.trans T ∈ jz V3 := by
    let W := (e k).symm.trans C.chart
    have hW : k7 W W.source :=
      (amL _).mp (C.compatible k)
    have hcomp := (adV
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp hW
    apply (amL _).mpr
    exact hcomp.mono ((e k).symm.trans T).open_source
      (fun z hz ↦ ⟨⟨hz.1, hTs.subset hz.2⟩, mem_univ _⟩)
  refine ⟨{
    chart := T
    left := C.right
    right := C.left
    b7Z := C.b70
    b70 := C.b7Z
    bEg := C.bEh
    bEh := C.bEg
    disjoint := C.disjoint.symm
    labels := Or.inl h
    point := hTs.symm ▸ C.point
    brY := C.brZ
    brZ := C.brY
    aS1 := by rw [hTs, C.aS1, union_comm]
    compatible := hPL
    blR := by
      intro z hz
      rw [hTv, hL0]
      exact C.blS z (hTs.subset hz)
    blS := by
      intro z hz
      rw [hTv, hL1]
      exact C.blR z (hTs.subset hz)
    region := by
      rcases C.region with hin | hout
      · exact Or.inl (hTs.subset.trans hin)
      · right
        constructor <;> intro z hz <;> rw [hTv, hL2]
        · exact hout.1 z (hTs.subset hz)
        · exact hout.2 z (hTs.subset hz)
  }, h⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
theorem qSE
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {d q W C : Set E} {a b : E}
    (hd : c8 (ℝ × ℝ) d q) (hW : c8 ℝ W {a, b})
    (hWq : W ⊆ q) (hab : a ≠ b)
    (hC : Qf C) (hCd : C ⊆ d \ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : E → ℝ) (K : Set E), fF w d ∧
      Qf K ∧ K ⊆ d \ W ∧ C ⊆ K ∧
      (∀ x ∈ d, 0 ≤ w x ∧ w x ≤ ε) ∧
      (∀ x ∈ C, 0 < w x) ∧ (∀ x ∈ d \ K, w x = 0) := by
  obtain ⟨v, hv, hbound⟩ := acwo hd hW hWq hab
  have hpos (x : E) (hx : x ∈ C) : 0 < v x :=
    lt_of_le_of_ne (hbound x (hCd hx).1).1
      (Ne.symm (fun hz ↦ (hCd hx).2 ((hbound x (hCd hx).1).2.2.mp hz)))
  obtain ⟨m, hm, hmin⟩ := hC.exists_forall_le'
    (hv.continuousOn.mono (fun _ hx ↦ (hCd hx).1)) hpos
  let δ := min (m / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos hm) (by norm_num)
  have hδm : δ < m := (min_le_left _ _).trans_lt (half_lt_self hm)
  let K := {x ∈ d | δ ≤ v x}
  have hK : Qf K := hd.isCompact.of_isClosed_subset
    (hv.continuousOn.preimage_isClosed_of_isClosed hd.isCompact.isClosed isClosed_Ici)
    inter_subset_left
  have hKd : K ⊆ d \ W := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxW
    have hz := (hbound x hx.1).2.2.mpr hxW
    exact (not_le_of_gt hδ) (hz ▸ hx.2)
  have hCK : C ⊆ K := fun x hx ↦ ⟨(hCd hx).1, hδm.le.trans (hmin x hx)⟩
  let w : E → ℝ := fun x ↦ ε * max 0 (v x - δ)
  let shift : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ δ
  have hw : fF w d :=
    ((hv.postcomp shift).cdm.postcomp
      (ε • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ ↦ rfl)
  refine ⟨w, K, hw, hK, hKd, hCK, ?_, ?_, ?_⟩
  · intro x hx
    have j4 : max 0 (v x - δ) ≤ 1 := max_le (by norm_num) (by linarith [(hbound x hx).2.1])
    exact ⟨mul_nonneg hε.le (le_max_left _ _),
      (mul_le_mul_of_nonneg_left j4 hε.le).trans_eq (mul_one _)⟩
  · intro x hx
    exact mul_pos hε (lt_max_of_lt_right (sub_pos.mpr (hδm.trans_le (hmin x hx))))
  · intro x hx
    have hlt : v x < δ := lt_of_not_ge (fun hh ↦ hx.2 ⟨hx.1, hh⟩)
    change ε * max 0 (v x - δ) = 0
    rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero]
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry SignType
namespace PoincareMT.aY.dO.Annuli.aqN
private theorem rxq {X Y : Type*} [Qd X]
    {s : Set X} (hs : IsOpen s) (f : s → Y) (hf : IsLocallyConstant f) (p : s) :
    ∃ U, IsOpen U ∧ (p : X) ∈ U ∧ U ⊆ s ∧
      ∀ q : s, (q : X) ∈ U → f q = f p := by
  obtain ⟨V, hV, hp, hc⟩ := (IsLocallyConstant.iff_exists_open _).mp hf p
  refine ⟨Subtype.val '' V, hs.isOpenMap_subtype_val _ hV, ⟨p, hp, rfl⟩,
    ?_, ?_⟩
  · rintro _ ⟨q, _, rfl⟩
    exact q.property
  · intro q hq
    obtain ⟨r, hr, he⟩ := hq
    have : r = q := Subtype.ext he
    subst r
    exact hc q hr
private theorem acjR
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (h : Qb E E) (hh : h ∈ jz E)
    {W : Set E} (hW : IsOpen W) (hp : (h.source ∩ W).Nonempty) :
    ∃ (A : E ≃ᴬ[ℝ] E) (V : Set E), IsOpen V ∧ V.Nonempty ∧
      V ⊆ h.source ∩ W ∧ EqOn h A V := by
  obtain ⟨p, hps, hpW⟩ := hp
  let r := h.restr W
  have hr : r ∈ jz E := closedUnderRestriction' hh hW
  have hpr : p ∈ r.source := ⟨hps, by simpa [hW.interior_eq] using hpW⟩
  obtain ⟨B, K, hK, hpK, hKs, hf, t, ht, htc, hpt, hB⟩ :=
    eDZ r hr hpr
  let b := (K.indep ht).bY5 htc
  have hspan : affineSpan ℝ (t : Set E) = ⊤ := by simpa [b] using b.tot
  have hBi : Function.Injective B := by
    have hi : InjOn B (convexHull ℝ (t : Set E)) := by
      intro x hx y hy he
      exact r.injOn (hKs (K.convexHull_subset_space ht hx))
        (hKs (K.convexHull_subset_space ht hy)) ((hB hx).trans (he.trans (hB hy).symm))
    have hall := B.toAffineMap.bYI
      (convex_convexHull ℝ _) ⟨p, hpt⟩ hi
    rw [affineSpan_convexHull, hspan] at hall
    exact fun x y he => hall (by simp) (by simp) he
  have hBs : Function.Surjective B := B.toAffineMap.linear_surjective_iff.mp
    (LinearMap.surjective_of_injective (B.toAffineMap.linear_injective_iff.mpr hBi))
  let e := AffineEquiv.ofBijective (φ := B.toAffineMap) ⟨hBi, hBs⟩
  let A : E ≃ᴬ[ℝ] E := { e with
    continuous_toFun := B.continuous
    continuous_invFun := e.symm.toAffineMap.continuous_of_finiteDimensional }
  refine ⟨A, interior (convexHull ℝ (t : Set E)), isOpen_interior,
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan, ?_, ?_⟩
  · intro x hx
    have hs := hKs (K.convexHull_subset_space ht (interior_subset hx))
    exact ⟨hs.1, interior_subset hs.2⟩
  · intro x hx
    exact hB (interior_subset hx)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem acjS
    (h : Qb C3 C3)
    (hh : h ∈ jz C3)
    (hpair : ∀ z ∈ h.source, (h z).2 = 0 ↔ z.2 = 0)
    (h₀ : Qb P2 P2)
    (hh₀ : h₀ ∈ jz P2)
    (azZ : ∀ z ∈ h₀.source, (z, (0 : ℝ)) ∈ h.source →
      h (z, 0) = (h₀ z, 0))
    (p : {p : P2 // (p, (0 : ℝ)) ∈ h.source}) (hp₀ : (p : P2) ∈ h₀.source) :
    aIV h hh ⟨(p, 0), p.property⟩ =
      aIV h₀ hh₀ ⟨p, hp₀⟩ * amA.e3I h hpair p := by
  obtain ⟨U, hU, hpU, hUs, hUc⟩ := rxq h.open_source
    (aIV h hh) (iWf h hh) ⟨(p, 0), p.property⟩
  obtain ⟨V, hV, hpV, hVs, hVc⟩ := rxq h₀.open_source
    (aIV h₀ hh₀) (iWf h₀ hh₀) ⟨p, hp₀⟩
  obtain ⟨W, hW, hpW, acjT⟩ :=
    (amA.gV6 h hpair p).exists_open
  let T := ((fun z : P2 => (z, (0 : ℝ))) ⁻¹' U) ∩ (V ∩ W)
  have hT : IsOpen T := (hU.preimage (continuous_id.prodMk continuous_const)).inter
    (hV.inter hW)
  obtain ⟨A, O, hO, ⟨q, hqO⟩, hOs, hA⟩ := acjR h₀ hh₀ hT
    ⟨p, hp₀, hpU, hpV, hpW⟩
  have hqT := (hOs hqO).2
  have hq : (q, (0 : ℝ)) ∈ h.source := hUs hqT.1
  let r := h.restr (Prod.fst ⁻¹' O)
  have hOr : IsOpen (Prod.fst ⁻¹' O : Set C3) := hO.preimage continuous_fst
  have hr : r ∈ jz C3 := closedUnderRestriction' hh hOr
  have hqr : (q, (0 : ℝ)) ∈ r.source :=
    ⟨hq, by simpa only [hOr.interior_eq, mem_preimage, Prod.fst] using hqO⟩
  have krl : ∀ z ∈ r.source, (r z).2 = 0 ↔ z.2 = 0 :=
    fun z hz => hpair z hz.1
  have acjU : ∀ z ∈ r.source, z.2 = 0 → r z = (A z.1, 0) := by
    intro z hz hz0
    have hzO : z.1 ∈ O := (interior_subset hz.2 : z ∈ Prod.fst ⁻¹' O)
    have he : z = (z.1, (0 : ℝ)) := Prod.ext rfl hz0
    change h z = _
    rw [he, azZ z.1 (hOs hzO).1 (by simpa only [← he] using hz.1), hA hzO]
  have xg := acjV r hr krl A
    acjU ⟨q, hqr⟩
  have hnormal : amA.e3I r krl ⟨q, hqr⟩ =
      amA.e3I h hpair p := by
    obtain ⟨hs, Z, hZ, hqZ, hZs, hsign⟩ :=
      amA.gV6 r krl ⟨q, hqr⟩
    have hn : amA.bwU h q
        (amA.e3I r krl ⟨q, hqr⟩) :=
      ⟨hs, Z, hZ, hqZ, fun z hz => (hZs hz).1, hsign⟩
    exact hn.unique (acjT q hqT.2.2)
  have acjW : aIV h₀ hh₀ ⟨q, (hOs hqO).1⟩ =
      SignType.sign (LinearMap.det A.toContinuousAffineMap.toAffineMap.linear) := by
    have hAP : A.toHomeomorph.toOpenPartialHomeomorph ∈ jz P2 :=
      ⟨adV A.toContinuousAffineMap isOpen_univ,
        adV A.symm.toContinuousAffineMap isOpen_univ⟩
    exact (e3h h₀ A.toHomeomorph.toOpenPartialHomeomorph
      hh₀ hAP (hOs hqO).1 (mem_univ _) hO hqO hA).trans
        (rgN A hAP ⟨q, mem_univ _⟩)
  rw [kl0 h hh hOr ⟨(q, 0), hqr⟩, hnormal,
    ← acjW, hUc ⟨(q, 0), hq⟩ hqT.1, hVc ⟨q, (hOs hqO).1⟩ hqT.2.1] at xg
  exact xg
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
def aBN (g : E → F) (x : E) : E × F := (x, g x)
theorem geR (g : E → F) : Function.Injective (aBN g) :=
  fun _ _ h ↦ congrArg Prod.fst h
@[simp] theorem nh5 (g : E → F) (s : Set E) (x : E) :
    aBN g x ∈ aBN g '' s ↔ x ∈ s := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact geR g hyx ▸ hy
  · exact mem_image_of_mem (aBN g)
theorem ktR {g : E → F} {s : Set E}
    (hg : fF g s) : fF (aBN g) s := by
  have hid : fF (id : E → E) s := by
    obtain ⟨K, hK, hKs, _⟩ := hg
    exact ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ E)⟩
  exact hid.prod_mk hg
def cFl (g : ι → E → F) (k : ι → (E × F) → ℝ)
    (s : Set (E × F)) (u : ι → Set E) : Set ((E × F) × (ι → ℝ)) :=
  cXf k s (fun i ↦ aBN (g i) '' u i) Finset.univ
def fyY (g : ι → E → F) (k : ι → (E × F) → ℝ)
    (b : Set (E × F)) (r d : ι → Set E) (a z : ι → E) :
    Set ((E × F) × (ι → ℝ)) :=
  d0Q k b (fun i ↦ aBN (g i) '' r i)
    (fun i ↦ aBN (g i) '' d i)
    (fun i ↦ aBN (g i) (a i)) (fun i ↦ aBN (g i) (z i)) Finset.univ
noncomputable def cjA (g : ι → E → F) (k : ι → (E × F) → ℝ)
    (i : ι) : E → (E × F) × (ι → ℝ) :=
  a1b k i ∘ aBN (g i)
theorem acFi (g : ι → E → F) (k : ι → (E × F) → ℝ)
    (i : ι) : Function.Injective (cjA g k i) :=
  (nhO k i).comp (geR (g i))
theorem acFj (g : ι → E → F) (k : ι → (E × F) → ℝ)
    (s : Set (E × F)) (u : ι → Set E) :
    (fun p : (E × F) × (ι → ℝ) ↦ p.1.1) '' cFl g k s u =
      Prod.fst '' s ∪ ⋃ i, u i := by
  change (Prod.fst ∘ Prod.fst) '' _ = _
  rw [image_comp, cFl, nhu]
  simp only [image_union, image_iUnion, Finset.mem_univ, iUnion_true]
  congr 1
  apply iUnion_congr
  intro i
  rw [← image_comp]
  exact image_id _
open Classical in
theorem rDC (g : ι → E → F) (k : ι → (E × F) → ℝ)
    (s : Set (E × F)) (u : ι → Set E) (x : E) :
    cFl g k s u ∩ (fun p : (E × F) × (ι → ℝ) ↦ p.1.1) ⁻¹' {x} =
      aWP '' (s ∩ Prod.fst ⁻¹' {x}) ∪
        ⋃ i, if x ∈ u i then {cjA g k i x} else ∅ := by
  ext p
  constructor
  · rintro ⟨hp | hp, hpx⟩
    · obtain ⟨y, hy, rfl⟩ := hp
      exact Or.inl ⟨y, ⟨hy, hpx⟩, rfl⟩
    · obtain ⟨i, _, y, ⟨v, hv, rfl⟩, rfl⟩ := mem_iUnion₂.mp hp
      have hvx : v = x := hpx
      subst v
      exact Or.inr (mem_iUnion.mpr ⟨i, by
        simp only [if_pos hv, mem_singleton_iff, cjA, Function.comp_apply]⟩)
  · rintro (⟨y, ⟨hy, hyx⟩, rfl⟩ | hp)
    · exact ⟨Or.inl ⟨y, hy, rfl⟩, hyx⟩
    · obtain ⟨i, hp⟩ := mem_iUnion.mp hp
      split_ifs at hp with hx
      · have hpe : p = cjA g k i x := hp
        subst p
        exact ⟨Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, aBN (g i) x,
          mem_image_of_mem (aBN (g i)) hx, rfl⟩), rfl⟩
      · exact hp.elim
theorem acDH
    (g : ι → E → F) (k : ι → (E × F) → ℝ)
    {b : Set (E × F)} {u r d : ι → Set E} {a z : ι → E}
    (hru : ∀ i, r i ⊆ u i)
    (hz : ∀ i x, x ∈ u i → (k i (aBN (g i) x) = 0 ↔ x ∈ d i))
    (hdis : Pairwise (fun i j ↦ Disjoint (aBN (g i) '' d i)
      (aBN (g j) '' d j)))
    (i : ι) {x : E} (hx : x ∈ r i) :
    cjA g k i x ∈ fyY g k b r d a z ↔
      x ∈ d i → x = a i ∨ x = z i := by
  have hzero : ∀ i y, y ∈ aBN (g i) '' u i →
      (k i y = 0 ↔ y ∈ aBN (g i) '' d i) := by
    rintro j y ⟨v, hv, rfl⟩
    rw [nh5]
    exact hz j v hv
  have hh := nhd k (b := b)
    (a := fun i ↦ aBN (g i) (a i)) (z := fun i ↦ aBN (g i) (z i))
    (fun i ↦ image_mono (hru i)) hzero hdis Finset.univ (Finset.mem_univ i)
    (mem_image_of_mem (aBN (g i)) hx)
  simpa only [cjA, Function.comp_apply, fyY,
    nh5,
    (geR (g i)).eq_iff] using hh
theorem acEx
    {s b : Set (E × F)} {u r d : ι → Set E} {a z : ι → E}
    (hs : c8 (ℝ × ℝ) s b)
    (hu : ∀ i, c8 (ℝ × ℝ) (u i) (r i))
    (hd : ∀ i, c8 ℝ (d i) {a i, z i})
    (hdr : ∀ i, d i ⊆ r i) (haz : ∀ i, a i ≠ z i)
    (f : ι → E → F) (hf : ∀ i, fF (f i) (d i))
    (hdb : ∀ i, aBN (f i) '' d i ⊆ b)
    (hdis : Pairwise (fun i j ↦ Disjoint (aBN (f i) '' d i)
      (aBN (f j) '' d j))) :
    ∃ (g : ι → E → F) (k : ι → (E × F) → ℝ),
      (∀ i, fF (g i) (u i) ∧ EqOn (g i) (f i) (d i)) ∧
      (∀ i, fF (k i) (aBN (g i) '' u i)) ∧
      (∀ i x, x ∈ u i → k i (aBN (g i) x) ∈ Icc 0 1 ∧
        (k i (aBN (g i) x) = 0 ↔ x ∈ d i)) ∧
      c8 (ℝ × ℝ) (cFl g k s u)
        (fyY g k b r d a z) ∧
      fF (fun p : (E × F) × (ι → ℝ) ↦ p.1.1)
        (cFl g k s u) ∧
      (fun p : (E × F) × (ι → ℝ) ↦ p.1.1) '' cFl g k s u =
        Prod.fst '' s ∪ ⋃ i, u i ∧
      ∀ i, fF (cjA g k i) (u i) ∧
        EqOn (cjA g k i) (aWP ∘ aBN (f i)) (d i) ∧
        cjA g k i '' u i ⊆ cFl g k s u := by
  classical
  choose g hg using fun i ↦ (hu i).acCl (hdr i) (hf i)
  have r7 (i : ι) := ktR (hg i).1
  have heq (i : ι) : aBN (g i) '' d i = aBN (f i) '' d i :=
    Set.image_congr (fun x hx ↦ Prod.ext rfl ((hg i).2 hx))
  have aiE (i : ι) := (hu i).image (r7 i) (geR (g i)).injOn
  have ahM (i : ι) : c8 ℝ (aBN (g i) '' d i)
      {aBN (g i) (a i), aBN (g i) (z i)} := by
    have hgd : fF (g i) (d i) := (hf i).congr (hg i).2.symm
    simpa only [image_pair] using (hd i).image (ktR hgd)
      (geR (g i)).injOn
  have d8S : ∀ i, aBN (g i) '' d i ⊆ b := by
    intro i; rw [heq]; exact hdb i
  have aKY : Pairwise (fun i j ↦ Disjoint (aBN (g i) '' d i)
      (aBN (g j) '' d j)) := by
    intro i j hij; rw [heq, heq]; exact hdis hij
  obtain ⟨k, hk, hz, hball, aAx, _⟩ := rDp hs aiE ahM
    d8S (fun i ↦ image_mono (hdr i))
    (fun i h ↦ haz i (geR (g i) h)) aKY
  have hz' : ∀ i x, x ∈ u i → k i (aBN (g i) x) ∈ Icc 0 1 ∧
      (k i (aBN (g i) x) = 0 ↔ x ∈ d i) := by
    intro i x hx
    simpa only [nh5] using
      hz i _ (mem_image_of_mem (aBN (g i)) hx)
  refine ⟨g, k, hg, hk, hz', hball,
    aAx.postcomp (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap,
    acFj g k s u, ?_⟩
  intro i
  have aer := (ktu k i (hk i)).comp (r7 i)
    (fun x hx ↦ mem_image_of_mem (aBN (g i)) hx)
  refine ⟨aer, ?_, ?_⟩
  · intro x hx
    have hx0 := (hz' i x ((hdr i).trans (hu i).1 hx)).2.mpr hx
    have hxg : aBN (g i) x = aBN (f i) x := Prod.ext rfl ((hg i).2 hx)
    exact (dKw k i _ _).mpr ⟨hxg, hx0⟩
  · rintro p ⟨x, hx, rfl⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, aBN (g i) x,
      mem_image_of_mem (aBN (g i)) hx, rfl⟩)
end PoincareMT.aY.ash
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem ru4
    {W B U E : Set V} {a b : V} (hW : c8 ℝ W {a, b})
    (hab : a.1 < b.1) (ha : a.2 = 0) (hb : b.2 = 0)
    (hup : ∀ x ∈ W, 0 ≤ x.2) (mJ : W ∩ {x : V | x.2 = 0} = {a, b})
    (hB : c8 V B (segment ℝ a b ∪ W))
    (hU : IsOpen U) (hBU : B ⊆ U) (hE : IsClosed E) (hBE : Disjoint B E)
    (T : SimplicialComplex ℝ V) (hT : T.faces.Finite)
    (jG : ∀ x ∈ T.space, x.2 ≤ 0)
    (eEG : ∀ x ∈ T.space, x.2 = 0 → x = a ∨ x = b) :
    ∃ (D : Set V) (H : I → V ≃ₜ V) (F Fi : (ℝ × V) → V),
      c8 V D (frontier D) ∧ D ⊆ U ∧
      H 0 = Homeomorph.refl V ∧
      Continuous (fun z : I × V => H z.1 z.2) ∧
      Continuous (fun z : I × V => (H z.1).symm z.2) ∧
      (∀ t : I, ∀ x : V, x ∉ interior D → H t x = x) ∧
      (∀ t : I, ∀ x ∈ T.space ∪ E, H t x = x) ∧
      H 1 '' W = segment ℝ a b ∧
      (∀ t : I, ∀ x : V, F ((t : ℝ), x) = H t x) ∧
      (∀ t : I, ∀ x : V, Fi ((t : ℝ), x) = (H t).symm x) ∧
      ∀ K : SimplicialComplex ℝ V, K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space) := by
  obtain ⟨D, bhY, hD, hDU, _, haD, hbD, hWD, hwD, hWi, hwi, _, kO, hDE⟩ :=
    acdM
      hW hab ha hb hup mJ hB hU hBU hE hBE T hT jG eEG
  have hab' : a ≠ b := fun h => hab.ne (congrArg Prod.fst h)
  have hw : c8 ℝ (segment ℝ a b) {a, b} := by
    have hh := bNe zero_lt_one
      (ContinuousAffineMap.lineMap a b) (AffineMap.lineMap_injective ℝ hab').injOn
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using hh
  obtain ⟨u, hu, hu0, hu1⟩ := hW.aDH hab'
  obtain ⟨v, hv, hv0, hv1⟩ := hw.aDH hab'
  let q : W ≃ₜ segment ℝ a b := u.symm.trans v
  have hq : q.f8 := hu.symm.trans hv
  have rP (x : W) (hx : (x : V) ∈ ({a, b} : Set V)) : (q x : V) = x := by
    rcases hx with hx | hx
    · have hxu : x = u 0 := Subtype.ext (hx.trans hu0.symm)
      rw [hxu]
      change (v (u.symm (u 0)) : V) = u 0
      rw [u.symm_apply_apply]
      exact hv0.trans hu0.symm
    · have hxu : x = u 1 := Subtype.ext (hx.trans hu1.symm)
      rw [hxu]
      change (v (u.symm (u 1)) : V) = u 1
      rw [u.symm_apply_apply]
      exact hv1.trans hu1.symm
  obtain ⟨J, hJ, _, hfix, hJq, _⟩ := ncv
    hD hW hw haD hbD hab'
    (hWi.trans (hD.aYn rfl).subset)
    (hwi.trans (hD.aYn rfl).subset) q hq rP
  obtain ⟨H, F, Fi, hzero, hone, hc, hci, nT, hFv, b3O, hPL⟩ :=
    hD.ruS J hJ hfix
  have yP (x : W) : H 1 x = (q x : V) := by
    rw [hone, J.bBo hD.isCompact.isClosed hfix (hWD x.property)]
    exact hJq x (hWD x.property)
  refine ⟨D, H, F, Fi, hD, hDU, hzero, hc, hci, nT, ?_, ?_, hFv, b3O, hPL⟩
  · intro t x hx
    apply nT
    intro hi
    rcases hx with hxT | hxE
    · have b29 := kO ⟨interior_subset hi, hxT⟩
      rcases b29 with hxa | hxb
      · exact haD.2 (hxa ▸ hi)
      · exact hbD.2 (hxb ▸ hi)
    · exact disjoint_left.mp hDE (interior_subset hi) hxE
  · apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      rw [yP ⟨y, hy⟩]
      exact (q ⟨y, hy⟩).property
    · intro x hx
      refine ⟨q.symm ⟨x, hx⟩, (q.symm ⟨x, hx⟩).property, ?_⟩
      rw [yP (q.symm ⟨x, hx⟩), q.apply_symm_apply]
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abPa
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    {Q C d q : Set E} (hQ : Qf Q) (hC : Qf C)
    (bNr : Convex ℝ Q) (a3t : Convex ℝ C)
    (hQ0 : (0 : E) ∈ interior Q) (hQC : Q ⊆ interior C)
    (hKC : K.space = C) (hJQ : J.space = frontier Q)
    (hdim : Module.finrank ℝ E = 3)
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : Q = {x | ∀ i, L i x ≤ 1})
    (hd : c8 (ℝ × ℝ) d q) (hdQ : d ⊆ frontier Q)
    (hout : (frontier Q \ d).Nonempty) :
    c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior (convexJoin ℝ {0} d) ×ˢ {1})
      ((d ∪ convexJoin ℝ {0} q) ×ˢ {(1 : ℝ)}) := by
  let d' := frontier Q \ (d \ q)
  let B := convexJoin ℝ {0} d
  let B' := convexJoin ℝ {0} d'
  let l := convexJoin ℝ {0} q
  let O := frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior Q ×ˢ {(1 : ℝ)}
  have hd' : c8 (ℝ × ℝ) d' q :=
    J.gRf hJ hQ bNr ⟨0, hQ0⟩
      hJQ hdim hd hdQ hout
  have koA : d' ⊆ frontier Q := sdiff_subset
  have hdd' : d ∪ d' = frontier Q := by
    ext x
    change (x ∈ d ∨ (x ∈ frontier Q ∧ ¬ (x ∈ d ∧ x ∉ q))) ↔ x ∈ frontier Q
    have hh := @hdQ x
    tauto
  have m6X : d ∩ d' = q := by
    ext x
    change (x ∈ d ∧ x ∈ frontier Q ∧ ¬ (x ∈ d ∧ x ∉ q)) ↔ x ∈ q
    have hh := @hd.1 x
    have hhQ := @hdQ x
    tauto
  obtain ⟨n, P, hPi, hPe, hPq⟩ := hd.bIv
  have a7I : q.Nonempty := ⟨P 0, hPq.subset (P.aWK 0)⟩
  have hqQ : q ⊆ frontier Q := hd.1.trans hdQ
  have hl : c8 (ℝ × ℝ) l q := by
    have h := P.iPf hPe hPi bNr hQ0
      (hPq.subset.trans hqQ)
    simpa only [hPq] using h
  have hB : c8 ((ℝ × ℝ) × ℝ) B (d ∪ l) :=
    hd.m6C bNr hQ0 hdQ
  have hB' : c8 ((ℝ × ℝ) × ℝ) B' (d' ∪ l) :=
    hd'.m6C bNr hQ0 koA
  have eEg : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have a6D : frontier B = d ∪ l := hB.aGR eEg
  have hBB' : B ∪ B' = Q := by
    change (convexJoin ℝ {0} d) ∪ (convexJoin ℝ {0} d') = Q
    rw [← convexJoin_union_right, hdd']
    exact hQ.rlC bNr hQ0 (a7I.mono hqQ)
  have eYl : B ∩ B' = l := by
    have h := bNr.abQJ hQ0 hdQ koA
      (m6X.symm ▸ a7I)
    simpa only [m6X] using h
  have hB'Q : B' ⊆ Q := fun _ hx => hBB'.subset (Or.inr hx)
  have abQL : B' ∩ frontier Q = d' :=
    bNr.rmq hQ0 koA
  have mSp : l ∩ frontier Q = q := bNr.rmq hQ0 hqQ
  have mlR : l ∩ d' = q := by
    apply Subset.antisymm
    · exact fun _ hx => mSp.subset ⟨hx.1, koA hx.2⟩
    · exact subset_inter hl.1 hd'.1
  have hO : c8 ((ℝ × ℝ) × ℝ) O
      ((d ×ˢ {(1 : ℝ)}) ∪ (d' ×ˢ {1})) := by
    have h := K.abQM hK hQ hC bNr a3t hQ0 hQC
      hKC L hL hrep eEg.symm
    rwa [← hdd', union_prod] at h
  have htop : c8 ((ℝ × ℝ) × ℝ) (B' ×ˢ {(1 : ℝ)})
      ((l ×ˢ {1}) ∪ (d' ×ˢ {1})) := by
    simpa only [union_prod, union_comm] using hB'.prod_singleton (1 : ℝ)
  have hjoin : O ∩ (B' ×ˢ {(1 : ℝ)}) = d' ×ˢ {1} :=
    (inter_comm _ _).trans (abQN hB'Q
      (hQC.trans interior_subset) abQL)
  have akj := hO.gbU htop (hd.prod_singleton (1 : ℝ))
    (hl.prod_singleton (1 : ℝ)) (hd'.prod_singleton (1 : ℝ))
    (by rw [← inter_prod, m6X]) (by rw [← inter_prod, mlR]) hjoin
  have hunion : frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior B ×ˢ {(1 : ℝ)} =
      O ∪ (B' ×ˢ {1}) := abQO
        (hQC.trans interior_subset) hBB' eYl a6D hdQ
  rw [← union_prod, ← hunion] at akj
  exact akj
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abEf
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    {q : E} (hq : q ∈ K.vertices)
    (hacc : q ∈ closure ((K.space ∩ {x | A x = A q}) \ {q}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, β ∈ Ioo 0 ε ∧ ∃ γ : ℝ, γ ∈ Ioo 0 ε ∧
      Nonempty (gbO K.space (A - AffineMap.const ℝ E (A q)) q β) ∧
      Nonempty (gbO K.space (-(A - AffineMap.const ℝ E (A q))) q γ) := by
  let B : E →ᵃ[ℝ] ℝ := A - AffineMap.const ℝ E (A q)
  have hB (x : E) : B x = A x - A q := rfl
  have hBq : B q = 0 := sub_self _
  have hzero : ∀ v ∈ K.vertices, B v = 0 → v = q := by
    intro v hv hvB
    exact hA hv hq (sub_eq_zero.mp hvB)
  have ehu : ∀ v ∈ K.vertices, (-B) v = 0 → v = q := by
    intro v hv hvB
    exact hzero v hv (neg_eq_zero.mp hvB)
  have rjh : q ∈ closure ((K.space ∩ {x | B x = 0}) \ {q}) := by
    simpa only [hB, sub_eq_zero] using hacc
  have abIl : q ∈ closure ((K.space ∩ {x | (-B) x = 0}) \ {q}) := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using rjh
  obtain ⟨β, hβ, hreg⟩ := K.rji hK B hzero hε
  obtain ⟨γ, hγ, abIm⟩ := K.rji hK (-B) ehu hε
  exact ⟨β, hβ, γ, hγ,
    K.rhG hK hpure B hq hBq rjh hβ.1 hreg,
    K.rhG hK hpure (-B) hq
      (by change -B q = 0; rw [hBq, neg_zero]) abIl hγ.1 abIm⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.e3Y
    (T : aqk R D b) (h3 : Module.finrank ℝ E = 3)
    (p : T.disk.vertices) {s : Finset E} (hps : (p : E) ∈ s)
    (hs : s ∈ T.disk.faces) (hcard : s.card = 2) :
    c8 (ℝ × ℝ) (T.ad3 s) (T.ak6 s) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.boundary.faces := (T.finite.subset T.boundary_le).fintype
  let N := T.ambient.m6 s
  let Q := (N.link (s.centroid ℝ id)).space
  let H := (T.aB3 p).chart
  have hpD : (p : E) ∈ D := T.beI.subset
    (T.disk.vertices_subset_space p.property)
  have hpair : c8 (ℝ × ℝ) N.space Q :=
    T.ambient.abGP h3
      (T.aQa hs) hcard ⟨p, subset_convexHull ℝ _ hps,
        T.cWG (T.dZW hpD)⟩
  have hQN : Q ⊆ N.space := hpair.1
  have hNS : N.space ⊆ H.source :=
    (SimplicialComplex.zV
      (T.ambient.a04
        (Finset.singleton_subset_iff.mpr hps))).trans
      (T.dhH p).2.2.2.1
  by_cases hsF : s ∈ T.boundary.faces
  · let L := T.boundary.m6 s
    have hpF : (p : E) ∈ frontier R := T.bh4.subset
      (T.boundary.subset_space hsF hps)
    have hpH : (p : E) ∈ H.source := T.bKr p
      ((T.ambient.jZ p).subset_space
        ⟨T.aQa hs, by simpa only [Finset.insert_eq_of_mem hps] using T.aQa hs⟩ hps)
    have kF : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
      rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨kF, _⟩
      · exact False.elim (hpF.2 (lU hpH))
      · exact kF
    let ell : V →L[ℝ] ℝ :=
      { toFun := fun z => z.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by fun_prop }
    have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
      intro he
      have h := congrArg (fun m : V →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    have cW := H.aN7 ell.toContinuousAffineMap hell kF
    obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, k9⟩ :=
      T.knj hs hsF hcard
    have hbound : ∀ v ∈ T.boundary.faces, v.card ≤ 2 + 1 :=
      fun _ hv => T.riB h3 hv
    have hW := T.boundary.dgQ
      hbound hsF ht hu hcard htc huc hst hsu htu k9
    have iXo := T.boundary.ef6
      hbound hsF ht hu hcard htc huc hst hsu k9
    have hne : t.centroid ℝ id ≠ u.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : T.boundary.faces) = ⟨u, hu⟩ :=
        T.boundary.aGt he
      exact htu (congrArg Subtype.val heq)
    have hNF : N.space ∩ frontier R = L.space := by
      simpa only [T.bh4] using
        T.ambient.aQO T.boundary T.boundary_le s
    have hzero : N.space ∩ {x | ell (H x) = 0} = L.space := by
      calc
        N.space ∩ {x | ell (H x) = 0} = N.space ∩ frontier R := by
          ext x
          exact and_congr_right (fun hx => cW.apply_mem_iff (hNS hx))
        _ = L.space := hNF
    have ace : (L.link (s.centroid ℝ id)).space = L.space ∩ Q :=
      SimplicialComplex.cEv N L
        (T.ambient.bG0 T.boundary T.boundary_le s)
        (s.centroid ℝ id) (T.boundary.bpt hsF)
    have ajO : Q ∩ {x | ell (H x) = 0} = {t.centroid ℝ id, u.centroid ℝ id} := by
      calc
        Q ∩ {x | ell (H x) = 0} = L.space ∩ Q := by
          ext x
          constructor
          · exact fun hx => ⟨hzero.subset ⟨hQN hx.1, hx.2⟩, hx.1⟩
          · exact fun hx => ⟨hx.2, (hzero.symm.subset hx.1).2⟩
        _ = {t.centroid ℝ id, u.centroid ℝ id} := ace.symm.trans iXo
    have bYx : IsClosed R := T.dZX ▸
      (T.region.adC (T.finite.subset T.gWV)).isClosed
    have hFR : frontier R ⊆ R := fun _ hx => bYx.closure_eq.subset hx.1
    have nZ : (convexHull ℝ (t : Set E) ∩ interior T.ambient.space).Nonempty := by
      have hnonempty : (convexHull ℝ (t : Set E)).Nonempty :=
        (Finset.coe_nonempty.mpr (T.boundary.nonempty_of_mem_faces ht)).convexHull
      obtain ⟨x, hx⟩ := hnonempty
      exact ⟨x, hx, T.cWG (hFR (T.bh4.subset
        (T.boundary.convexHull_subset_space ht hx)))⟩
    have htz : ∀ x ∈ t, ell (H x) = 0 := by
      intro x hx
      have bcP : t ∈ (T.ambient.jZ p).faces :=
        ⟨T.boundary_le ht, by
          simpa only [Finset.insert_eq_of_mem (hst hps)] using (T.boundary_le ht)⟩
      have hxH := T.bKr p ((T.ambient.jZ p).subset_space bcP hx)
      exact (cW.apply_mem_iff hxH).mpr
        (T.bh4.subset (T.boundary.subset_space ht hx))
    obtain ⟨v, _, w, _, _, _, _, _, hvQ, hwQ, hvn, hwp⟩ :=
      T.gbu h3 p hps hs hcard (T.boundary_le ht) htc hst
        nZ ell.toContinuousAffineMap.toAffineMap hell htz
    have ahw := hpair.eiy (fun x => ell (H x))
      (ell.continuous.comp_continuousOn (H.continuousOn.mono hNS)) hW.1 hne hzero ajO
      ⟨v.centroid ℝ id, hvQ, hvn⟩ ⟨w.centroid ℝ id, hwQ, hwp⟩
    have o7 : N.space ∩ {x | 0 ≤ ell (H x)} = T.ad3 s := by
      ext x
      exact and_congr_right (fun hx => (kF x (hNS hx)).symm)
    have lW : L.space ∪ (Q ∩ {x | 0 ≤ ell (H x)}) = T.ak6 s := by
      change L.space ∪ (Q ∩ {x | 0 ≤ ell (H x)}) =
        (Q ∩ R) ∪ (N.space ∩ frontier R)
      rw [hNF]
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inr hx
        · exact Or.inl ⟨hx.1, (kF x (hNS (hQN hx.1))).mpr hx.2⟩
      · rintro (hx | hx)
        · exact Or.inr ⟨hx.1, (kF x (hNS (hQN hx.1))).mp hx.2⟩
        · exact Or.inl hx
    rw [o7, lW] at ahw
    exact ahw.2
  · have bYT := T.e4m hs hsF
    have hNR : N.space ⊆ R := bYT.trans interior_subset
    have hQR : Q ⊆ R := hQN.trans hNR
    have hNF : N.space ∩ frontier R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.2.2 (bYT hx.1)
    have o7 : T.ad3 s = N.space := inter_eq_left.mpr hNR
    have lW : T.ak6 s = Q := by
      change (Q ∩ R) ∪ (N.space ∩ frontier R) = Q
      rw [inter_eq_left.mpr hQR, hNF, union_empty]
    rw [o7, lW]
    exact hpair
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [DecidableEq E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.eEd
    (T : aqk R D b) (p : T.disk.vertices) :
    T.aV1 p = (T.aiQ p).space ∩ D := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  symm
  simpa only [aqk.aV1,
    aqk.aiQ, T.beI] using
    T.ambient.aQO T.disk T.aQa {(p : E)}
theorem aqk.cWy
    (T : aqk R D b) (p : T.disk.vertices) :
    T.ak6 {(p : E)} ∩ D =
      (T.aV1 p ∩ ((T.aiQ p).link p).space) ∪
        (T.aV1 p ∩ frontier R) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  have ace : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have lW : T.ak6 {(p : E)} =
      ((N.link p).space ∩ R) ∪ (N.space ∩ frontier R) := by
    dsimp only [aqk.ak6]
    rw [Finset.centroid_singleton]
    rfl
  rw [lW, T.eEd]
  change (((N.link p).space ∩ R) ∪ (N.space ∩ frontier R)) ∩ D =
    ((N.space ∩ D) ∩ (N.link p).space) ∪ ((N.space ∩ D) ∩ frontier R)
  ext x
  constructor
  · rintro ⟨hx | hx, hxD⟩
    · exact Or.inl ⟨⟨ace hx.1, hxD⟩, hx.1⟩
    · exact Or.inr ⟨⟨hx.1, hxD⟩, hx.2⟩
  · rintro (hx | hx)
    · exact ⟨Or.inl ⟨hx.2, T.dZW hx.1.2⟩, hx.1.2⟩
    · exact ⟨Or.inr ⟨hx.1.1, hx.2⟩, hx.1.2⟩
variable [FiniteDimensional ℝ E]
private theorem abGC
    (T : aqk R D b) (p : T.disk.vertices) :
    ∃ (C : Set V) (L : (Fin 3 ⊕ Fin 3) → V →ₗ[ℝ] ℝ)
      (G : (T.aiQ p).space ≃ₜ C),
      Qf C ∧ Convex ℝ C ∧ (0 : V) ∈ interior C ∧
      C = {x | ∀ i, L i x ≤ 1} ∧ G.f8 ∧
      (∀ x : (T.aiQ p).space,
        (x : E) ∈ ((T.aiQ p).link p).space ↔ (G x : V) ∈ frontier C) ∧
      ((p : E) ∉ frontier R → ∀ x : (T.aiQ p).space,
        ((x : E) ∈ D ↔ (G x : V).2 = 0) ∧ (x : E) ∉ frontier R) ∧
      ((p : E) ∈ frontier R → ∀ x : (T.aiQ p).space,
        ((x : E) ∈ D ↔ (G x : V).2 = 0 ∧ 0 ≤ (G x : V).1.1) ∧
        ((x : E) ∈ frontier R ↔ (G x : V).1.1 = 0)) := by
  classical
  let N := T.aiQ p
  let H := (T.aB3 p).chart
  obtain ⟨hN, hpN, ab8, hsource, f, hf, hinj, hfp, hint, hvalue⟩ :=
    T.dhH p
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hN
  have hJs : J.space = f '' N.space := hf.akX hinj
  have bpr : (J.jZ 0).space = f '' N.space := by
    have h := hf.df7 hinj hpN
    simpa only [hfp, ab8] using h
  have a2e : (J.link 0).space = f '' (N.link p).space := by
    have h := hf.blI hinj hpN
    simpa only [hfp] using h
  have hzJ : (0 : V) ∈ J.vertices := by
    rw [hf.aTS hinj]
    exact ⟨p, hpN, hfp⟩
  let c : V ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  let A : Bool → V →ₗ[ℝ] ℝ := fun j => if j then LinearMap.snd ℝ P2 ℝ else
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ P2 ℝ)
  obtain ⟨C, L, e, hC, hcv, hz, _, hrep, he, abGD, m3R⟩ :=
    J.fuw hJ hzJ
      (hJs.symm ▸ hint) c A
  let u : N.space ≃ₜ (J.jZ 0).space :=
    (hf.homeomorphImage hN hinj).trans (Homeomorph.setCongr bpr.symm)
  have hu : u.f8 := ⟨f, hf.afb hN, fun _ => rfl⟩
  let G := u.trans e
  have hG : G.f8 := hu.trans he
  have bc1 : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have ace (x : N.space) : (x : E) ∈ (N.link p).space ↔
      (G x : V) ∈ frontier C := by
    have hfx : f x ∈ (J.link 0).space ↔ (x : E) ∈ (N.link p).space := by
      rw [a2e]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hyx := hinj (bc1 hy) x.property hxy
        simpa only [hyx] using hy
      · exact fun hx => mem_image_of_mem f hx
    exact hfx.symm.trans (abGD (u x))
  have hnormal (x : N.space) : (G x : V).2 = 0 ↔ (f x).2 = 0 :=
    (m3R true (u x)).1
  have iW2 (x : N.space) : (G x : V).1.1 = 0 ↔ (f x).1.1 = 0 :=
    (m3R false (u x)).1
  have gbt (x : N.space) : 0 ≤ (G x : V).1.1 ↔ 0 ≤ (f x).1.1 :=
    (m3R false (u x)).2
  have hpH : (p : E) ∈ H.source := hsource (N.vertices_subset_space hpN)
  have hpD : (p : E) ∈ D := T.beI.subset (T.disk.vertices_subset_space p.property)
  have lfc : (H p).2 = 0 := by
    rcases (T.aB3 p).model with ⟨_, aj9⟩ | ⟨_, aj9⟩
    · exact (aj9 p hpH).mp hpD
    · exact ((aj9 p hpH).mp hpD).2
  have riI (x : E) : (f x).2 = (H x).2 := by
    rw [hvalue x]
    change (H x).2 - (H p).2 = (H x).2
    rw [lfc, sub_zero]
  refine ⟨C, L, G, hC, hcv, hz, hrep, hG, ace, ?_, ?_⟩
  · intro ah0 x
    have aga := T.m3I p ah0 x.property
    have aj9 : (x : E) ∈ D ↔ (H x).2 = 0 := by
      rcases (T.aB3 p).model with ⟨_, aj9⟩ | ⟨wD, aj9⟩
      · exact aj9 x (hsource x.property)
      · have hpos := (wD x (hsource x.property)).mp (interior_subset aga)
        exact (aj9 x (hsource x.property)).trans (and_iff_right hpos)
    refine ⟨aj9.trans ?_, fun hx => hx.2 aga⟩
    rw [← riI x]
    exact (hnormal x).symm
  · intro ah0
    have kF : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
      rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨kF, _⟩
      · exact False.elim (ah0.2 (lU hpH))
      · exact kF
    have aj9 : ∀ x ∈ H.source, x ∈ D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0 := by
      rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨_, aj9⟩
      · exact False.elim (ah0.2 (lU hpH))
      · exact aj9
    let ell : V →L[ℝ] ℝ :=
      { toFun := fun z => z.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by fun_prop }
    have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
      intro heq
      have h := congrArg (fun m : V →ₗ[ℝ] ℝ => m ((1, 0), 0)) heq
      exact one_ne_zero h
    have cW := H.aN7 ell.toContinuousAffineMap hell kF
    have erZ : (H p).1.1 = 0 := (cW.apply_mem_iff hpH).mpr ah0
    have riJ (x : E) : (f x).1.1 = (H x).1.1 := by
      rw [hvalue x]
      change (H x).1.1 - (H p).1.1 = (H x).1.1
      rw [erZ, sub_zero]
    intro x
    constructor
    · rw [aj9 x (hsource x.property), hnormal x, gbt x,
        riI x, riJ x, and_comm]
    · have ag8 : (x : E) ∈ frontier R ↔ (H x).1.1 = 0 :=
        (cW.apply_mem_iff (hsource x.property)).symm
      rw [ag8, iW2 x, riJ x]
private theorem fw3
    (T : aqk R D b) (p : T.disk.vertices) :
    c8 P2 (T.aV1 p) (T.ak6 {(p : E)} ∩ D) ∧
    ((p : E) ∈ frontier R → ∃ a z : E, a ≠ z ∧
      c8 ℝ (T.aV1 p ∩ frontier R) {a, z} ∧
      c8 ℝ
        (T.aV1 p ∩ ((T.aiQ p).link p).space) {a, z} ∧
      (T.aV1 p ∩ frontier R) ∩
        (T.aV1 p ∩ ((T.aiQ p).link p).space) = {a, z}) := by
  classical
  let N := T.aiQ p
  let B := T.aV1 p
  have hBN : B ⊆ N.space := (T.eEd p).subset.trans inter_subset_left
  have hBD (x : N.space) : (x : E) ∈ B ↔ (x : E) ∈ D := by
    change (x : E) ∈ T.aV1 p ↔ (x : E) ∈ D
    rw [T.eEd]
    exact and_iff_right x.property
  obtain ⟨C, L, G, hC, hcv, hz, hrep, hG, ace, hinter, fq⟩ :=
    abGC T p
  obtain ⟨kL, aeB, q0, q1, hq, mJ, hcap, nZ⟩ :=
    m1v hC hcv hz L hrep
  obtain ⟨g, hg, ag6⟩ := hG.symm
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : G.symm ⟨x, hx⟩ = G.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [ag6] using hxy
    exact congrArg Subtype.val (G.symm.injective he)
  have himage (U : Set V) (S : Set E) (hUC : U ⊆ C) (hSN : S ⊆ N.space)
      (hiff : ∀ x : N.space, (G x : V) ∈ U ↔ (x : E) ∈ S) : g '' U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : (G.symm ⟨y, hUC hy⟩ : E) ∈ S := (hiff _).mp (by
        simpa only [G.apply_symm_apply] using hy)
      rwa [ag6] at h
    · intro hx
      refine ⟨G ⟨x, hSN hx⟩, (hiff _).mpr hx, ?_⟩
      rw [← ag6, G.symm_apply_apply]
  have eiU : frontier C ∩ {x : V | x.2 = 0 ∧ 0 ≤ x.1.1} ⊆ C :=
    fun _ hx => hC.isClosed.frontier_subset hx.1
  by_cases ah0 : (p : E) ∈ frontier R
  · have hbase : g '' (C ∩ {x : V | x.2 = 0 ∧ 0 ≤ x.1.1}) = B := by
      apply himage _ _ inter_subset_left hBN
      intro x
      exact ⟨fun hx => (hBD x).mpr (((fq ah0 x).1).mpr hx.2),
        fun hx => ⟨(G x).property, ((fq ah0 x).1).mp ((hBD x).mp hx)⟩⟩
    have o9 : g '' (frontier C ∩ {x : V | x.2 = 0 ∧ 0 ≤ x.1.1}) =
        B ∩ (N.link p).space := by
      apply himage _ _ eiU (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((fq ah0 x).1).mpr hx.2), (ace x).mpr hx.1⟩
      · intro hx
        exact ⟨(ace x).mp hx.2, ((fq ah0 x).1).mp ((hBD x).mp hx.1)⟩
    have cW : g '' (C ∩ {x : V | x.2 = 0 ∧ x.1.1 = 0}) =
        B ∩ frontier R := by
      apply himage _ _ inter_subset_left (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((fq ah0 x).1).mpr ⟨hx.2.1, hx.2.2.ge⟩),
          ((fq ah0 x).2).mpr hx.2.2⟩
      · intro hx
        exact ⟨(G x).property, (((fq ah0 x).1).mp ((hBD x).mp hx.1)).1,
          ((fq ah0 x).2).mp hx.2⟩
    have hball := aeB.aqT hg inter_subset_left hginj
    rw [hbase, image_union, o9, cW] at hball
    refine ⟨?_, fun _ => ?_⟩
    · rwa [T.cWy]
    · have hq0 : q0 ∈ C := (mJ.1 (by simp)).1
      have hq1 : q1 ∈ C := (mJ.1 (by simp)).1
      refine ⟨g q0, g q1, fun heq => hq (hginj hq0 hq1 heq), ?_, ?_, ?_⟩
      · have h := mJ.aqT hg inter_subset_left hginj
        simpa only [cW, image_pair] using h
      · have h := hcap.aqT hg eiU hginj
        simpa only [o9, image_pair] using h
      · rw [← cW, ← o9, ← hginj.image_inter inter_subset_left eiU,
          nZ, image_pair]
  · have hbase : g '' (C ∩ {x : V | x.2 = 0}) = B := by
      apply himage _ _ inter_subset_left hBN
      intro x
      exact ⟨fun hx => (hBD x).mpr (((hinter ah0 x).1).mpr hx.2),
        fun hx => ⟨(G x).property, ((hinter ah0 x).1).mp ((hBD x).mp hx)⟩⟩
    have o9 : g '' (frontier C ∩ {x : V | x.2 = 0}) =
        B ∩ (N.link p).space := by
      apply himage _ _ (fun _ hx => hC.isClosed.frontier_subset hx.1)
        (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((hinter ah0 x).1).mpr hx.2), (ace x).mpr hx.1⟩
      · intro hx
        exact ⟨(ace x).mp hx.2, ((hinter ah0 x).1).mp ((hBD x).mp hx.1)⟩
    have cW : B ∩ frontier R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hinter ah0 ⟨x, hBN hx.1⟩).2 hx.2
    have hball := kL.aqT hg inter_subset_left hginj
    rw [hbase, o9] at hball
    refine ⟨?_, fun hp => (ah0 hp).elim⟩
    rwa [T.cWy, cW, union_empty]
theorem aqk.duV
    (T : aqk R D b) (p : T.disk.vertices) :
    c8 P2 (T.aV1 p) (T.ak6 {(p : E)} ∩ D) :=
  (fw3 T p).1
theorem aqk.iWD
    (T : aqk R D b) (p : T.disk.vertices)
    (ah0 : (p : E) ∈ frontier R) :
    ∃ a z : E, a ≠ z ∧
      c8 ℝ (T.aV1 p ∩ frontier R) {a, z} ∧
      c8 ℝ
        (T.aV1 p ∩ ((T.aiQ p).link p).space) {a, z} ∧
      (T.aV1 p ∩ frontier R) ∩
        (T.aV1 p ∩ ((T.aiQ p).link p).space) = {a, z} :=
  (fw3 T p).2 ah0
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace Set
variable {V X : Type*}
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
theorem c8.cc1
    {B S d q : Set X} (hB : c8 V B S)
    (hdim : Module.finrank ℝ V = 3) (hd : c8 (ℝ × ℝ) d q)
    (hdS : d ⊆ S) (hout : (S \ d).Nonempty) :
    c8 (ℝ × ℝ) (S \ (d \ q)) q := by
  obtain ⟨hSB, C, hC, hcv, hne, e, he, heb⟩ := hB
  have bjN := he
  obtain ⟨f, hf, heval⟩ := bjN
  obtain ⟨g, hg, ag6⟩ := he.symm
  have hgf : LeftInvOn g f B := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← ag6, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← ag6 ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have aEP : MapsTo f B C := by
    intro x hx
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hfS : f '' S = frontier C := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← heval ⟨x, hSB hx⟩]
      exact (heb ⟨x, hSB hx⟩).mp hx
    · intro y hy
      let x := e.symm ⟨y, hC.isClosed.frontier_subset hy⟩
      have hex : (e x : V) = y := congrArg Subtype.val (e.apply_symm_apply _)
      have hxS : (x : X) ∈ S := (heb x).mpr (hex.symm ▸ hy)
      exact ⟨x, hxS, (heval x).symm.trans hex⟩
  have wL (U : Set X) (hU : U ⊆ B) : g '' (f '' U) = U := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hgf (hU hx)]
    · intro x hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (hU hx)⟩
  have hgS : g '' frontier C = S := by rw [← hfS, wL S hSB]
  have hdB : d ⊆ B := hdS.trans hSB
  have hqB : q ⊆ B := hd.1.trans hdB
  have hd' := hd.aqT hf hdB hgf.injOn
  have hdf : f '' d ⊆ frontier C := (image_mono hdS).trans hfS.subset
  obtain ⟨p, hpS, hpd⟩ := hout
  have bOA : (frontier C \ f '' d).Nonempty := by
    refine ⟨f p, hfS.subset (mem_image_of_mem f hpS), ?_⟩
    rintro ⟨x, hx, hxp⟩
    exact hpd (hgf.injOn (hdB hx) (hSB hpS) hxp ▸ hx)
  have c4V := hg
  obtain ⟨K, hK, hKC, _⟩ := c4V
  have hcomp := (K.aVZ C).gRf
    (K.a8i C hK) hC hcv hne
    (K.a8j hC.isClosed hcv hne hKC) hdim hd' hdf bOA
  have abGc : frontier C \ (f '' d \ f '' q) ⊆ C :=
    sdiff_subset.trans hC.isClosed.frontier_subset
  have akj := hcomp.aqT hg abGc hfg.injOn
  have hremove : g '' (f '' d \ f '' q) = d \ q := by
    rw [(hfg.injOn.mono (hdf.trans hC.isClosed.frontier_subset)).image_sdiff_subset
      (image_mono hd.1), wL d hdB, wL q hqB]
  have o7 : g '' (frontier C \ (f '' d \ f '' q)) = S \ (d \ q) := by
    rw [(hfg.injOn.mono hC.isClosed.frontier_subset).image_sdiff_subset
      (sdiff_subset.trans hdf), hgS, hremove]
  rwa [o7, wL q hqB] at akj
end Set
end
section
open Set Geometry
namespace Geometry.aIv
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem abD7
    (W : aIv E) {D : Set F}
    {e : W.carrier ≃ₜ frontier D} (he : e.f8)
    (hD : Qf D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hdim : Module.finrank ℝ F = 3) {c : ℝ} (gbN : W.aDx c = 0)
    (ajv : ∀ x ∈ W.carrier, W.height x = c →
      x ∈ closure (W.carrier ∩ {y | W.height y < c}) ∧
        x ∈ closure (W.carrier ∩ {y | c < W.height y})) :
    asa (W.carrier ∩ {x | W.height x = c}) := by
  let B : E →ᵃ[ℝ] ℝ := W.height - AffineMap.const ℝ E c
  have hB (x : E) : B x = W.height x - c := rfl
  have hpres : aP9 (W.carrier ∩ {x | B x = 0}) 0 := by
    simpa only [hB, sub_eq_zero, gbN] using W.presentation c
  have km9 : ∀ x ∈ W.carrier, B x = 0 →
      x ∈ closure (W.carrier ∩ {y | 0 < B y}) ∧
        x ∈ closure (W.carrier ∩ {y | B y < 0}) := by
    intro x hx hxB
    have hxc : W.height x = c := sub_eq_zero.mp (hB x ▸ hxB)
    obtain ⟨hlo, hhi⟩ := ajv x hx hxc
    constructor
    · simpa only [hB, sub_pos] using hhi
    · simpa only [hB, sub_neg] using hlo
  simpa only [hB, sub_eq_zero] using
    he.abD8 hD hcv hne hdim B hpres km9
theorem abD9
    (W : aIv E) {D : Set F}
    {e : W.carrier ≃ₜ frontier D} (he : e.f8)
    (hD : Qf D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hdim : Module.finrank ℝ F = 3) {C : Set ℝ} (hC : C.Finite)
    (ajv : ∀ x ∈ W.carrier, W.height x ∉ C →
      x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
        x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})) :
    (C ∪ Function.support W.aDx).Finite ∧
      ∀ c : ℝ, c ∉ C ∪ Function.support W.aDx →
        asa (W.carrier ∩ {x | W.height x = c}) := by
  refine ⟨hC.union W.finite_support, ?_⟩
  intro c hc
  have hcC : c ∉ C := fun h => hc (Or.inl h)
  have gbN : W.aDx c = 0 := by
    by_contra h
    exact hc (Or.inr h)
  apply W.abD7 he hD hcv hne hdim gbN
  intro x hx hxc
  have h := ajv x hx (by rwa [hxc])
  simpa only [hxc] using h
end Geometry.aIv
end
section
open Set Geometry
namespace PoincareMT.aY.afP
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem abMA
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {C p n q w : Set E} {D P N Q W : Set F} {a b : E} {A B : F}
    (hC : Qf C) (hD : Qf D)
    (gXm : Convex ℝ C) (iY0 : Convex ℝ D)
    (hC0 : (0 : E) ∈ interior C) (hD0 : (0 : F) ∈ interior D)
    (hp : c8 (ℝ × ℝ) p q)
    (hn : c8 (ℝ × ℝ) n q)
    (hP : c8 (ℝ × ℝ) P Q)
    (hN : c8 (ℝ × ℝ) N Q)
    (hc : p ∪ n = frontier C) (hpc : p ∩ n = q)
    (hd : P ∪ N = frontier D) (hPD : P ∩ N = Q)
    (hw : c8 ℝ w {a, b})
    (hW : c8 ℝ W {A, B})
    (hab : a ≠ b) (hAB : A ≠ B)
    (ha : a ∈ q) (hb : b ∈ q) (hA : A ∈ Q) (hB : B ∈ Q)
    (kZ : w \ {a, b} ⊆ p \ q)
    (bwM : W \ {A, B} ⊆ P \ Q) :
    ∃ H : Qb E F,
      H.source = interior C ∧ H.target = interior D ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧ H 0 = 0 ∧
      (∀ x ∈ H.source, x ∈ convexJoin ℝ {0} p ↔ H x ∈ convexJoin ℝ {0} P) ∧
      ∀ x ∈ H.source, x ∈ convexJoin ℝ {0} w ↔ H x ∈ convexJoin ℝ {0} W := by
  obtain ⟨e, he, hep, _, hew⟩ := abMB
    hp hn hP hN hc hpc hd hPD hw hW hab hAB ha hb hA hB kZ bwM
  obtain ⟨g, G, hG, hGg, hg0, hrad⟩ :=
    rkl he hC hD gXm iY0 hC0 hD0
  obtain ⟨H, hHs, hHt, apQ, iY8, _, _, hHG, _⟩ :=
    hG.ftn hdim
  have hHg (x : E) (hx : x ∈ C) : H x = g x :=
    (hHG ⟨x, hx⟩).trans (hGg ⟨x, hx⟩)
  have hcone (s : Set E) (t : Set F)
      (hs : s ⊆ frontier C) (ht : t ⊆ frontier D)
      (hmem : ∀ x : frontier C, (x : E) ∈ s ↔ (e x : F) ∈ t)
      (x : E) (hx : x ∈ H.source) :
      x ∈ convexJoin ℝ {0} s ↔ H x ∈ convexJoin ℝ {0} t := by
    have caG : (fun z : frontier C => (e z : F)) ''
        ((Subtype.val : frontier C → E) ⁻¹' s) = t := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (hmem z).mp hz
      · intro hy
        refine ⟨e.symm ⟨y, ht hy⟩, ?_, ?_⟩
        · exact (hmem _).mpr (by simpa only [e.apply_symm_apply] using hy)
        · exact congrArg Subtype.val (e.apply_symm_apply ⟨y, ht hy⟩)
    have himage : g '' convexJoin ℝ {0} s = convexJoin ℝ {0} t := by
      rw [rkm e g hrad hs, caG]
    have hsC : convexJoin ℝ {(0 : E)} s ⊆ C :=
      convexJoin_subset (singleton_subset_iff.mpr (interior_subset hC0))
        (hs.trans hC.isClosed.frontier_subset) gXm
    have hxC : x ∈ C := interior_subset (hHs ▸ hx)
    rw [hHg x hxC, ← himage]
    constructor
    · exact fun hx' => mem_image_of_mem g hx'
    · rintro ⟨y, hy, hyx⟩
      have hxy : G ⟨y, hsC hy⟩ = G ⟨x, hxC⟩ := by
        apply Subtype.ext
        simpa only [hGg] using hyx
      have m52 : y = x := congrArg Subtype.val (G.injective hxy)
      exact m52 ▸ hy
  have hpC : p ⊆ frontier C := subset_union_left.trans hc.subset
  have rkZ : P ⊆ frontier D := subset_union_left.trans hd.subset
  have hwC : w ⊆ frontier C := by
    intro x hx
    apply hpC
    by_cases hm : x ∈ ({a, b} : Set E)
    · exact hp.1 (hm.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb))
    · exact (kZ ⟨hx, hm⟩).1
  have hWD : W ⊆ frontier D := by
    intro x hx
    apply rkZ
    by_cases hm : x ∈ ({A, B} : Set F)
    · exact hP.1 (hm.elim (fun h => h.symm ▸ hA) (fun h => h.symm ▸ hB))
    · exact (bwM ⟨hx, hm⟩).1
  exact ⟨H, hHs, hHt, apQ, iY8,
    (hHg 0 (interior_subset hC0)).trans hg0,
    hcone p P hpC rkZ hep, hcone w W hwC hWD hew⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "C8" => AddCircle (4 * (2 : ℝ))
private noncomputable def dhK : (ℝ × ℝ) ≃ᴬ[ℝ] V2 :=
  (ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-1, -1)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousAffineEquiv
private theorem rjK (p : ℝ × ℝ) :
    dhK p = ![-1 + p.1, -1 + p.2] := rfl
private theorem rjL (p : ℝ × ℝ) :
    dhK p ∈ Q ↔ p ∈ wZ.m9 2 0 := by
  have hle : ‖dhK p‖ ≤ 1 ↔
      p.1 ∈ Icc (0 : ℝ) 2 ∧ p.2 ∈ Icc (0 : ℝ) 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    simp only [rjK, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, abs_le, mem_Icc]
    constructor <;> rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ <;>
      constructor <;> constructor <;> linarith
  have hlt : ‖dhK p‖ < 1 ↔
      p.1 ∈ Ioo (0 : ℝ) 2 ∧ p.2 ∈ Ioo (0 : ℝ) 2 := by
    rw [pi_norm_lt_iff (by norm_num)]
    simp only [rjK, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ <;>
      constructor <;> constructor <;> linarith
  rw [mem_sphere_zero_iff_norm, show ‖dhK p‖ = 1 ↔
    ‖dhK p‖ ≤ 1 ∧ ¬ ‖dhK p‖ < 1 by
      constructor
      · intro h; exact ⟨h.le, not_lt.mpr h.ge⟩
      · rintro ⟨h, h'⟩; exact le_antisymm h (le_of_not_gt h'), hle, hlt]
  simp only [wZ.m9, neg_zero, add_zero, sub_zero,
    mem_sdiff, mem_prod]
private theorem rjM :
    ∃ zeta : C8 ≃ₜ Q, ∀ z : C8,
      (zeta z : V2) = dhK (wZ.aen 2 (by norm_num) (z, 0)) := by
  obtain ⟨e, he⟩ := wZ.cEp
    (L := (2 : ℝ)) (d := 0) (by norm_num) (by norm_num) (by norm_num)
  let i : C8 ≃ₜ C8 × Icc (-(0 : ℝ)) 0 :=
    { toFun := fun z => (z, ⟨0, by norm_num⟩)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z, t⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          have ht := t.property
          simp only [neg_zero, mem_Icc] at ht
          exact le_antisymm ht.1 ht.2
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  have himage : dhK '' wZ.m9 2 0 = Q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (rjL x).mpr hx
    · intro hy
      refine ⟨dhK.symm y, ?_, dhK.apply_symm_apply y⟩
      exact (rjL _).mp (by simpa using hy)
  let a := (dhK.toHomeomorph.image
    (wZ.m9 2 0)).trans (Homeomorph.setCongr himage)
  refine ⟨i.trans (e.trans a), ?_⟩
  intro z
  change dhK (e (i z)) = _
  rw [he]
  rfl
noncomputable def av8 : C8 ≃ₜ Q :=
  Classical.choose rjM
theorem rjN (z : C8) :
    (av8 z : V2) =
      dhK (wZ.aen 2 (by norm_num) (z, 0)) :=
  Classical.choose_spec  rjM z
theorem iYQ
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    {f : E → ℝ} {S : Set E} (hf : fF f S) :
    fF
      (fun x => (av8 ((f x : ℝ) : C8) : V2)) S := by
  have hzero : fF (fun _ : E => (0 : ℝ)) S := by
    obtain ⟨K, hK, hKS, _⟩ := hf
    exact ⟨K, hK, hKS, K.wY (ContinuousAffineMap.const ℝ E 0)⟩
  have hPL := wZ.gce
    (L := (2 : ℝ)) (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hcomp := hPL.afH (hf.prod_mk hzero)
    (by intro x hx; exact ⟨mem_univ _, by norm_num⟩)
  exact (hcomp.postcomp dhK.toContinuousAffineMap).congr
    (fun x _ => (rjN _).symm)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [DecidableEq E] {R D : Set E} {b : D2 ≃ₜ D}
private theorem m6h (T : aqk R D b) :
    (⋃ p : T.disk.vertices, T.aV1 p) = D := by
  classical
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    apply T.beI.subset
    apply T.disk.azA.aaN.subset
    exact SimplicialComplex.zV (T.disk.bbp {(p : E)}) hp
  · intro hx
    have hxn := T.disk.c4t
      (show T.disk ≤ T.disk from le_rfl) (T.beI.symm.subset hx)
    rw [T.disk.cVy] at hxn
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxn
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
private theorem abNC [FiniteDimensional ℝ E]
    {T : aqk R D b} (P : iYa T) :
    ∃ g : E × ℝ → E, fF g (D ×ˢ I) ∧ InjOn g (D ×ˢ I) ∧
      MapsTo g (D ×ˢ I) R ∧ (∀ x ∈ D, g (x, 0) = x) ∧
      ∀ x ∈ D ×ˢ I, g x ∈ frontier R ↔ x.1 ∈ frontier R := by
  classical
  let : Finite T.disk.vertices :=
    (T.disk.asy (T.finite.subset T.aQa)).to_subtype
  let S : T.disk.vertices → Set (E × ℝ) := fun p => T.aV1 p ×ˢ I
  have hcover : (⋃ p, S p) = D ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact ⟨(m6h T).subset (mem_iUnion.mpr ⟨p, hp.1⟩), hp.2⟩
    · rintro ⟨hx, ht⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp ((m6h T).symm.subset hx)
      exact mem_iUnion.mpr ⟨p, hp, ht⟩
  let g : E × ℝ → E := fun x => if hx : x ∈ ⋃ p, S p then
    P.map (mem_iUnion.mp hx).choose x else 0
  have hvalue (p : T.disk.vertices) (x : E × ℝ) (hx : x ∈ S p) : g x = P.map p x := by
    have hu : x ∈ ⋃ q, S q := mem_iUnion.mpr ⟨p, hx⟩
    dsimp only [g]
    rw [dif_pos hu]
    exact P.agrees _ p x ⟨⟨(mem_iUnion.mp hu).choose_spec.1, hx.1⟩, hx.2⟩
  have hPL : fF g (D ×ˢ I) := by
    rw [← hcover]
    exact fF.iUnion fun p =>
      (P.afd p).congr fun x hx => (hvalue p x hx).symm
  have htarget (p : T.disk.vertices) (x : E × ℝ) (hx : x ∈ S p) :
      P.map p x ∈ T.ad3 {(p : E)} :=
    (P.image_eq p).subset ⟨x, hx, rfl⟩
  have hinj : InjOn g (D ×ˢ I) := by
    intro x hx y hy hxy
    obtain ⟨p, hxp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    obtain ⟨q, hyq⟩ := mem_iUnion.mp (hcover.symm.subset hy)
    have hmaps : P.map p x = P.map q y :=
      (hvalue p x hxp).symm.trans (hxy.trans (hvalue q y hyq))
    have hint : P.map p x ∈ T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} :=
      ⟨htarget p x hxp, hmaps.symm ▸ htarget q y hyq⟩
    obtain ⟨z, hz, hzx⟩ := (P.cEu p q).symm.subset hint
    have bcz : z = x := P.injective p ⟨hz.1.1, hz.2⟩ hxp hzx
    subst z
    exact P.injective q ⟨hz.1.2, hz.2⟩ hyq ((P.agrees p q x hz).symm.trans hmaps)
  refine ⟨g, hPL, hinj, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    rw [hvalue p x hp]
    exact (htarget p x hp).2
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp ((m6h T).symm.subset hx)
    exact (hvalue p (x, 0) ⟨hp, by norm_num⟩).trans (P.central p x hp)
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    rw [hvalue p x hp]
    exact P.proper p x hp
theorem iYa.m4d
    [FiniteDimensional ℝ E] {T : aqk R D b}
    (P : iYa T) (hb : b.f8)
    (kZ : ∀ x : D2, (b x : E) ∈ frontier R ↔ (x : V2) ∈ Q2) :
    Nonempty (bRe R b) := by
  obtain ⟨g, hg, hgi, hgm, hgc, hgp⟩ := abNC P
  obtain ⟨f, hf, hfb⟩ := hb
  have hfm : MapsTo f D2 D := by
    intro x hx
    rw [← hfb ⟨x, hx⟩]
    exact (b ⟨x, hx⟩).property
  have hfi : InjOn f D2 := by
    intro x hx y hy hxy
    have heq : b ⟨x, hx⟩ = b ⟨y, hy⟩ :=
      Subtype.ext ((hfb ⟨x, hx⟩).trans (hxy.trans (hfb ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (b.injective heq)
  have hid : fF (id : ℝ → ℝ) I := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
      aa2 (show (-1 : ℝ) < 1 by norm_num)
    exact ⟨K, hK, hKI, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let F : V2 × ℝ → E × ℝ := Prod.map f id
  have hF : MapsTo F (D2 ×ˢ I) (D ×ˢ I) := fun x hx => ⟨hfm hx.1, hx.2⟩
  refine ⟨{
    map := g ∘ F
    afd := hg.comp (hf.prodMap hid) hF
    injective := ?_
    inside := hgm.comp hF
    proper := ?_
    central := ?_ }⟩
  · intro x hx y hy hxy
    have dYl : F x = F y := hgi (hF hx) (hF hy) hxy
    exact Prod.ext (hfi hx.1 hy.1 (congrArg (fun z : E × ℝ => z.1) dYl))
      (congrArg (fun z : E × ℝ => z.2) dYl)
  · intro x hx
    change g (F x) ∈ frontier R ↔ x.1 ∈ Q2
    rw [hgp (F x) (hF hx)]
    change f x.1 ∈ frontier R ↔ x.1 ∈ Q2
    rw [← hfb ⟨x.1, hx.1⟩]
    exact kZ ⟨x.1, hx.1⟩
  · intro x
    change g (f x, 0) = b x
    exact (hgc (f x) (hfm x.property)).trans (hfb x).symm
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem rmS {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hinter : closure U ∩ closure V = d)
    (hUB : c8 ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : c8 ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1}))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hD : Qf D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    IsConnected (interior (closure U ∪ closure V)) ∧
      frontier (interior (closure U ∪ closure V)) = b ∪ c ∧
      c8 ((ℝ × ℝ) × ℝ)
        (closure (interior (closure U ∪ closure V))) (b ∪ c) ∧
      c8 ((ℝ × ℝ) × ℝ)
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \
          interior (closure U ∪ closure V) ×ˢ {1}) ((b ∪ c) ×ˢ {1}) := by
  have oq : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have hR := hUB.gbU hVB hb hc hd hbd hcd hinter
  have hO := abSl hdim hb hc hd hbd hcd
    hU hV hUD hVD hUf hVf hinter hUB hVB hUE hVE K hK hD hcv hne hKD
  have eVS : interior (closure U) = U := by
    rw [hUB.aYn oq, ← hUf,
      closure_sdiff_frontier, hU.interior_eq]
  rw [abSo eVS hUD hVD] at hO
  exact ⟨hR.dIt oq,
    hR.dYC oq,
    (hR.bJ9 oq).symm ▸ hR, hO⟩
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem rmV {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hUB : c8 ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : c8 ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1})) :
    IsOpen (V \ closure U) ∧ IsConnected (V \ closure U) ∧
      frontier (V \ closure U) = b ∪ c ∧
      c8 ((ℝ × ℝ) × ℝ) (closure (V \ closure U)) (b ∪ c) ∧
      c8 ((ℝ × ℝ) × ℝ)
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ (V \ closure U) ×ˢ {1})
        ((b ∪ c) ×ˢ {1}) := by
  have oq : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have dRf := abPc hdim hb hc hd hbc hbd hcd
    hU hV hUV hVD hUf hVf hUB hVB hUE hVE
  have hR := dRf.abSA
  have csq : interior (closure V) = V := by
    rw [hVB.aYn oq, ← hVf,
      closure_sdiff_frontier, hV.interior_eq]
  have fxY : interior (closure (closure V \ closure U)) = V \ closure U := by
    rw [abSB isClosed_closure
      (hUB.bJ9 oq), csq]
  have hRcl : closure (V \ closure U) = closure (closure V \ closure U) := by
    rw [← fxY]
    exact hR.bJ9 oq
  have bex : frontier (V \ closure U) = b ∪ c := by
    rw [← fxY]
    exact hR.dYC oq
  have beF : IsConnected (V \ closure U) :=
    fxY ▸ hR.dIt oq
  have hUD : closure U ⊆ D := (closure_mono hUV).trans (hVD.trans interior_subset)
  have hO := abO6 hb hc hd hbc hbd hcd
    hV hUV hUD hUf hVf hUB hVE
  have iZp : closure U ×ˢ {(1 : ℝ)} ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1) :=
    dgS hUD
  have bnl : (closure U ×ˢ {(1 : ℝ)}) ∪
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) =
      frontier (D ×ˢ Icc (-1 : ℝ) 1) \ (V \ closure U) ×ˢ {1} := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨iZp hx, fun hxW => hxW.1.2 hx.1⟩
      · exact ⟨hx.1, fun hxW => hx.2 ⟨hxW.1.1, hxW.2⟩⟩
    · intro hx
      by_cases hxV : x ∈ V ×ˢ {(1 : ℝ)}
      · exact Or.inl ⟨by
          by_contra hxU
          exact hx.2 ⟨⟨hxV.1, hxU⟩, hxV.2⟩, hxV.2⟩
      · exact Or.inr ⟨hx.1, hxV⟩
  refine ⟨hV.sdiff isClosed_closure, beF, bex, ?_, ?_⟩
  · exact hRcl.symm ▸ hR
  · exact bnl ▸ hO
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.abOP
    {s : Set E} {C : Set F} {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : Qf C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (ci4 : Module.finrank ℝ F = 3) (ciK : Module.finrank ℝ E = 3)
    {p : E} (hp : p ∈ s) (A : E →ᵃ[ℝ] ℝ) (hpA : A p = 0)
    (hmin : ∀ x ∈ s, 0 ≤ A x) (hzero : s ∩ {x | A x = 0} = {p})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Ioo (0 : ℝ) ε, ∃ d : Set E,
      c8 (ℝ × ℝ) d (s ∩ {x | A x = β}) ∧
      (∀ x ∈ d, A x = β) ∧ d ∩ s = s ∩ {x | A x = β} ∧
      c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {p} d)
        (d ∪ (s ∩ {x | A x ≤ β})) ∧
      convexJoin ℝ {p} d ∩ s = s ∩ {x | A x ≤ β} ∧
      convexJoin ℝ {p} d ⊆ {x | A x ∈ Icc 0 β} ∧
      ∀ U : Set E, Convex ℝ U → s ⊆ U → convexJoin ℝ {p} d ⊆ U := by
  have hpoint : (↑({p} : Finset E) : Set E) ⊆ s := by
    simpa only [Finset.coe_singleton] using (singleton_subset_iff.mpr hp)
  obtain ⟨K, hK, hKs, hPK, _, hpure, k9, hconn⟩ :=
    he.abO4 hC hcv hne ci4 A {p} hpoint
  have hpK : p ∈ K.vertices := hPK (Finset.mem_singleton_self p)
  have mo (v : E) (hv : v ∈ K.vertices) (hvp : v ≠ p) : 0 < A v := by
    have hvs : v ∈ s := hKs.subset (K.vertices_subset_space hv)
    exact lt_of_le_of_ne (hmin v hvs) (fun heq => hvp (hzero.subset ⟨hvs, heq.symm⟩))
  obtain ⟨β, hβ, o8⟩ :=
    (K.asy hK).eit A hε
  have ace := (K.link p).bns
    (SimplicialComplex.bGT hK p) (hconn p hpK)
  obtain ⟨d, hd, aiW, cnE, hball⟩ :=
    K.abEB ciK hK hpure k9 A hpK hpA hβ.1
      (fun v hv hvp => o8 v hv (mo v hv hvp)) ace
  rw [hKs] at hd cnE hball
  have ju : convexJoin ℝ {p} d ⊆ {x | A x ∈ Icc 0 β} := by
    apply convexJoin_subset ?_ ?_ ((convex_Icc (0 : ℝ) β).affine_preimage A)
    · exact singleton_subset_iff.mpr (by change A p ∈ Icc 0 β; rw [hpA]; exact ⟨le_rfl, hβ.1.le⟩)
    · intro x hx
      change A x ∈ Icc 0 β
      rw [aiW x hx]
      exact ⟨hβ.1.le, le_rfl⟩
  have kS : convexJoin ℝ {p} d ∩ s = s ∩ {x | A x ≤ β} := by
    apply Subset.antisymm
    · exact fun x hx => ⟨hx.2, (ju hx.1).2⟩
    · exact fun x hx => ⟨hball.1 (Or.inr hx), hx.1⟩
  refine ⟨β, hβ, d, hd, aiW, cnE, hball, kS, ju, ?_⟩
  intro U hU hsU
  obtain ⟨n, P, hPi, hPe, hPb⟩ := hd.bIv
  let B := A - AffineMap.const ℝ E β
  have m6v : d ⊆ {x | B x = 0} := by
    intro x hx
    change A x - β = 0
    rw [aiW x hx, sub_self]
  have fxU : A.linear ≠ 0 := by
    intro hz
    have efh : A (P 0) = β := (hPb.subset (P.aWK 0)).2
    have h := A.linearMap_vsub (P 0) p
    change A.linear (P 0 - p) = A (P 0) - A p at h
    rw [hz, LinearMap.zero_apply, efh, hpA, sub_zero] at h
    exact hβ.1.ne h
  have gcq : B.linear ≠ 0 := by simpa [B] using fxU
  have hdP : c8 (ℝ × ℝ) d (P.boundary ℝ) := by rwa [hPb]
  have hdU : d ⊆ U := hdP.iYq P hPe hPi B gcq
    ciK m6v hU (by
      rintro x ⟨i, rfl⟩
      exact hsU (hPb.subset (P.aWK i)).1)
  exact convexJoin_subset (singleton_subset_iff.mpr (hsU hp)) hdU hU
end Homeomorph
end
section
open Set Geometry aoI
namespace Polygon
variable {E F ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F] [Finite ι] [Nonempty ι]
theorem m4G
    (hdim : Module.finrank ℝ E = 3) (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (q : E) (hpair : Pairwise (fun i j =>
      (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    (S : Set E) (adi : S ∩ {x | A x = 0} = ⋃ i, (P i).boundary ℝ)
    (hoff : ∃ x ∈ S, A x ≠ 0)
    {C : Set F} (hC : Qf C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (fvM : Module.finrank ℝ F = 3)
    (e : S ≃ₜ frontier C) (he : e.f8) :
    ∃ (j : ι) (d s₀ s₁ : Set E) (N : SimplicialComplex ℝ E),
      c8 (ℝ × ℝ) d ((P j).boundary ℝ) ∧
      c8 (ℝ × ℝ) s₀ ((P j).boundary ℝ) ∧
      c8 (ℝ × ℝ) s₁ ((P j).boundary ℝ) ∧
      d ⊆ {x | A x = 0} ∧ d ∩ S = (P j).boundary ℝ ∧
      s₀ ∪ s₁ = S ∧ s₀ ∩ s₁ = (P j).boundary ℝ ∧
      s₀ ∩ d = (P j).boundary ℝ ∧ s₁ ∩ d = (P j).boundary ℝ ∧
      N.faces.Finite ∧ S ∩ {x | A x = 0} = (P j).boundary ℝ ∪ N.space ∧
      d ∩ N.space ⊆ {q} ∧
      N.space = ⋃ i : {i : ι // i ≠ j}, (P i.val).boundary ℝ ∧
      ∃ (e₀ : (s₀ ∪ d : Set E) ≃ₜ frontier (aqr 1))
        (e₁ : (s₁ ∪ d : Set E) ≃ₜ frontier (aqr 1)), e₀.f8 ∧ e₁.f8 := by
  obtain ⟨j, d, N, hd, aiW, hcap, hN, hsplit, hdN, acg⟩ :=
    abOR hdim A hA n P hP q hpair S adi
  have hPS : (P j).boundary ℝ ⊆ S := hcap.symm.subset.trans inter_subset_right
  obtain ⟨x, hxS, hxA⟩ := hoff
  have hxP : x ∉ (P j).boundary ℝ := fun hx => hxA (aiW (hd.1 hx))
  obtain ⟨s₀, s₁, hs₀, hs₁, hunion, hinter, _⟩ :=
    he.mRC hC hcv hne fvM (P j) (hP j).2 (hP j).1 hPS ⟨x, hxS⟩ hxP
  have hsS : s₀ ⊆ S := subset_union_left.trans hunion.subset
  have hs'S : s₁ ⊆ S := subset_union_right.trans hunion.subset
  have rlR : s₀ ∩ d = (P j).boundary ℝ := by
    apply Subset.antisymm
    · exact fun _ hx => hcap.subset ⟨hx.2, hsS hx.1⟩
    · exact fun _ hx => ⟨hs₀.1 hx, hd.1 hx⟩
  have rlS : s₁ ∩ d = (P j).boundary ℝ := by
    apply Subset.antisymm
    · exact fun _ hx => hcap.subset ⟨hx.2, hs'S hx.1⟩
    · exact fun _ hx => ⟨hs₁.1 hx, hd.1 hx⟩
  obtain ⟨e₀, he₀, _⟩ := hs₀.ehc hd rlR
  obtain ⟨e₁, he₁, _⟩ := hs₁.ehc hd rlS
  exact ⟨j, d, s₀, s₁, N, hd, hs₀, hs₁, aiW, hcap, hunion, hinter,
    rlR, rlS, hN, hsplit, hdN, acg, e₀, e₁, he₀, he₁⟩
end Polygon
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.rlX
    {s : Set E} {C : Set F} {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : Qf C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3) (A : E → ℝ) (c : ℝ)
    (hneg : IsPreconnected (s ∩ {x | A x < c}))
    (hpos : IsPreconnected (s ∩ {x | c < A x}))
    (ajv : ∀ x ∈ s, A x = c →
      x ∈ closure (s ∩ {y | A y < c}) ∧
        x ∈ closure (s ∩ {y | c < A y}))
    {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (hPs : P.boundary ℝ ⊆ s ∩ {x | A x = c}) :
    s ∩ {x | A x = c} = P.boundary ℝ := by
  have hp0 := hPs (P.aWK 0)
  obtain ⟨p, hp⟩ := closure_nonempty_iff.mp
    (nonempty_of_mem (ajv (P 0) hp0.1 hp0.2).1)
  have hpP : p ∉ P.boundary ℝ := fun h => hp.2.ne (hPs h).2
  obtain ⟨U, V, hU, hV, hcover, hinter, _⟩ :=
    he.mRC hC hcv hne hdim P hP hinj
      (hPs.trans inter_subset_left) ⟨p, hp.1⟩ hpP
  have hUs : U ⊆ s := subset_union_left.trans hcover.subset
  have hVs : V ⊆ s := subset_union_right.trans hcover.subset
  have hUc := hU.isCompact.isClosed
  have hVc := hV.isCompact.isClosed
  have hsplit {W : Set E} (hW : IsPreconnected W) (hWs : W ⊆ s)
      (hnz : ∀ x ∈ W, A x ≠ c) : W ⊆ U ∨ W ⊆ V := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hW U V hUc hVc
      (hWs.trans hcover.symm.subset)
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxU, hxV⟩
    exact hnz x hx (hPs (hinter.subset ⟨hxU, hxV⟩)).2
  have m6z := hsplit hneg inter_subset_left (fun x hx => (show A x < c from hx.2).ne)
  have c5S := hsplit hpos inter_subset_left (fun x hx => (show c < A x from hx.2).ne')
  have eB8 : ¬ s ⊆ U := by
    obtain ⟨x, hxV, hxP⟩ := hV.sdiff_nonempty
    exact fun h => hxP (hinter.subset ⟨h (hVs hxV), hxV⟩)
  have fu6 : ¬ s ⊆ V := by
    obtain ⟨x, hxU, hxP⟩ := hU.sdiff_nonempty
    exact fun h => hxP (hinter.subset ⟨hxU, h (hUs hxU)⟩)
  have oL {Z : Set E} (hZ : IsClosed Z)
      (hnZ : s ∩ {x | A x < c} ⊆ Z)
      (hpZ : s ∩ {x | c < A x} ⊆ Z) : s ⊆ Z := by
    intro x hx
    rcases lt_trichotomy (A x) c with hn | hz | hp
    · exact hnZ ⟨hx, hn⟩
    · exact closure_minimal hpZ hZ (ajv x hx hz).2
    · exact hpZ ⟨hx, hp⟩
  apply Subset.antisymm _ hPs
  rcases m6z with hnU | hnV
  · rcases c5S with hpU | hpV
    · exact (eB8 (oL hUc hnU hpU)).elim
    · intro x hx
      obtain ⟨hxn, hxp⟩ := ajv x hx.1 hx.2
      exact hinter.subset ⟨closure_minimal hnU hUc hxn, closure_minimal hpV hVc hxp⟩
  · rcases c5S with hpU | hpV
    · intro x hx
      obtain ⟨hxn, hxp⟩ := ajv x hx.1 hx.2
      exact hinter.subset ⟨closure_minimal hpU hUc hxp, closure_minimal hnV hVc hxn⟩
    · exact (fu6 (oL hVc hnV hpV)).elim
theorem f8.abO3
    {s : Set E} {C : Set F} {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : Qf C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3) (A : E → ℝ) (c : ℝ)
    (hneg : IsPreconnected (s ∩ {x | A x < c}))
    (hpos : IsPreconnected (s ∩ {x | c < A x}))
    (ajv : ∀ x ∈ s, A x = c →
      x ∈ closure (s ∩ {y | A y < c}) ∧
        x ∈ closure (s ∩ {y | c < A y}))
    (hpres : asa (s ∩ {x | A x = c}))
    (oW : (s ∩ {x | A x = c}).Nonempty) :
    ∃ n : ℕ, ∃ P : Polygon E (n + 3),
      Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = s ∩ {x | A x = c} := by
  obtain ⟨m, n, P, hP, hcover, _⟩ := hpres
  obtain ⟨x, hx⟩ := oW
  obtain ⟨i, _⟩ := mem_iUnion.mp (hcover.subset hx)
  have hPs : (P i).boundary ℝ ⊆ s ∩ {x | A x = c} :=
    (subset_iUnion (fun j => (P j).boundary ℝ) i).trans hcover.symm.subset
  exact ⟨n i, P i, (hP i).1, (hP i).2,
    (he.rlX hC hcv hne hdim A c
      hneg hpos ajv (P i) (hP i).2 (hP i).1 hPs).symm⟩
end Homeomorph
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u v w
namespace PoincareMT.M38
theorem kau {I : Type u} {P : I → Type v} {O : Type w}
    [∀ i, Qd (P i)] [Qd O]
    (e : ∀ i, Qb (P i) O) {i j : I} {x : P i} {y : P j}
    (hx : x ∈ (e i).source) (hy : y ∈ (e j).source) :
    (dXb e).include i x = (dXb e).include j y ↔ e i x = e j y := by
  by_cases hij : i = j
  · subst j
    constructor
    · intro h
      exact congrArg (e i) ((dXb e).qI2 i h)
    · intro h
      exact congrArg ((dXb e).include i) ((e i).injOn hx hy h)
  · rw [(dXb e).bZv]
    change (x ∈ (bJY e i j).source ∧ bJY e i j x = y) ↔ _
    rw [c4h e hij]
    exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable def bue (j : ciE F T hT)
    (x : a9x F T hT j) : bDO F T hT P :=
  (dXh F T hT P).include j x
theorem gQg (j : ciE F T hT) :
    IsOpenEmbedding (bue F T hT P j) :=
  (dXh F T hT P).buM j
theorem eBg (x : azS F T hT) :
    a8g F T hT P (.inl x)
      ⟨chartAt cZ x x,
        (chartAt cZ x).map_source (mem_chart_source _ x)⟩ = x :=
  (chartAt cZ x).left_inv (mem_chart_source _ x)
theorem aafn :
    (⋃ x : azS F T hT,
      Set.range (a8g F T hT P (.inl x))) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨x, ?_⟩
  exact ⟨⟨chartAt cZ x x,
    (chartAt cZ x).map_source (mem_chart_source _ x)⟩,
      eBg F T hT P x⟩
theorem mBx :
    ∃ f : azS F T hT → bDO F T hT P,
      IsOpenEmbedding f ∧ ∀ x z,
        f (a8g F T hT P (.inl x) z) = bue F T hT P (.inl x) z := by
  let q : ∀ x : azS F T hT,
      a9x F T hT (.inl x) → azS F T hT :=
    fun x => a8g F T hT P (.inl x)
  let f := fun x : azS F T hT => bue F T hT P (.inl x)
  obtain ⟨G, hG, hGq⟩ := Poincare.Gluing.gJ3
    (q := q) (f5j F T hT P)
    (f := f) (fun x => gQg F T hT P (.inl x))
    (fun x y a b => kau (a8g F T hT P)
      (i := .inl x) (j := .inl y) (x := a) (y := b)
      (by rw [eZR]; exact Set.mem_univ _)
      (by rw [eZR]; exact Set.mem_univ _))
  let H : azS F T hT ≃ₜ (⋃ x, Set.range (q x)) :=
    (Homeomorph.Set.univ _).symm.trans
      (Homeomorph.setCongr (aafn F T hT P).symm)
  refine ⟨G ∘ H, hG.comp H.isOpenEmbedding, ?_⟩
  intro x z
  have hH : H (q x z) = ⟨q x z, Set.mem_iUnion.mpr ⟨x, Set.mem_range_self z⟩⟩ :=
    Subtype.ext rfl
  rw [Function.comp_apply, hH]
  exact hGq x z
noncomputable def azT :
    azS F T hT → bDO F T hT P :=
  Classical.choose (mBx F T hT P)
theorem f5b : IsOpenEmbedding (azT F T hT P) :=
  (Classical.choose_spec (mBx F T hT P)).1
theorem dHC (x : azS F T hT)
    (z : a9x F T hT (.inl x)) :
    azT F T hT P (a8g F T hT P (.inl x) z) =
      bue F T hT P (.inl x) z :=
  (Classical.choose_spec (mBx F T hT P)).2 x z
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
abbrev cLl := aEE F T hT P S ⊕ (S × Bool)
abbrev blE :
    cLl F T hT P S → TopologicalSpace.Opens cZ
  | .inl x => ⟨(chartAt cZ x).target, (chartAt cZ x).open_target⟩
  | .inr _ => auW
instance fsa (j : cLl F T hT P S) :
    Nonempty (blE F T hT P S j) := by
  cases j with
  | inl x => exact ⟨⟨chartAt cZ x x,
      (chartAt cZ x).map_source (mem_chart_source _ x)⟩⟩
  | inr a => exact coF
instance afxb (j : cLl F T hT P S) :
    Nonempty ↥(blE F T hT P S j : Set cZ) :=
  fsa F T hT P S j
noncomputable def a9w (j : cLl F T hT P S) :
    Qb (blE F T hT P S j) (aEE F T hT P S) :=
  match j with
  | .inl x => (chartAt cZ x).symm.subtypeRestr
      (fsa F T hT P S (.inl x))
  | .inr a => aL9 F T hT P S a
theorem eZF (x : aEE F T hT P S) :
    (a9w F T hT P S (.inl x)).source = Set.univ := by
  change ((chartAt cZ x).symm.subtypeRestr
    (fsa F T hT P S (.inl x))).source = _
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  ext z
  exact iff_of_true z.property (Set.mem_univ _)
theorem f40 (x : aEE F T hT P S) :
    IsOpenEmbedding (a9w F T hT P S (.inl x)) :=
  (a9w F T hT P S (.inl x)).isOpenEmbedding
    (eZF F T hT P S x)
theorem gPR (j : cLl F T hT P S) :
    letI := (blE F T hT P S j).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (a9w F T hT P S j)
        (a9w F T hT P S j).source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (a9w F T hT P S j).symm
        (a9w F T hT P S j).target := by
  cases j with
  | inl x =>
      exact qGf (chartAt cZ x).symm
        (blE F T hT P S (.inl x))
        (fsa F T hT P S (.inl x))
        contMDiffOn_chart_symm contMDiffOn_chart
  | inr a => exact z9G F T hT P S a
theorem aaad (j k : cLl F T hT P S) (hjk : j ≠ k) :
    IsClosed {q : blE F T hT P S j × blE F T hT P S k |
      q.1 ∈ (a9w F T hT P S j).source ∧
      q.2 ∈ (a9w F T hT P S k).source ∧
      a9w F T hT P S j q.1 = a9w F T hT P S k q.2} := by
  cases j with
  | inl x =>
      cases k with
      | inl y =>
          simp only [eZF, Set.mem_univ, true_and]
          exact isClosed_eq
            ((f40 F T hT P S x).continuous.comp continuous_fst)
            ((f40 F T hT P S y).continuous.comp continuous_snd)
      | inr a =>
          have h := (qFV F T hT P S a).preimage
            (continuous_snd.prodMk
              ((f40 F T hT P S x).continuous.comp continuous_fst))
          simp only [eZF, Set.mem_univ, true_and]
          change IsClosed {q : blE F T hT P S (.inl x) × auW |
            q.2 ∈ (aL9 F T hT P S a).source ∧
              a9w F T hT P S (.inl x) q.1 = aL9 F T hT P S a q.2}
          convert h using 1
          ext q
          exact and_congr Iff.rfl eq_comm
  | inr a =>
      cases k with
      | inl y =>
          have h := (qFV F T hT P S a).preimage
            (continuous_fst.prodMk
              ((f40 F T hT P S y).continuous.comp continuous_snd))
          simp only [eZF, Set.mem_univ, true_and]
          exact h
      | inr b =>
          have hab : a ≠ b := fun h => hjk (congrArg Sum.inr h)
          have hempty : {q : auW × auW |
              q.1 ∈ (aL9 F T hT P S a).source ∧
              q.2 ∈ (aL9 F T hT P S b).source ∧
              aL9 F T hT P S a q.1 = aL9 F T hT P S b q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro q ⟨hx, hy, heq⟩
            exact Set.disjoint_left.mp (qFX F T hT P S a b hab)
              ((aL9 F T hT P S a).map_source hx)
              (heq.symm ▸ (aL9 F T hT P S b).map_source hy)
          change IsClosed {q : auW × auW |
            q.1 ∈ (aL9 F T hT P S a).source ∧
            q.2 ∈ (aL9 F T hT P S b).source ∧
            aL9 F T hT P S a q.1 = aL9 F T hT P S b q.2}
          rw [hempty]
          exact isClosed_empty
noncomputable def dXa := dXb (a9w F T hT P S)
abbrev by9 := Quotient (dXa F T hT P S).setoid
theorem z9Z : T2Space (by9 F T hT P S) :=
  qGg (fun j => (blE F T hT P S j : Set cZ))
    (a9w F T hT P S) (aaad F T hT P S)
@[implicit_reducible]
noncomputable def fr9 :
    ChartedSpace cZ (by9 F T hT P S) :=
  Poincare.Gluing.atE
    (fun j => (blE F T hT P S j : Set cZ))
    (fun j => (blE F T hT P S j).isOpen) (dXa F T hT P S)
theorem qF9 :
    letI := fr9 F T hT P S
    IsManifold (𝓡 3) ∞ (by9 F T hT P S) :=
  Poincare.Gluing.aQU
    (fun j => (blE F T hT P S j : Set cZ))
    (fun j => (blE F T hT P S j).isOpen) (dXa F T hT P S)
    (kav _ _ _ (gPR F T hT P S))
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff Classical
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
private theorem r4E
    {radius : M → ℝ} {p : M} {P : aeO radius p}
    {x : Bool × Bool → M} (caps : aeO.aqm P x)
    (s : Bool × Bool)
    {F : Qb (Qe ℝ (Fin 2)) M}
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F lo a b ua wa ub wb ra rb)
    (cut : Set M) (j₀ : Fin B.interface.count × Bool) (k : Fin 3) (v : M)
    (hinter : (caps.face s).carrier ∩ B.carrier = cut)
    (j8 : cut = ((B.face j₀).boundary k).map '' Icc (0 : ℝ) 1)
    (bUH : cut ⊆ frontier B.carrier)
    (abZ : ∀ j, j ≠ j₀ → (B.face j).carrier ∩ cut ⊆ {v})
    {c d : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (ahd : cut = ((caps.face s).boundary 0).map '' uIcc c d)
    (j : Fin B.interface.count × Bool) :
    aqX (caps.coordinates s) (B.adI j)
      (afS caps.iO) (B.aa5 j) := by
  have hsub : (caps.face s).carrier ∩ (B.face j).carrier ⊆ cut := by
    rw [← hinter]
    exact inter_subset_inter_right _ (subset_iUnion (fun v => (B.face v).carrier) j)
  have cW {q : M} (hq : q ∈ (caps.face s).carrier ∩ (B.face j).carrier) :
      q ∈ frontier (caps.face s).carrier ∧ q ∈ frontier (B.face j).carrier := by
    have g2F := hsub hq
    have bGH := bUH g2F
    have bpi : q ∈ frontier (caps.face s).carrier := by
      apply (caps.face s).aPE 0
      rw [ahd] at g2F
      exact image_mono (uIcc_subset_Icc hc hd) g2F
    exact ⟨bpi, ⟨subset_closure hq.2, fun h => bGH.2
      (interior_mono (subset_iUnion _ j) h)⟩⟩
  by_cases hj : j = j₀
  · subst j
    have heq : (caps.face s).carrier ∩ (B.face j₀).carrier = cut := by
      apply subset_antisymm hsub
      intro q hq
      have bpi := (hinter.symm ▸ hq).1
      exact ⟨bpi, (B.face j₀).aoL.frontier_subset
        ((B.face j₀).aPE k (j8 ▸ hq))⟩
    apply aqX.dAT 0 k c d 0 1 hc hd (by simp) (by simp)
    · rw [← caps.aCZ, ← B.aLP, heq, ahd, caps.amf]
    · rw [← caps.aCZ, ← B.aLP, heq,
        uIcc_of_le zero_le_one, ← B.ckQ, ← j8]
  · have hpoint : (caps.face s).carrier ∩ (B.face j).carrier ⊆ {v} :=
      fun _ hq => abZ j hj ⟨hq.2, hsub hq⟩
    by_cases hn : ((caps.face s).carrier ∩ (B.face j).carrier).Nonempty
    · obtain ⟨q, hq⟩ := hn
      apply aqX.point q
      · rw [← caps.c0p]
        exact (cW hq).1
      · rw [← B.c0p]
        exact (cW hq).2
      · rw [← caps.aCZ, ← B.aLP]
        intro z hz
        exact (mem_singleton_iff.mp (hpoint hz)).trans (mem_singleton_iff.mp (hpoint hq)).symm
    · apply aqX.disjoint
      rw [← caps.aCZ, ← B.aLP]
      exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
namespace afO
variable {D : afO (M := M)}
namespace aNz
variable
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → M}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions} {a b trim : ℝ} {terminal : Bool}
  {g : D.aE6 e R (chartAt (Qe ℝ (Fin 2)) (chart R)).symm a b}
  (E : D.aNz P region chart caps e R g terminal trim)
theorem fbw : D.ahk e terminal trim ∈
    ((caps (D.afi e terminal)).face E.ab0).carrier := by
  rw [← E.eoM]
  exact ((caps (D.afi e terminal)).face E.ab0).aoL.frontier_subset
    (((caps (D.afi e terminal)).face E.ab0).aPE
      E.aZt ⟨1, by simp, rfl⟩)
theorem r4F
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (aIF : trim ∈ Ioo (0 : ℝ) 1)
    (hmatch : ∃ i j : Bool × Bool, ∃ k : Fin 3, i ≠ j ∧ (k = 1 ∨ k = 2) ∧
      ∀ s, s = i ∨ s = j →
        (((caps (D.afi e terminal)).face s).boundary k).map 1 =
          D.ahk e terminal trim) :
    ∀ p s, region p s = R → D.ahk e terminal trim ∈ ((caps p).face s).carrier →
      p = D.afi e terminal ∧ s = E.ab0 := by
  obtain ⟨i, j, k, hij, hk, j6⟩ := hmatch
  obtain ⟨hne, _, hinc⟩ := D.nx3 P caps region hdisjoint
    aus hclosed (D.afi e terminal) e terminal aIF hij k hk j6
  have hE := ((hinc _ E.ab0).mp E.fbw).2
  intro p s hsR hs
  obtain ⟨rfl, hsij⟩ := (hinc p s).mp hs
  refine ⟨rfl, ?_⟩
  rcases hsij with rfl | rfl <;> rcases hE with hE | hE
  · exact hE.symm
  · exfalso
    apply hne
    rw [hsR, ← E.ab0_region, hE]
  · exfalso
    apply hne
    rw [← hE, E.ab0_region, hsR]
  · exact hE.symm
omit [T2Space M] in
theorem r4G {r : ℝ} (hr : 0 ≤ r) :
    E.be8 r =
      (((caps (D.afi e terminal)).face E.ab0).boundary 0).map ''
        uIcc (if E.aZt = 1 then 1 else 0)
          (if E.aZt = 1 then 1 - r else r) := by
  by_cases he : E.aZt = 1
  · simp only [if_pos he, uIcc_of_ge (show 1 - r ≤ 1 by linarith)]
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      simpa only [if_pos he] using (E.ckL u).symm
    · rintro ⟨t, ht, rfl⟩
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simpa only [if_pos he, sub_sub_cancel] using E.ckL (1 - t)
  · simp only [if_neg he, uIcc_of_le hr]
    exact image_congr (fun u _ => by simpa only [if_neg he] using E.ckL u)
omit [T2Space M] in
theorem adPC {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (chartAt (Qe ℝ (Fin 2)) (chart R)).symm
      (chartAt (Qe ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) +
        u • E.direction) ∈ (P (D.afi e terminal)).ab0 E.ab0 := by
  rw [E.ckL]
  apply (caps (D.afi e terminal)).r4H
  split_ifs <;> constructor <;> linarith [hu.1, hu.2]
theorem r4I {r : ℝ} (hr : r < 1)
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (hunique : ∀ p s, region p s = R →
      D.ahk e terminal trim ∈ ((caps p).face s).carrier →
        p = D.afi e terminal ∧ s = E.ab0)
    (p : D.vertices) (s : Bool × Bool) (hsR : region p s = R) :
    E.be8 r ∩ ((caps p).face s).carrier =
      if p = D.afi e terminal ∧ s = E.ab0 then E.be8 r else ∅ := by
  classical
  by_cases aeG : p = D.afi e terminal ∧ s = E.ab0
  · rcases aeG with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    exact inter_eq_left.mpr (E.hoO hr.le)
  · rw [if_neg aeG]
    apply eq_empty_iff_forall_notMem.mpr
    rintro q ⟨⟨u, hu, rfl⟩, hq⟩
    have hp : p = D.afi e terminal := by
      by_contra hp
      exact disjoint_left.mp (hdisjoint p (D.afi e terminal) hp)
        ((caps p).d1r s hq)
        ((caps (D.afi e terminal)).d1r E.ab0
          (E.hoO hr.le ⟨u, hu, rfl⟩))
    subst p
    have hs : s ≠ E.ab0 := fun hs => aeG ⟨rfl, hs⟩
    by_cases hu0 : u = 0
    · subst u
      have lC := (caps (D.afi e terminal)).cGO E.ab0 E.fbw
      rw [E.ab0_region] at lC
      simp only [zero_smul, add_zero,
        (chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)).left_inv lC] at hq
      exact aeG (hunique _ s hsR hq)
    · exact disjoint_left.mp ((P (D.afi e terminal)).jlT hs.symm)
        (E.adPC ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hu.2.trans_lt hr⟩)
        ((caps (D.afi e terminal)).c1g_sector s hq)
end aNz
namespace aGE.aPD
variable
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → M}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {cut : D.ajr → Bool → ℝ} {e : D.ajr} {R : D.regions}
  {S : D.aGE e R
    (chartAt (Qe ℝ (Fin 2)) (chart R)).symm (cut e false) (1 - cut e true)}
  (L : D.aNz P region chart caps e R (S.piece S.asn) false (cut e false))
  (T : D.aNz P region chart caps e R (S.piece S.asR) true (cut e true))
  (K : S.aPD L.direction T.direction)
  {r δ : ℝ} (i : Fin S.count) (B : (S.piece i).azF (K.atz i) δ r r)
omit [T2Space M] in
theorem n5g (hi : i = S.asn) :
    B.faces.akV = L.be8 r := by
  subst i
  simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, S.ceY, S.aJ7, K.first,
    aNz.be8, ahk, Bool.false_eq_true, ite_false] using
    B.gpq (S.aAR S.asn).le
omit [T2Space M] in
theorem n5h (hi : i = S.asR) :
    B.faces.ajW = T.be8 r := by
  subst i
  simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, S.b9r, S.aId, K.last,
    aNz.be8, ahk, ite_true] using
    B.gpr (S.aAR S.asR).le
theorem adPD
    (hr : r < 1)
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (nx4 : ∀ p s, region p s = R →
      D.ahk e false (cut e false) ∈ ((caps p).face s).carrier →
        p = D.afi e false ∧ s = L.ab0)
    (nx5 : ∀ p s, region p s = R →
      D.ahk e true (cut e true) ∈ ((caps p).face s).carrier →
        p = D.afi e true ∧ s = T.ab0)
    (g2p : B.faces.carrier ∩ D.aYG caps region R =
      (if i = S.asn then L.be8 r else ∅) ∪
        (if i = S.asR then T.be8 r else ∅))
    (p : D.vertices) (s : Bool × Bool) (hsR : region p s = R) :
    B.faces.carrier ∩ ((caps p).face s).carrier =
      (if i = S.asn ∧ p = D.afi e false ∧ s = L.ab0
        then L.be8 r else ∅) ∪
      (if i = S.asR ∧ p = D.afi e true ∧ s = T.ab0
        then T.be8 r else ∅) := by
  have hcap : ((caps p).face s).carrier ⊆ D.aYG caps region R := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨(p, s), hsR⟩, hq⟩
  have heq : B.faces.carrier ∩ ((caps p).face s).carrier =
      (B.faces.carrier ∩ D.aYG caps region R) ∩ ((caps p).face s).carrier := by
    ext q
    exact ⟨fun h => ⟨⟨h.1, hcap h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [heq, g2p, union_inter_distrib_right]
  apply congrArg₂ (fun X Y : Set M => X ∪ Y)
  · by_cases hi : i = S.asn
    · simp only [ite_and, if_pos hi,
        L.r4I hr hdisjoint nx4 p s hsR]
    · simp only [ite_and, if_neg hi, empty_inter]
  · by_cases hi : i = S.asR
    · simp only [ite_and, if_pos hi,
        T.r4I hr hdisjoint nx5 p s hsR]
    · simp only [ite_and, if_neg hi, empty_inter]
theorem adJY
    (hr : r < 1)
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (aus : ∀ p s, (P p).ab0 s ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p s))
    (hclosed : ∀ p s, (P p).a3F s ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p s)))
    (aIF : ∀ terminal, cut e terminal ∈ Ioo (0 : ℝ) 1)
    (hmatch : ∀ terminal, ∃ s t : Bool × Bool, ∃ k : Fin 3,
      s ≠ t ∧ (k = 1 ∨ k = 2) ∧ ∀ v, v = s ∨ v = t →
        (((caps (D.afi e terminal)).face v).boundary k).map 1 =
          D.ahk e terminal (cut e terminal))
    (g2p : B.faces.carrier ∩ D.aYG caps region R =
      (if i = S.asn then L.be8 r else ∅) ∪
        (if i = S.asR then T.be8 r else ∅))
    (p : D.vertices) (s : Bool × Bool) (hsR : region p s = R)
    (j : Fin B.faces.interface.count × Bool) :
    aqX ((caps p).coordinates s) (B.faces.adI j)
      (afS (caps p).iO) (B.faces.aa5 j) := by
  have nx4 := L.r4F hdisjoint aus hclosed (aIF false) (hmatch false)
  have nx5 := T.r4F hdisjoint aus hclosed (aIF true) (hmatch true)
  have hinter := K.adPD L T i B hr hdisjoint nx4 nx5 g2p p s hsR
  have mNw : D.afi e false ≠ D.afi e true := by
    intro h
    have hm := congrArg Subtype.val h
    change (D.edge e.1 e.2).map 0 = (D.edge e.1 e.2).map 1 at hm
    have he := D.bzX e.1 e.2 (by simp) (by simp) hm
    norm_num at he
  have hr0 : 0 ≤ r := B.faces.dNY.le
  by_cases hL : i = S.asn ∧ p = D.afi e false ∧ s = L.ab0
  · have hT : ¬(i = S.asR ∧ p = D.afi e true ∧ s = T.ab0) :=
      fun h => mNw (hL.2.1.symm.trans h.2.1)
    rw [if_pos hL, if_neg hT, union_empty] at hinter
    have j8 := K.n5g L T i B hL.1
    have hp := hL.2.1
    have hs := hL.2.2
    subst p s
    apply r4E (caps (D.afi e false)) L.ab0 B.faces
      B.faces.akV (B.faces.agr, true) 2
      (B.faces.vertex (B.faces.agr.castSucc, false))
      (by rw [inter_comm, hinter, j8]) B.faces.fbO.symm
      (fun _ h => B.faces.b9t (Or.inl (Or.inr h)))
      B.faces.r4A
      (c := if L.aZt = 1 then 1 else 0)
      (d := if L.aZt = 1 then 1 - r else r)
      (by split_ifs <;> simp)
      (by split_ifs <;> constructor <;> linarith)
      (j8.trans (L.r4G hr0)) j
  by_cases hT : i = S.asR ∧ p = D.afi e true ∧ s = T.ab0
  · rw [if_neg hL, if_pos hT, empty_union] at hinter
    have j8 := K.n5h L T i B hT.1
    have hp := hT.2.1
    have hs := hT.2.2
    subst p s
    apply r4E (caps (D.afi e true)) T.ab0 B.faces
      B.faces.ajW (B.faces.agp, false) 0
      (B.faces.vertex (B.faces.agp.succ, true))
      (by rw [inter_comm, hinter, j8]) B.faces.ffy.symm
      (fun _ h => B.faces.b9t (Or.inr h))
      B.faces.r4z
      (c := if T.aZt = 1 then 1 else 0)
      (d := if T.aZt = 1 then 1 - r else r)
      (by split_ifs <;> simp)
      (by split_ifs <;> constructor <;> linarith)
      (j8.trans (T.r4G hr0)) j
  · rw [if_neg hL, if_neg hT, empty_union] at hinter
    apply aqX.disjoint
    rw [← (caps p).aCZ, ← B.faces.aLP]
    exact (disjoint_iff_inter_eq_empty.mpr hinter).symm.mono_right
      (subset_iUnion (fun v => (B.faces.face v).carrier) j)
end aGE.aPD
end afO
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt Plane (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Plane}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {x : D.vertices → Bool × Bool → M}
  (caps : ∀ p, aeO.aqm (P p) (x p))
  (region : D.vertices → Bool × Bool → D.regions)
noncomputable def bgW (R : D.regions) : List (Plane →ᵃ[ℝ] ℝ) := by
  classical
  exact D.kAo caps region R ++
    (Finset.univ : Finset (D.aGD chart cut S)).toList.flatMap
      (fun a => if a.1.1.1 = R then (B a.1 a.2).cyX else [])
omit [T2Space M] in
theorem gpc (p : D.aoB)
    (i : Fin (S p).count) (l : Plane →ᵃ[ℝ] ℝ) (hl : l ∈ (B p i).cyX) :
    l ∈ D.bgW chart cut S K B caps region p.1.1 := by
  classical
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨⟨p, i⟩, by simp, by simpa using hl⟩
omit [T2Space M] in
theorem eoC (R : D.regions)
    (l : Plane →ᵃ[ℝ] ℝ) (hl : l ∈ D.kAo caps region R) :
    l ∈ D.bgW chart cut S K B caps region R :=
  List.mem_append_left _ hl
structure adPz (cores : D.regions → vE) where
  mesh : D.regions → vE
  support : ∀ R, (mesh R).tobzA.support = (cores R).tobzA.support
  fvV : ∀ R, (mesh R).tobzA.caI (cores R).tobzA
  source : ∀ R, (mesh R).tobzA.support ⊆ (chartAt Plane (chart R : M)).target
  cYP : ∀ R, (chartAt Plane (chart R : M)).symm '' (mesh R).tobzA.support ⊆
    connectedComponentIn (acU D.centers D.radius)ᶜ R
  cover : ∀ R : D.regions, closure (connectedComponentIn (acU D.centers D.radius)ᶜ R) =
    D.aZu chart cut S K B caps region R ∪
      (chartAt Plane (chart R : M)).symm '' (mesh R).tobzA.support
  rE_contact : ∀ (p : D.aoB) (i : Fin (S p).count)
    (t : (mesh p.1.1).Triangle) (j : Fin (B p i).faces.interface.count × Bool),
    aqX (chartAt Plane (chart p.1.1 : M)).symm
      ((B p i).faces.adI j) (acE (mesh p.1.1) t)
      ((B p i).faces.aa5 j)
  dAG : ∀ (p : D.vertices) (i : Bool × Bool) (t : (mesh (region p i)).Triangle),
    aqX (chartAt Plane (chart (region p i) : M)).symm
      ((caps p).coordinates i) (acE (mesh (region p i)) t)
      (afS (caps p).iO)
structure r4D (cores : D.regions → vE)
    extends D.adPz chart cut S K B caps region cores where
  bxF : ∀ R, mesh R = (cores R).ac7
    (D.bgW chart cut S K B caps region R)
theorem adJ0
    (hx : ∀ p i, x p i = (chart (region p i) : M))
    (dv3 : ∀ p i, ((caps p).face i).carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (cores : D.regions → vE)
    (hsource : ∀ R, (cores R).tobzA.support ⊆ (chartAt Plane (chart R : M)).target)
    (wD : ∀ R, (chartAt Plane (chart R : M)).symm '' (cores R).tobzA.support ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ R)
    (hcover : ∀ R : D.regions, closure (connectedComponentIn (acU D.centers D.radius)ᶜ R) =
      D.aZu chart cut S K B caps region R ∪
        (chartAt Plane (chart R : M)).symm '' (cores R).tobzA.support)
    (afW : ∀ R, ((chartAt Plane (chart R : M)).symm '' (cores R).tobzA.support) ∩
      D.aZu chart cut S K B caps region R ⊆
        frontier (D.aZu chart cut S K B caps region R)) :
    Nonempty (D.r4D chart cut S K B caps region cores) := by
  classical
  let mesh := fun R => (cores R).ac7
    (D.bgW chart cut S K B caps region R)
  have hs (R) : (mesh R).tobzA.support = (cores R).tobzA.support :=
    (cores R).bxH _
  have aUu (R) : (mesh R).tobzA.support ⊆ (chartAt Plane (chart R : M)).target := by
    simpa only [hs R] using hsource R
  have klT (R) : (chartAt Plane (chart R : M)).symm '' (mesh R).tobzA.support ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ R := by
    simpa only [hs R] using wD R
  have hmono (R) (l : Plane →ᵃ[ℝ] ℝ)
      (hl : l ∈ D.bgW chart cut S K B caps region R) :
      (mesh R).aFJ l := (cores R).dNG _ hl
  have hdisjoint (R) : Disjoint
      ((chartAt Plane (chart R : M)).symm '' (mesh R).tobzA.support)
      (interior (D.aZu chart cut S K B caps region R)) := by
    apply disjoint_left.mpr
    intro q hq hi
    have hq' : q ∈ (chartAt Plane (chart R : M)).symm '' (cores R).tobzA.support := by
      simpa only [hs R] using hq
    exact (afW R ⟨hq', interior_subset hi⟩).2 hi
  have fq (R) : Disjoint
      ((chartAt Plane (chart R : M)).symm '' (mesh R).tobzA.support)
      (acU D.centers D.radius) := by
    apply disjoint_left.mpr
    intro q hq hK
    exact connectedComponentIn_subset _ _ (klT R hq) hK
  refine ⟨{
    mesh := mesh
    bxF := fun _ => rfl
    support := hs
    fvV := fun R => (cores R).dQy _
    source := aUu
    cYP := klT
    cover := fun R => by simpa only [hs R] using hcover R
    rE_contact := ?_
    dAG := ?_
  }⟩
  · intro p i t j
    have sW : (B p i).faces.carrier ⊆
        D.aZu chart cut S K B caps region p.1.1 := by
      intro q hq
      exact Or.inr (mem_iUnion.mpr ⟨⟨⟨p, i⟩, rfl⟩, hq⟩)
    have jG : (B p i).faces.akz ⊆ acU D.centers D.radius := by
      rw [(K p).go3 (B p) i]
      rintro q ⟨s, _, rfl⟩
      exact D.r3W p.1.2 s
    exact (B p i).adPq (mesh p.1.1) (aUu p.1.1)
      ((hdisjoint p.1.1).mono_right (interior_mono sW))
      ((fq p.1.1).mono_right jG)
      (fun l hl => hmono p.1.1 l (D.gpc
        chart cut S K B caps region p i l hl)) t j
  · intro p i t
    exact D.adPA caps region chart hx dv3 (region p i)
      (mesh (region p i)) (aUu (region p i)) subset_union_left
      (hdisjoint (region p i)) (fq (region p i))
      (fun l hl => hmono (region p i) l (D.eoC
        chart cut S K B caps region (region p i) l hl)) p i rfl t
end PoincareMT.Topology.Surface.afO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
private theorem adPL
    {M : Type*} [Qd M] [T2Space M] {e : ℝ → M}
    (he : ContinuousOn e (Icc (0 : ℝ) 1)) (hinj : InjOn e (Icc (0 : ℝ) 1))
    {A B : Set M} (hA : IsPreconnected A) (hB : IsPreconnected B)
    (bj6 : A ⊆ e '' Icc (0 : ℝ) 1) (hBsub : B ⊆ e '' Icc (0 : ℝ) 1) :
    IsPreconnected (A ∩ B) := by
  let f : Icc (0 : ℝ) 1 → M := fun t => e t
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp he
  have hfi : Function.Injective f := fun s t h => Subtype.ext (hinj s.2 t.2 h)
  have hA' : A ⊆ range f := by
    rintro q hq
    obtain ⟨t, ht, rfl⟩ := bj6 hq
    exact ⟨⟨t, ht⟩, rfl⟩
  have hB' : B ⊆ range f := by
    rintro q hq
    obtain ⟨t, ht, rfl⟩ := hBsub hq
    exact ⟨⟨t, ht⟩, rfl⟩
  let U : Set ℝ := Subtype.val '' (f ⁻¹' A)
  let V : Set ℝ := Subtype.val '' (f ⁻¹' B)
  have hU : IsPreconnected U :=
    (hA.preimage_of_isClosedMap hfi hf.isClosedMap hA').image Subtype.val
      continuous_subtype_val.continuousOn
  have hV : IsPreconnected V :=
    (hB.preimage_of_isClosedMap hfi hf.isClosedMap hB').image Subtype.val
      continuous_subtype_val.continuousOn
  have hUsub : U ⊆ Icc (0 : ℝ) 1 := by rintro _ ⟨t, _, rfl⟩; exact t.2
  have asj : V ⊆ Icc (0 : ℝ) 1 := by rintro _ ⟨t, _, rfl⟩; exact t.2
  have hUA : e '' U = A := by
    dsimp only [U]
    rw [image_image]
    exact image_preimage_eq_of_subset hA'
  have hVB : e '' V = B := by
    dsimp only [V]
    rw [image_image]
    exact image_preimage_eq_of_subset hB'
  rw [← hUA, ← hVB, ← hinj.image_inter hUsub asj]
  exact (isPreconnected_iff_ordConnected.mpr
    ((isPreconnected_iff_ordConnected.mp hU).inter
      (isPreconnected_iff_ordConnected.mp hV))).image e
    (he.mono (inter_subset_left.trans hUsub))
namespace bCf
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {F : Qb (Qe ℝ (Fin 2)) M}
  {lo hi : ℝ → ℝ} {a b : ℝ} {hab : a < b}
  (B : bCf F lo hi hab)
omit [T2Space M] in
theorem adPM {z : M} (hz : z ∈ F '' dNU lo hi a b)
    (hy : (m8 (F.symm z)).2 = lo (m8 (F.symm z)).1) :
    z ∈ (B.lower.boundary 2).map '' Icc (0 : ℝ) 1 := by
  obtain ⟨q, hq, rfl⟩ := hz
  rw [F.left_inv (B.a2C hq)] at hy
  let t : ℝ := ((m8 q).1 - a) / (b - a)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hq.1.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hq.1.2 a)⟩
  have heq : a + t * (b - a) = (m8 q).1 := by
    dsimp [t]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring
  refine ⟨t, ht, ?_⟩
  rw [B.fFS, heq]
  apply congrArg F
  apply m8.injective
  rw [m8.apply_symm_apply]
  exact Prod.ext rfl hy.symm
omit [T2Space M] in
theorem adPN {z : M} (hz : z ∈ B.upper.carrier)
    (acR : (m8 (F.symm z)).2 =
      lo (m8 (F.symm z)).1) :
    z = F (m8.symm (a, lo a)) := by
  rw [B.upper.bOw] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [B.nxk] at hw
  have afm : w 0 ∈ Icc a b ∧ w 1 ∈ Icc (0 : ℝ) 1 := by
    change w ∈ {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc (0 : ℝ) 1}
    rw [← dNS hab zero_lt_one]
    exact Or.inr hw
  have sW : m8.symm (a5k lo hi (m8 w)) ∈
      dNU lo hi a b := by
    change m8
      (m8.symm (a5k lo hi (m8 w))) ∈
        {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
    rw [m8.apply_symm_apply, ← i8p B.gap]
    exact ⟨m8 w, afm, rfl⟩
  rw [B.kz0, B.fAm, F.left_inv (B.a2C sW),
    m8.apply_symm_apply] at acR
  change lo (w 0) + w 1 * (hi (w 0) - lo (w 0)) = lo (w 0) at acR
  have hy : w 1 = 0 := by nlinarith [B.gap (w 0) afm.1]
  have jU := (gpO hab zero_lt_one w).mp hw
  simp only [sub_zero, div_one, hy] at jU
  have hx : w 0 = a := by
    have h := (div_le_iff₀ (sub_pos.mpr hab)).mp jU.2.1
    linarith [afm.1.1]
  rw [B.kz0, B.fAm]
  apply congrArg F
  apply congrArg m8.symm
  change (w 0, lo (w 0) + w 1 * (hi (w 0) - lo (w 0))) = (a, lo a)
  simp [hx, hy]
end bCf
namespace afO.aE6.azF
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qb (Qe ℝ (Fin 2)) M} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb δ ra rb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  (B : G.azF P δ ra rb)
  (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 ≤ z → z < δ →
    (G.strip P (t, z) ∈ acU D.centers D.radius ↔ z = 0))
include hzero
omit [T2Space M] in
private theorem nx7 {q : M} (hq : q ∈ B.faces.carrier) :
    q ∈ acU D.centers D.radius ↔
      (m8 (B.faces.coordinates.symm q)).2 = 0 := by
  rw [B.c8o] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  have sW : m8.symm z ∈ B.faces.rE := by
    rw [B.faces.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply] using hz
  have hinv : B.faces.coordinates.symm (G.strip P z) = m8.symm z := by
    rw [← B.bLe z]
    exact B.faces.coordinates.left_inv (B.faces.a2C sW)
  rw [hinv, m8.apply_symm_apply]
  exact hzero z.1 hz.1 z.2 hz.2.1 (hz.2.2.trans_lt (B.cxD hz.1).2)
theorem r4M (i : Fin B.faces.interface.count) :
    (B.faces.pair i).lower.carrier ∩ acU D.centers D.radius =
      ((B.faces.pair i).lower.boundary 2).map '' Icc (0 : ℝ) 1 := by
  apply subset_antisymm
  · rintro q ⟨hq, hK⟩
    exact (B.faces.pair i).adPM ((B.faces.pair i).c1g false hq)
      ((B.nx7 hzero (subset_iUnion
        (fun j => (B.faces.face j).carrier) (i, false) hq)).mp hK)
  · rintro q ⟨t, ht, rfl⟩
    have n8 : ((B.faces.pair i).lower.boundary 2).map t ∈ (B.faces.pair i).lower.carrier :=
      (B.faces.pair i).lower.aoL.frontier_subset
        ((B.faces.pair i).lower.aPE 2 ⟨t, ht, rfl⟩)
    refine ⟨n8, (B.nx7 hzero (subset_iUnion
      (fun j => (B.faces.face j).carrier) (i, false) n8)).mpr ?_⟩
    rw [(B.faces.pair i).fFS]
    have hx : B.faces.cut i.castSucc + t * (B.faces.cut i.succ - B.faces.cut i.castSucc) ∈
        Icc (B.faces.cut i.castSucc) (B.faces.cut i.succ) := by
      constructor <;> nlinarith [B.faces.aof (Fin.castSucc_lt_succ (i := i)), ht.1, ht.2]
    have hsource : m8.symm
        (B.faces.cut i.castSucc + t * (B.faces.cut i.succ - B.faces.cut i.castSucc), 0) ∈
        B.faces.coordinates.source := (B.faces.pair i).a2C
      ⟨hx, le_rfl, ((B.faces.pair i).gap _ hx).le⟩
    rw [B.faces.coordinates.left_inv hsource, m8.apply_symm_apply]
omit [T2Space M] in
theorem adPO (i : Fin B.faces.interface.count) :
    (B.faces.pair i).upper.carrier ∩ acU D.centers D.radius ⊆
      {B.faces.vertex (i.castSucc, false)} := by
  rintro q ⟨hq, hK⟩
  exact (B.faces.pair i).adPN hq
    ((B.nx7 hzero (subset_iUnion
      (fun j => (B.faces.face j).carrier) (i, true) hq)).mp hK)
theorem r4N (i : Fin B.faces.interface.count × Bool) :
    IsPreconnected ((B.faces.face i).carrier ∩ acU D.centers D.radius) ∧
      ∃ k : Fin 3, (B.faces.face i).carrier ∩ acU D.centers D.radius ⊆
        ((B.faces.face i).boundary k).map '' Icc (0 : ℝ) 1 := by
  rcases i with ⟨i, side⟩
  cases side
  · refine ⟨?_, 2, (B.r4M hzero i).subset⟩
    change IsPreconnected ((B.faces.pair i).lower.carrier ∩ _)
    rw [B.r4M hzero i]
    exact isPreconnected_Icc.image _ ((B.faces.pair i).lower.boundary 2).smooth.continuousOn
  · have hsub := B.adPO hzero i
    refine ⟨(show ((B.faces.pair i).upper.carrier ∩
        acU D.centers D.radius).Subsingleton from
      fun _ hx _ hy => (mem_singleton_iff.mp (hsub hx)).trans
        (mem_singleton_iff.mp (hsub hy)).symm).isPreconnected, 2, ?_⟩
    intro q hq
    have heq := mem_singleton_iff.mp (hsub hq)
    refine ⟨0, by simp, ?_⟩
    change ((B.faces.pair i).upper.boundary 2).map 0 = q
    rw [heq, (B.faces.pair i).left_edge]
    simp [ajc.vertex]
end afO.aE6.azF
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qe ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  {aWZ aVw : D.aoB → Qe ℝ (Fin 2)}
  (K : ∀ p, (S p).aPD (aWZ p) (aVw p)) {δ r : ℝ}
  (B : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
set_option maxHeartbeats 600000 in
theorem adPP
    (j8 : ∀ e t, cut e t ∈ Ioo (0 : ℝ) (1 / 3))
    (wD : ∀ p i, (B p i).faces.carrier ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ p.1.1))
    (hzero : ∀ p i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 ≤ z → z < δ →
      (((S p).piece i).strip ((K p).atz i) (t, z) ∈
        acU D.centers D.radius ↔ z = 0))
    (i j : D.aGD chart cut S) (hne : i.1.1.1 ≠ j.1.1.1)
    (v : Fin (B i.1 i.2).faces.interface.count × Bool)
    (w : Fin (B j.1 j.2).faces.interface.count × Bool) :
    aqX
      ((B i.1 i.2).faces.adI v) ((B j.1 j.2).faces.adI w)
      ((B i.1 i.2).faces.aa5 v) ((B j.1 j.2).faces.aa5 w) := by
  have hsub (i : D.aGD chart cut S)
      (v : Fin (B i.1 i.2).faces.interface.count × Bool) :
      ((B i.1 i.2).faces.face v).carrier ⊆ (B i.1 i.2).faces.carrier :=
    subset_iUnion (fun v => ((B i.1 i.2).faces.face v).carrier) v
  have htrace (i : D.aGD chart cut S)
      (v : Fin (B i.1 i.2).faces.interface.count × Bool) :
      ((B i.1 i.2).faces.face v).carrier ∩ acU D.centers D.radius ⊆
        (S i.1).c8s i.2 := by
    have h := (B i.1 i.2).kzK ((S i.1).aAR i.2) (hzero i.1 i.2)
    exact (inter_subset_inter_left _ (hsub i v)).trans h.subset
  have hinter := D.r3O hne
    (show ((B i.1 i.2).faces.face v).carrier \ acU D.centers D.radius ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ i.1.1.1 from
      fun q hq => D.d4r _
        ⟨wD i.1 i.2 (hsub i v hq.1), hq.2⟩)
    (show ((B j.1 j.2).faces.face w).carrier \ acU D.centers D.radius ⊆
      connectedComponentIn (acU D.centers D.radius)ᶜ j.1.1.1 from
      fun q hq => D.d4r _
        ⟨wD j.1 j.2 (hsub j w hq.1), hq.2⟩)
  by_cases he : i.1.1.2 = j.1.1.2
  · obtain ⟨hvi, k, hk⟩ := (B i.1 i.2).r4N (hzero i.1 i.2) v
    obtain ⟨hwj, l, hl⟩ := (B j.1 j.2).r4N (hzero j.1 j.2) w
    have hconnected : IsPreconnected
        (((B i.1 i.2).faces.face v).carrier ∩ ((B j.1 j.2).faces.face w).carrier) := by
      rw [hinter]
      apply adPL
        (D.edge i.1.1.2.1 i.1.1.2.2).smooth.continuousOn
        (D.bzX i.1.1.2.1 i.1.1.2.2) hvi hwj
      · exact (htrace i v).trans (((S i.1).nxU i.2).trans
          (image_mono Ioo_subset_Icc_self))
      · have h := (htrace j w).trans (((S j.1).nxU j.2).trans
          (image_mono Ioo_subset_Icc_self))
        have b52 := congrArg (fun e : D.ajr => (D.edge e.1 e.2).map) he
        rw [b52]
        exact h
    have u6 (p : D.aGD chart cut S)
        (v : Fin (B p.1 p.2).faces.interface.count × Bool) (k : Fin 3) :
        (((B p.1 p.2).faces.face v).boundary k).map '' Icc (0 : ℝ) 1 =
          (B p.1 p.2).faces.adI v '' affineSegment ℝ
            ((B p.1 p.2).faces.aa5 v (k.succAbove 0))
            ((B p.1 p.2).faces.aa5 v (k.succAbove 1)) := by
      rw [(B p.1 p.2).faces.ckQ, image_comp]
      apply congrArg (fun A => (B p.1 p.2).faces.adI v '' A)
      unfold affineSegment
      congr 1
      funext t
      simp [adz, AffineMap.lineMap_apply, add_comm]
    refine aqX.jxS
      _ _ _ _ ((B i.1 i.2).faces.bdy v)
      ((B j.1 j.2).faces.bdy w) ?_ k l ?_ ?_
    · simpa only [← (B i.1 i.2).faces.aLP v,
        ← (B j.1 j.2).faces.aLP w] using hconnected
    · rw [← (B i.1 i.2).faces.aLP v,
        ← (B j.1 j.2).faces.aLP w, ← u6 i v k, hinter]
      exact inter_subset_left.trans hk
    · rw [← (B i.1 i.2).faces.aLP v,
        ← (B j.1 j.2).faces.aLP w, ← u6 j w l, hinter]
      exact inter_subset_right.trans hl
  · apply aqX.disjoint
    rw [← (B i.1 i.2).faces.aLP v,
      ← (B j.1 j.2).faces.aLP w]
    apply disjoint_iff_inter_eq_empty.mpr
    rw [hinter]
    exact ((D.r4i chart j8 S he i.2 j.2).mono
      (htrace i v) (htrace j w)).inter_eq
end afO
end PoincareMT.Topology.Surface
end
