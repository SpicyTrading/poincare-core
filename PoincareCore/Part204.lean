/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Preorder.Finite
import PoincareCore.Part166
import PoincareCore.Part199
import PoincareCore.Part200
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => AddCircle
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => SimpleGraph
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => Continuous
local notation:max "Qh" => IsCompact
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
theorem mvg
    {v : E3} (hv : ‖v‖ = 1)
    (γ : S1 → Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (A B : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (hA : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    {a c s : Real} (hac : a < c) (hs : 0 < s) :
    ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, inner Real v y ≤ a → D y = y) ∧
      (∀ (t : Real) (p : S1), D (t • v + (γ p : E3)) = t • v + (γ p : E3)) ∧
      D '' (agE hv c s hs.ne' B '' ah3 v) =
        agE hv c s hs.ne' A '' ah3 v := by
  obtain ⟨J, q, ε, hε, hε1, Q, D₁, qyw, zQ9, zRa, j72,
    zRb, fGH⟩ := zRc
      hv γ hγ A B hA hB (show a < (a + c) / 2 by linarith)
  let P := ((B.trans Q).trans A.symm)
  have dss : Q '' range γ = range γ := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      rw [j72]
      exact mem_range_self p
    · rintro ⟨p, rfl⟩
      exact ⟨γ p, mem_range_self p, j72 p⟩
  have iJk : P '' sphere (0 : Hemisphere.Plane v) 1 =
      sphere (0 : Hemisphere.Plane v) 1 := by
    change (A.symm ∘ Q ∘ B) '' sphere (0 : Hemisphere.Plane v) 1 = _
    rw [image_comp, image_comp, hB, dss, ← hA, ← image_comp]
    have hid : (A.symm ∘ A) = id := funext A.symm_apply_apply
    rw [hid, image_id]
  have hdim : 1 < Module.rank Real (Hemisphere.Plane v) := by
    rw [← Module.finrank_eq_rank, J.toLinearEquiv.finrank_eq]
    norm_num
  let : Nontrivial (Hemisphere.Plane v) := Module.nontrivial_of_finrank_pos
    (R := Real) (by rw [J.toLinearEquiv.finrank_eq]; norm_num)
  have csv : P '' ball (0 : Hemisphere.Plane v) 1 = ball (0 : Hemisphere.Plane v) 1 := by
    simpa using P.toHomeomorph.f2G
      (Homeomorph.refl _) hdim (by simpa using iJk)
  have d7A (x : Hemisphere.Plane v) (hx : |‖x‖ - 1| < ε) : ‖P x‖ = ‖x‖ := by
    have hx0 : 0 < ‖x‖ := by have := (abs_lt.mp hx).1; linarith
    let p : S1 := ⟨‖x‖⁻¹ • J x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx0), J.norm_map, inv_mul_cancel₀ hx0.ne']⟩
    have hrep : ‖x‖ • J.symm (p : E2) = x := by
      apply J.injective
      rw [map_smul, J.apply_symm_apply]
      change ‖x‖ • (‖x‖⁻¹ • J x) = J x
      rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    have hg := fGH (q.symm p) ‖x‖ hx
    rw [q.apply_symm_apply, hrep] at hg
    have hp : P x = ‖x‖ • J.symm (q.symm p : E2) := by
      change A.symm (Q (B x)) = _
      rw [hg, A.symm_apply_apply]
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_pos hx0, J.symm.norm_map]
    simp
  obtain ⟨K, hK, hKO, H, afvM, auH, dAW⟩ :=
    zRd hv P csv iJk hε hε1 d7A
  let L := agE hv c s hs.ne' A
  let D₂ := (L.symm.trans H).trans L
  have qyx (y : E3) (hy : L.symm y ∉ K) : D₂ y = y := by
    change L (H (L.symm y)) = y
    rw [auH _ hy, L.apply_symm_apply]
  have mv5 (y : E3) (hy : inner Real v y ≤ c) : D₂ y = y := by
    apply qyx
    intro h
    have hp := (hKO h).1
    have he := bKP hv c s hs.ne' A (L.symm y)
    change inner Real v (L (L.symm y)) = _ at he
    rw [L.apply_symm_apply] at he
    nlinarith
  have zRe (t : Real) (p : S1) : D₂ (t • v + (γ p : E3)) = t • v + (γ p : E3) := by
    apply qyx
    intro h
    have hn := (hKO h).2
    have hγp : γ p ∈ A '' sphere (0 : Hemisphere.Plane v) 1 := by
      rw [hA]; exact mem_range_self p
    obtain ⟨x, hx, hxp⟩ := hγp
    have r8 : (Hemisphere.Plane v).orthogonalProjectionOnto
        (L.symm (t • v + (γ p : E3))) = x := by
      apply A.injective
      have he := dxg hv c s hs.ne' A
        (L.symm (t • v + (γ p : E3)))
      change (Hemisphere.Plane v).orthogonalProjectionOnto (L (L.symm _)) = _ at he
      rw [L.apply_symm_apply] at he
      have hp := congrArg Prod.snd ((aDg hv).symm_apply_apply (t, γ p))
      change (Hemisphere.Plane v).orthogonalProjectionOnto (t • v + (γ p : E3)) = γ p at hp
      rw [hp] at he
      exact he.symm.trans hxp.symm
    rw [r8, mem_sphere_zero_iff_norm.mp hx] at hn
    exact (lt_irrefl 1) hn
  have bzH (y : E3) : L (agE hv 0 1 one_ne_zero P y) =
      agE hv c s hs.ne' (B.trans Q) y := by
    rw [bgG]
    change (c + s * inner Real v (agE hv 0 1 one_ne_zero P y)) • v +
      (A ((Hemisphere.Plane v).orthogonalProjectionOnto
        (agE hv 0 1 one_ne_zero P y)) : E3) = _
    rw [bKP, dxg,
      zero_add, one_mul, bgG]
    change (c + s * inner Real v y) • v + (A (A.symm (Q (B _))) : E3) = _
    rw [A.apply_symm_apply]
    rfl
  have zRf : D₂ '' (agE hv c s hs.ne' (B.trans Q) ''
      ah3 v) = L '' ah3 v := by
    have heq : agE hv c s hs.ne' (B.trans Q) '' ah3 v =
        L '' (agE hv 0 1 one_ne_zero P '' ah3 v) := by
      rw [image_image]
      apply image_congr
      intro y _
      exact (bzH y).symm
    rw [heq, image_image]
    change (fun y => L (H (L.symm (L y)))) ''
      (agE hv 0 1 one_ne_zero P '' ah3 v) = _
    simp only [L.symm_apply_apply]
    rw [← image_image, dAW]
  refine ⟨D₁.trans D₂, ?_, ?_, ?_⟩
  · intro y hy
    change D₂ (D₁ y) = y
    rw [zQ9 y hy, mv5 y (hy.trans hac.le)]
  · intro t p
    change D₂ (D₁ (t • v + (γ p : E3))) = _
    rw [zRa, zRe]
  · change (D₂ ∘ D₁) '' _ = _
    rw [image_comp, mv6 hv
      (show (a + c) / 2 ≤ c by linarith) hs B Q D₁ zRb, zRf]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qqN
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (hunique : ∀ q, inner Real v (f q) = inner Real v (f p) →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun z => inner Real v (f z)) q = 0 → q = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) - x 0 ^ 2 + x 1 ^ 2)
    {ε : Real} (hε : 0 < ε) :
    ∃ r : Real, 0 < r ∧ r < ε ∧ agC r ⊆ e.source ∧
      let K := connectedComponentIn
        ((fun q => inner Real v (f q)) ⁻¹' {inner Real v (f p)}) p \ e '' aiU r
      (∀ i j : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn K (e (contact r j)) ↔ i.1 = j.1) ∨
      (∀ i j : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn K (e (contact r j)) ↔ i.2 = j.2) := by
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun q => inner Real v (f q)) :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  obtain ⟨_, a, _, has, _, _, _, _, _, r, hr, hrε, ckX,
      _, _, _, hinj, muw⟩ :=
    zLp hf hv p e he0 hep he hei zF hε
  have hrs : agC r ⊆ e.source := ckX.trans (ball_subset_closedBall.trans has)
  let K := connectedComponentIn
    ((fun q => inner Real v (f q)) ⁻¹' {inner Real v (f p)}) p \ e '' aiU r
  obtain ⟨_, fq, _, _, _, _⟩ :=
    iIU hh hunique e he0 hep zF hr hrs
  have hmem (i : Fin 2 × Fin 2) : e (contact r i) ∈ K := by
    exact (fq.symm.subset (mem_range_self i)).1
  let b : Fin 2 × Fin 2 → K := fun i => ⟨e (contact r i), hmem i⟩
  have hbi : Function.Injective b := fun i j hij =>
    hinj (congrArg Subtype.val hij)
  have j6y : K ⊆
      {q | inner Real v (f q) = inner Real v (f p)} \ e '' aiU r :=
    fun q hq => ⟨connectedComponentIn_subset _ _ hq.1, hq.2⟩
  refine ⟨r, hr, hrε, hrs, ?_⟩
  apply Poincare.Topology.zLr b hbi
  · intro q hq
    obtain ⟨γ, l, u, hγ, hγe, _, hlu, cUp, axW⟩ :=
      qvH hh hunique e he0 hep he hei zF hr hrs q hq
    exact ⟨γ, l, u, hγ.continuous, hγe.injective, hlu, cUp, axW⟩
  · intro α β hα hβ hαK hβK hα0 hα1 hβ0 hβ1
    exact muw α β hα hβ (fun t ht => j6y (hαK ht))
      (fun t ht => j6y (hβK ht)) hα0 hα1 hβ0 hβ1
end Poincare.Manifold.kG.ahp
end
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "C3" => ((ℝ × ℝ) × ℝ)
def bZd
    {X : Type*} [Qc X] {R : Set X} (τ : C3 → X)
    (hτ : ContinuousOn τ iG) (hR : MapsTo τ iG R) : C(a7l 0, R) where
  toFun z := ⟨τ z, hR ⟨z.property.1, by rw [show (z : C3).2 = 0 from z.property.2]; norm_num⟩⟩
  continuous_toFun := (hτ.comp_continuous continuous_subtype_val
    (fun z ↦ ⟨z.property.1, by rw [show (z : C3).2 = 0 from z.property.2]; norm_num⟩)).subtype_mk _
theorem aczA
    {X : Type*} [Qc X] {R : Set X} (τ : C3 → X)
    (hτ : ContinuousOn τ iG) (hR : MapsTo τ iG R) (sign : Bool → Bool)
    (A : Path (bZd τ hτ hR (bZe false (sign false)))
      (bZd τ hτ hR (bZe true (sign true))))
    (B : Path (bZd τ hτ hR (bZe false (!(sign false))))
      (bZd τ hτ hR (bZe true (!(sign true)))))
    (hold : ¬ (A.trans
      (((fyP false (sign false)).map (bZd τ hτ hR).continuous).trans
        (B.trans ((fyP true (sign true)).map
          (bZd τ hτ hR).continuous).symm)).symm).Homotopic
            (Path.refl (bZd τ hτ hR (bZe false (sign false))))) :
    ¬ (A.trans ((gZt sign).map
      (bZd τ hτ hR).continuous).symm).Homotopic
        (Path.refl (bZd τ hτ hR (bZe false (sign false)))) ∨
      ¬ (B.trans ((gZt (fun i ↦ !(sign i))).map
        (bZd τ hτ hR).continuous).symm).Homotopic
          (Path.refl (bZd τ hτ hR (bZe false (!(sign false))))) := by
  exact aczB
    (((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod (convex_singleton 0))
    (bZd τ hτ hR) (fyP false (sign false))
    (fyP true (sign true)) (gZt sign)
    (gZt (fun i ↦ !(sign i))) A B hold
end PoincareMT.aY.dO
end
section
open Set Geometry aDv wZ
namespace PoincareMT.aY.dO.bRr
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "Model" => (TR ∪ TL : Set P2)
variable {c : Bool → P2 → P2} {D T : Set P2} (E : bRr c D T)
theorem acA4
    (hcQ : ∀ j p, p ∈ source → (c j p ∈ frontier T ↔ p.1 = 0 ∨ p.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source)) :
    (∀ i (x : E.chain.aUK i),
      (E.chain.bRs i x : P2) ∈ frontier Model ↔ (x : P2) ∈ frontier T) ∧
    (∀ b (x : source),
      (E.chain.d0L b x : P2) ∈ frontier Model ↔ (x : P2).1 = 0 ∨ (x : P2).1 = 1) := by
  classical
  let f : P2 → Bool := fun x ↦ decide (x ∈ frontier T)
  let u : P2 → Bool := fun x ↦ decide (x.1 = 0 ∨ x.1 = 1)
  have hf : f ⁻¹' {true} = frontier T := by ext x; simp [f]
  have hu : u ⁻¹' {true} = {x | x.1 = 0 ∨ x.1 = 1} := by ext x; simp [u]
  have rP : source ∩ u ⁻¹' {true} = cMo := by
    ext x
    simp only [hu, source, cMo, mem_inter_iff, mem_prod, mem_ofPred_eq,
      mem_insert_iff, mem_singleton_iff, mem_Icc]
    constructor
    · tauto
    · rintro ⟨h | h, hx⟩ <;> constructor
      · exact ⟨by rw [h]; norm_num, hx⟩
      · exact Or.inl h
      · exact ⟨by rw [h]; norm_num, hx⟩
      · exact Or.inr h
  have hmark (j b : Bool) :
      range (fun t : I01 ↦ c j ((t : ℝ), adl b)) ∩ f ⁻¹' {true} =
        {c j (0, adl b), c j (1, adl b)} := by
    rw [hf, ← d0K]
    exact E.acAd j b
  have harm (a : ℝ) : arm a ∩ u ⁻¹' {true} = {(0, a), (1, a)} := by
    ext x
    simp only [hu, arm, mem_inter_iff, mem_prod, mem_singleton_iff, mem_ofPred_eq,
      mem_insert_iff, Prod.ext_iff]
    constructor
    · rintro ⟨⟨_, hx⟩, h | h⟩
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
    · rintro (⟨h, hx⟩ | ⟨h, hx⟩)
      · exact ⟨⟨by rw [h]; norm_num, hx⟩, Or.inl h⟩
      · exact ⟨⟨by rw [h]; norm_num, hx⟩, Or.inr h⟩
  have agN (j b : Bool) (t : I01) (a : ℝ) :
      f (c j ((t : ℝ), adl b)) = u ((t : ℝ), a) := by
    have hp : ((t : ℝ), adl b) ∈ source :=
      ⟨t.property, by cases b <;> norm_num [adl]⟩
    simp only [f, u, hcQ j _ hp]
  obtain ⟨g, cW, hA, hL, hM, hR, hC⟩ := E.chain.acAF f u {true}
    E.aP1.isCompact.isClosed E.gZu.isCompact.isClosed E.gZv.isCompact.isClosed
    (by rw [hf, E.aP1.aGR rfl, d0K])
    (by rw [hf, E.gZu.aGR rfl, d0K, d0K])
    (by rw [hf, E.gZv.aGR rfl, d0K])
    (by rw [rP]; exact mQT)
    (by simpa using hmark false (!E.s0)) (by simpa using hmark true E.s1)
    (by simpa using hmark false E.s0) (by simpa using hmark true (!E.s1))
    (harm 1) (harm (-1))
    (by rw [← d0K, ← d0K]
        exact hdis.symm.mono (image_mono (b7L _))
          (image_mono (b7L _)))
    (fun t ↦ agN false (!E.s0) t 1) (fun t ↦ agN true E.s1 t (-1))
    (fun t ↦ agN false E.s0 t (-1)) (fun t ↦ agN true (!E.s1) t 1)
  constructor
  · intro i x
    rw [cW]
    have hv : g (E.chain.bRs i x) = f x := by
      cases i
      · exact hA x
      · exact hM x
      · exact hC x
    simp only [mem_inter_iff, (E.chain.bRs i x).property, true_and,
      mem_preimage, mem_singleton_iff, hv]
    simp [f]
  · intro b x
    rw [cW]
    have hv : g (E.chain.d0L b x) = u x := by
      cases b
      · exact hL x
      · exact hR x
    simp only [mem_inter_iff, (E.chain.d0L b x).property, true_and,
      mem_preimage, mem_singleton_iff, hv]
    simp [u]
theorem rCI (N : cqc E.hole)
    (hcQ : ∀ j p, p ∈ source → (c j p ∈ frontier T ↔ p.1 = 0 ∨ p.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source)) :
    (∀ i (x : E.hole.aqs (.inl i)),
      depth 8 (N.copy (.inl i) x : P2) = -1 ↔ (x : P2) ∈ frontier T) ∧
    (∀ b (x : E.hole.aqs (.inr b)),
      depth 8 (N.copy (.inr b) x : P2) = -1 ↔ (x : P2).1 = 0 ∨ (x : P2).1 = 1) := by
  have h := E.acA4 hcQ hdis
  constructor
  · intro i x
    rw [N.outer, N.fyQ]
    exact h.1 i ⟨x, x.property.1⟩
  · intro b x
    rw [N.outer, N.fyQ]
    exact h.2 b x
end PoincareMT.aY.dO.bRr
end
section
open Set Geometry aDv wZ
namespace PoincareMT.aY.dO.cqc
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "Ann" => m9 8 1
local notation "Strip" => aef.source
local notation "Index" => (cXb ⊕ Bool)
open aef bVn
variable {SA SM SC D : Set P2} {pA pL pR pC : I01 → P2}
  {s : bBA SA SM SC pA pL pR pC}
  {H : bVn s D} (N : cqc H)
theorem acAC {X : Type*} {f : P2 → X} {τ : C3 → X}
    (hτ : InjOn τ iG)
    (cwX : (SA \ interior D) ∩ f ⁻¹' (τ '' iG) = range pA)
    (c5n : (SM \ interior D) ∩ f ⁻¹' (τ '' iG) = range pL ∪ range pR)
    (cMp : (SC \ interior D) ∩ f ⁻¹' (τ '' iG) = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t))
    (i : cXb) (b : Bool)
    (x : H.aqs (.inl i)) (y : Strip)
    (heq : f x = τ (alternate (1 / 4) b y)) :
    N.copy (.inl i) x = N.copy (.inr b) y := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have bjP := (gUb hτ hb.le false).2
  have a2j := (gUb hτ hb.le true).2
  have hsep := mRB hτ (by norm_num : (0 : ℝ) < 1 / 4) hb.le
  have hmL (y : Strip) : alternate (1 / 4) false y ∈ iG :=
    (b3q hb.le false).2 y.property
  have hmR (y : Strip) : alternate (1 / 4) true y ∈ iG :=
    (b3q hb.le true).2 y.property
  have hAc (t : I01) : f (pA t) = τ (alternate (1 / 4) false (cMm t)) := by
    simpa only [cMm, (b7W hb (t : ℝ)).2.2.2.2.2.2.2] using hA t
  have hLc (t : I01) : f (pL t) = τ (alternate (1 / 4) false (cMl t)) := by
    simpa only [cMl, (b7W hb (t : ℝ)).2.2.2.2.2.2.1] using hL t
  have hRc (t : I01) : f (pR t) = τ (alternate (1 / 4) true (cMl t)) := by
    simpa only [cMl, (b7W hb (t : ℝ)).2.2.2.2.1] using hR t
  have hCc (t : I01) : f (pC t) = τ (alternate (1 / 4) true (cMm t)) := by
    simpa only [cMm, (b7W hb (t : ℝ)).2.2.2.2.2.1] using hC t
  apply (N.rCr _ _ _ _).mpr
  cases i <;> cases b
  · obtain ⟨t, ⟨hx, hy⟩, _⟩ :=
      (kh6 cwX hmL bjP iRQ hAc x y).mp heq
    exact (s.iRK ⟨x, x.property.1⟩ y).mpr
      ⟨t, hx, congrArg Subtype.val hy⟩
  · exact (kh8
      (r' := fun y : Strip => alternate (1 / 4) false y)
        cwX hmR hAc hsep.symm x y heq).elim
  · obtain ⟨t, ⟨hx, hy⟩, _⟩ :=
      (kh7
        (r' := fun y : Strip => alternate (1 / 4) true y)
          c5n hmL bjP iRP hLc hRc hsep x y).mp heq
    exact ((s.f8T y ⟨x, x.property.1⟩).mpr
      ⟨t, congrArg Subtype.val hy, hx⟩).symm
  · obtain ⟨t, ⟨hx, hy⟩, _⟩ :=
      (kh7
        (r' := fun y : Strip => alternate (1 / 4) false y)
          (c5n.trans (union_comm _ _)) hmR a2j iRP
            hRc hLc hsep.symm x y).mp heq
    exact (s.f8U ⟨x, x.property.1⟩ y).mpr
      ⟨t, hx, congrArg Subtype.val hy⟩
  · exact (kh8
      (r' := fun y : Strip => alternate (1 / 4) true y) cMp hmL hCc hsep x y heq).elim
  · obtain ⟨t, ⟨hx, hy⟩, _⟩ :=
      (kh6 cMp hmR a2j iRQ hCc x y).mp heq
    exact ((s.iRL y ⟨x, x.property.1⟩).mpr
      ⟨t, congrArg Subtype.val hy, hx⟩).symm
theorem rCt {X : Type*} {f g : P2 → X} {τ : C3 → X}
    (aas : ∀ i (x : H.aqs i), g (N.copy i x) = bgv f τ i x)
    (hτ : InjOn τ iG)
    (cwX : (SA \ interior D) ∩ f ⁻¹' (τ '' iG) = range pA)
    (c5n : (SM \ interior D) ∩ f ⁻¹' (τ '' iG) = range pL ∪ range pR)
    (cMp : (SC \ interior D) ∩ f ⁻¹' (τ '' iG) = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t))
    (b : Bool) (y : Strip) {z : P2} (hz : z ∈ Ann) :
    g z = g (N.copy (.inr b) y) ↔ z = N.copy (.inr b) y := by
  constructor
  · intro h
    obtain ⟨i, x, hx⟩ := mem_iUnion.mp (N.gZw.symm.subset (mem_univ (⟨z, hz⟩ : Ann)))
    have hv : (N.copy i x : P2) = z := congrArg Subtype.val hx
    rw [← hv, aas i x, aas (.inr b) y] at h
    rw [← hv]
    cases i with
    | inl i =>
      exact congrArg Subtype.val
        (N.acAC hτ cwX c5n cMp hA hL hR hC i b x y h)
    | inr d =>
      by_cases hdb : d = b
      · subst d
        have hxy := (gUb hτ (show (1 / 4 : ℝ) ≤ 1 by norm_num) b).2 h
        exact congrArg (fun v : Strip => (N.copy (.inr b) v : P2)) hxy
      · have hsep := mRB hτ (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
        cases d <;> cases b
        · exact (hdb rfl).elim
        · exact (disjoint_left.mp hsep ⟨x, h⟩ ⟨y, rfl⟩).elim
        · exact (disjoint_left.mp hsep ⟨y, rfl⟩ ⟨x, h⟩).elim
        · exact (hdb rfl).elim
  · rintro rfl
    rfl
end PoincareMT.aY.dO.cqc
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.bRr
open aef bVn
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem aczW
    {X ι : Type*} [Qc X] {e : ι → Qa X V3}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {c : Bool → P2 → P2} {D T : Set P2} (E : bRr c D T)
    (hD : c8 P2 D (frontier D))
    (hdis : Disjoint (c false '' source) (c true '' source))
    {f : P2 → X} {τ : C3 → X} (hf : e5 e f (T \ interior D))
    (hτ : e5 e τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1)) :
    ∃ (N : cqc E.hole) (g : P2 → X),
      e5 e g Ann ∧
      (∀ i (x : E.hole.aqs i), g (N.copy i x) =
        bgv f (τ ∘ aBL E.s0 E.s1) i x) ∧
      g '' Ann = ⋃ i, bgv f (τ ∘ aBL E.s0 E.s1) i '' E.hole.aqs i := by
  have hLR : Disjoint (range E.ngi) (range E.ngj) := by
    change Disjoint (range (fun t : Icc (0 : ℝ) 1 ↦ c true ((t : ℝ), adl E.s1)))
      (range (fun t : Icc (0 : ℝ) 1 ↦ c false ((t : ℝ), adl E.s0)))
    rw [← d0K, ← d0K]
    exact hdis.symm.mono (image_mono (b7L E.s1))
      (image_mono (b7L E.s0))
  have hc := E.ksR h0 h1
  obtain ⟨u, hu, aas, himage⟩ := E.hole.acz4 e lV
    E.i2N hD (E.acz5 hD hf) (iOQ e hτ E.s0 E.s1)
    hLR (fun t ↦ (hc t).1) (fun t ↦ (hc t).2.1)
      (fun t ↦ (hc t).2.2.1) (fun t ↦ (hc t).2.2.2)
  obtain ⟨N⟩ := E.hole.acz6
  obtain ⟨g, hg, _, hcopy, bgY⟩ := N.acz7 e hu
  exact ⟨N, g, hg, fun i x ↦ (hcopy i x).trans (aas i x), bgY.trans himage⟩
end PoincareMT.aY.dO.bRr
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
private theorem rB3 {E : Set P2} (H : Sq ≃ₜ E)
    {c : P2 → P2} {u k : ℝ} (hk : k ∈ I)
    (kH : ∀ t : I, (H ⟨(k, t), hk, t.property⟩ : P2) = c (t, u)) (z : Sq) :
    (H z : P2) ∈ c '' arm u ↔ (z : P2).1 = k := by
  constructor
  · rintro ⟨w, hw, he⟩
    have he' : (H ⟨(k, w.1), hk, hw.1⟩ : P2) = H z := by
      rw [kH ⟨w.1, hw.1⟩]
      have hw' : (w.1, u) = w := Prod.ext rfl hw.2.symm
      exact (congrArg c hw').trans he
    exact (congrArg (fun t : Sq ↦ (t : P2).1) (H.injective (Subtype.ext he'))).symm
  · intro hz
    have he : z = ⟨(k, z.val.2), hk, z.property.2⟩ := Subtype.ext (Prod.ext hz rfl)
    rw [he, kH ⟨z.val.2, z.property.2⟩]
    exact ⟨(z.val.2, u), ⟨z.property.2, rfl⟩, rfl⟩
theorem acy3
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {S T : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (c : Bool → P2 → P2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source)
    (hcin : ∀ i, MapsTo (c i) source (T \ interior S))
    (o9 : ∀ i z, z ∈ source → (c i z ∈ frontier T ↔ z.1 = 0))
    (hinner : ∀ i z, z ∈ source → (c i z ∈ frontier S ↔ z.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source))
    {f : P2 → X} {τ : C3 → X}
    (hf : e5 e f (T \ interior S))
    (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : (T \ interior S) ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    {R : Set X} (mark : Bool → Set X)
    (hfR : MapsTo f (T \ interior S) R) (hτR : MapsTo τ iG R)
    (nf9 : ∀ x ∈ T \ interior S,
      f x ∈ frontier R ↔ x ∈ frontier T ∨ x ∈ frontier S)
    (a4U : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (e3Q : ∀ x ∈ T \ interior S, x ∈ frontier T → f x ∈ mark false)
    (nga : ∀ x ∈ T \ interior S, x ∈ frontier S → f x ∈ mark true)
    (ngb : ∀ z ∈ iG, z.2 = 0 → τ z ∈ mark false)
    (ngc : ∀ z ∈ iG, z.2 = 1 → τ z ∈ mark true) :
    ∃ (positive : Bool → Bool) (E : Fin 2 → Set P2) (H : ∀ j, Sq ≃ₜ E j)
      (p : Fin 2 → P2 → P2) (g : Fin 2 → P2 → X),
      let sign := fun (j : Fin 2) (i : Bool) ↦ if j = 0 then positive i else !(positive i)
      let τ' := fun j ↦ τ ∘ aBL (!(sign j false)) (!(sign j true))
      ∃ C : ∀ j, bjV ![f ∘ p j, τ' j ∘ bZc true] (g j),
      (∀ j, (H j).f8) ∧ (∀ j z, (H j z : P2) = p j z) ∧
      (∀ j, E j ⊆ T \ interior S) ∧ Disjoint (E 0) (E 1) ∧
      (c false '' source ∪ c true '' source) ∪ (E 0 ∪ E 1) = T \ interior S ∧
      (∀ j i, E j ∩ (c i '' source) = c i '' arm (adl (sign j i))) ∧
      (∀ j (t : I), (H j ⟨(0, t), by norm_num, t.property⟩ : P2) =
        c false (t, adl (sign j false))) ∧
      (∀ j (t : I), (H j ⟨(1, t), by norm_num, t.property⟩ : P2) =
        c true (t, adl (sign j true))) ∧
      (∀ j, e5 e (g j) (m9 8 1)) ∧
      (∀ j (z : Sq), (H j z : P2) ∈ frontier T ↔ (z : P2).2 = 0) ∧
      (∀ j (z : Sq), (H j z : P2) ∈ frontier S ↔ (z : P2).2 = 1) ∧
      (∀ j, MapsTo (g j) (m9 8 1) R) ∧
      (∀ j z, z ∈ m9 8 1 →
        (g j z ∈ frontier R ↔ depth 8 z = -1 ∨ depth 8 z = 1)) ∧
      (∀ j z, z ∈ m9 8 1 → depth 8 z = -1 → g j z ∈ mark false) ∧
      (∀ j z, z ∈ m9 8 1 → depth 8 z = 1 → g j z ∈ mark true) ∧
      ∀ j, {x : P2 | x ∈ m9 8 1 ∧
        ∃ y ∈ m9 8 1, y ≠ x ∧ g j y = g j x} =
        (fun z : Sq ↦ ((C j).chart 0 z : P2)) ''
          {u : Sq | ∃ v : Sq, v ≠ u ∧ f (H j v) = f (H j u)} := by
  classical
  obtain ⟨positive, E, H, hH, hES, hEdis, hcover, kS, hHl, hHr, hHo, hHi⟩ :=
    aczM hS hT hST c apZ hci hcin o9 hinner hdis
  let sign (j : Fin 2) (i : Bool) := if j = 0 then positive i else !(positive i)
  let τ' (j : Fin 2) := τ ∘ aBL (!(sign j false)) (!(sign j true))
  have hH' := hH
  choose p hp anH using hH'
  have hpS (j : Fin 2) : MapsTo (p j) Sq (T \ interior S) := by
    intro z hz
    rw [← anH j ⟨z, hz⟩]
    exact hES j (H j ⟨z, hz⟩).property
  have hd (j : Fin 2) : e5 e (f ∘ p j) Sq := by
    obtain ⟨K, hK, hKs, bG5⟩ := hp j
    simpa only [hKs] using hf.afH K hK
      ⟨K, hK, rfl, bG5⟩ (hKs.symm ▸ hpS j)
  have heqs (j : Fin 2) :
      (∀ t : I, (f ∘ p j) (0, t) = τ' j (strip 0 true (t, -1))) ∧
      (∀ t : I, (f ∘ p j) (1, t) = τ' j (strip 0 true (t, 1))) := by
    have aCa := iRH f (c false) (c true) τ h0 h1
      (!(sign j false)) (!(sign j true))
    constructor
    · intro t
      rw [Function.comp_apply, ← anH j ⟨(0, t), by norm_num, t.property⟩, hHl j t]
      simpa only [Bool.not_not, strip, bEe, height, Bool.true_eq, ↓reduceIte,
        abs_neg, abs_one, max_eq_left (show (0 : ℝ) ≤ 1 by norm_num)] using (aCa t).1
    · intro t
      rw [Function.comp_apply, ← anH j ⟨(1, t), by norm_num, t.property⟩, hHr j t]
      simpa only [Bool.not_not, strip, bEe, height, Bool.true_eq, ↓reduceIte,
        abs_one, max_eq_left (show (0 : ℝ) ≤ 1 by norm_num)] using (aCa t).2.2.2
  have hex (j : Fin 2) : ∃ g : P2 → X, e5 e g (m9 8 1) ∧
      Nonempty (bjV ![f ∘ p j, τ' j ∘ bZc true] g) :=
    aczm lV (hd j)
      (iOQ e hτ _ _) true (heqs j).1 (heqs j).2
  choose g hg hC using hex
  let C (j : Fin 2) := (hC j).some
  have kZ (j : Fin 2) : MapsTo (g j) (m9 8 1) R ∧
      (∀ z ∈ m9 8 1,
        g j z ∈ frontier R ↔ depth 8 z = -1 ∨ depth 8 z = 1) ∧
      (∀ z ∈ m9 8 1, depth 8 z = -1 → g j z ∈ mark false) ∧
      (∀ z ∈ m9 8 1, depth 8 z = 1 → g j z ∈ mark true) := by
    have hq (z : P2) (hz : z ∈ Sq) :
        aBL (!(sign j false)) (!(sign j true)) (bZc true z) ∈ iG :=
      (brR _ _ _).mpr (gZr true hz)
    apply (C j).aczv mark
    · intro k
      fin_cases k
      · exact hfR.comp (hpS j)
      · exact fun z hz ↦ hτR (hq z hz)
    · intro k z
      fin_cases k
      · change f (p j z) ∈ frontier R ↔ _
        rw [nf9 _ (hpS j z.property), ← anH j z, hHo j z, hHi j z]
      · change τ (aBL _ _ (bZc true z)) ∈ frontier R ↔ _
        rw [a4U _ (hq z z.property), eCg]
        rfl
    · intro k t
      fin_cases k
      · change f (p j (t, 0)) ∈ mark false
        rw [← anH j ⟨(t, 0), t.property, by norm_num⟩]
        exact e3Q _ (hES j (H j _).property) ((hHo j _).mpr rfl)
      · apply ngb _ (hq (t, 0) ⟨t.property, by norm_num⟩)
        rw [eCg]
        rfl
    · intro k t
      fin_cases k
      · change f (p j (t, 1)) ∈ mark true
        rw [← anH j ⟨(t, 1), t.property, by norm_num⟩]
        exact nga _ (hES j (H j _).property) ((hHi j _).mpr rfl)
      · apply ngc _ (hq (t, 1) ⟨t.property, by norm_num⟩)
        rw [eCg]
        rfl
  refine ⟨positive, E, H, p, g, C, hH, anH, hES, hEdis, hcover,
    kS, hHl, hHr, hg, hHo, hHi, fun j ↦ (kZ j).1,
    fun j ↦ (kZ j).2.1, fun j ↦ (kZ j).2.2.1,
    fun j ↦ (kZ j).2.2.2, ?_⟩
  intro j
  have hpre (z : Sq) : (f ∘ p j) z ∈ τ' j '' iG ↔
      (z : P2).1 = 0 ∨ (z : P2).1 = 1 := by
    rw [show τ' j '' iG = τ '' iG from iOR τ _ _]
    rw [Function.comp_apply, ← anH j z]
    have ana := e2x kL (hES j) (kS j false) (kS j true)
    have hzE := (H j z).property
    have hmem : f (H j z) ∈ τ '' iG ↔
        (H j z : P2) ∈ (c false '' arm (adl (sign j false))) ∪
          (c true '' arm (adl (sign j true))) := by
      constructor
      · intro hz
        exact ana.subset ⟨hzE, hz⟩
      · intro hz
        exact (ana.symm.subset hz).2
    rw [hmem, mem_union, rB3 (H j) (by norm_num) (hHl j),
      rB3 (H j) (by norm_num) (hHr j)]
  have hτ'i : InjOn (τ' j) iG := by
    intro x hx y hy hxy
    exact iRG _ _ (hτi
      ((brR _ _ x).mpr hx)
      ((brR _ _ y).mpr hy) hxy)
  have aczO := aczo true (C j) hτ'i hpre (heqs j).1 (heqs j).2
  simpa only [Function.comp_apply, ← anH j] using aczO
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
variable {U M ι : Type*} [Qd U] [Qf ℝ U]
  [Qc M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
structure bbC
    (step : Step s t) (j : P2 → t.Carrier) (R wS : Set M)
    (a b : Ann) (W : Set s.Carrier) (ε : ℝ) where
  window : a3z (step.projection ∘ step.inclusion)
  coordinates : V3 ≃L[ℝ] C3
  chart : Qa s.Carrier V3
  iT6 : j a ∈ window.left.source
  iT7 : j b ∈ window.right.source
  point : step.projection (step.inclusion (j a)) ∈ chart.source
  centered : chart (step.projection (step.inclusion (j a))) = 0
  bc4 : chart.source ⊆ W ∩ window.target
  dZf : ∀ k, (s.charts k).symm.trans chart ∈ jz V3
  iT8 : ∀ k,
    (t.charts k).symm.trans (window.left.trans chart) ∈ jz V3 ∧
    (t.charts k).symm.trans (window.right.trans chart) ∈ jz V3
  ksG : ∀ y ∈ chart.source,
    y ∈ s.projection ⁻¹' R ↔ 0 ≤ (coordinates (chart y)).1.1
  nf3 : ∀ y ∈ chart.source,
    y ∈ frontier (s.projection ⁻¹' R) ↔ (coordinates (chart y)).1.1 = 0
  acxZ : ∀ y ∈ chart.source,
    s.projection y ∈ wS ↔ (coordinates (chart y)).1.1 = 0
  ges : ∀ y ∈ chart.source,
    y ∈ (step.projection ∘ step.inclusion) '' (j '' Ann ∩ window.left.source) ↔
      0 ≤ (coordinates (chart y)).1.1 ∧ (coordinates (chart y)).2 = 0
  support : SimplicialComplex ℝ V3
  source : SimplicialComplex ℝ V3
  boundary : SimplicialComplex ℝ V3
  fixed : SimplicialComplex ℝ V3
  cw8 : SimplicialComplex ℝ V3
  arP : SimplicialComplex ℝ V3
  dvG : SimplicialComplex ℝ V3
  dvH : SimplicialComplex ℝ V3
  line : SimplicialComplex ℝ V3
  parameter : V3 → P2
  radius : ℝ
  radius_pos : 0 < radius
  duA : support.faces.Finite
  fv0 : Convex ℝ support.space
  aTZ : support.space ⊆ chart.target
  cWd : (0 : V3) ∈ interior support.space
  eDz : closedBall (0 : V3) radius ⊆ interior support.space
  a9B : source.faces.Finite
  ayU : source.space = (window.right.trans chart) ''
    (j '' Ann ∩ (window.right.trans chart).source) ∩ support.space
  a3y : (0 : V3) ∈ source.space
  khm : boundary.faces.Finite
  ksH : boundary.space = source.space ∩ {z | (coordinates z).1.1 = 0}
  bh4 : boundary.space = (window.right.trans chart) ''
    (j '' Rim ∩ (window.right.trans chart).source) ∩ support.space
  iT9 : fixed.faces.Finite
  bU8 : fixed.space = source.space \ ball (0 : V3) radius
  f9Q : fF parameter source.space
  c49 : InjOn parameter source.space
  i2L : MapsTo parameter source.space Ann
  fuN : ∀ z ∈ source.space,
    j (parameter z) ∈ (window.right.trans chart).source ∧
      (window.right.trans chart) (j (parameter z)) = z
  f8j : ∀ z ∈ Ann, j z ∈ (window.right.trans chart).source →
    (window.right.trans chart) (j z) ∈ support.space →
      parameter ((window.right.trans chart) (j z)) = z
  fuO : ∀ z ∈ source.space, z ∈ boundary.space ↔ parameter z ∈ Rim
  fv3 : ∀ z ∈ source.space, z ∈ interior support.space →
    parameter z ∈ interior Ann → parameter z ∈ interior (parameter '' source.space)
  ci7 : cw8.faces.Finite
  subdivision : cw8.aqi support
  bQ7 : arP ≤ cw8
  bKl : arP.space = source.space
  bYV : arP.n9 parameter
  bwS : dvG ≤ arP
  i0n : dvG.space = boundary.space
  cw5 : dvH ≤ dvG
  nf4 : dvH.space = boundary.space ∩ (fixed.space ∪ frontier support.space)
  eDy : ∀ face ∈ dvG.faces,
    (∀ v ∈ face, v ∈ dvH.vertices) → face ∈ dvH.faces
  acx0 : line.faces.Finite
  acx1 : line.space = support.space ∩
    {z | (coordinates z).1.1 = 0 ∧ (coordinates z).2 = 0}
  motion : aCl support.space fixed.space ε
  bQ6 : cw8.n9 (motion.map 1)
  height : ∀ u z, (coordinates (motion.map u z)).1.1 = (coordinates z).1.1
  signs : ∀ v ∈ cw8.vertices, (coordinates v).2 ≠ 0 → ∀ u,
    (0 < (coordinates (motion.map u v)).2 ↔ 0 < (coordinates v).2) ∧
      ((coordinates (motion.map u v)).2 < 0 ↔ (coordinates v).2 < 0)
  gVe : ∀ v ∈ dvG.vertices,
    (coordinates (motion.map 1 v)).2 = 0 ↔
      v ∈ dvH.vertices ∧ (coordinates v).2 = 0
  ehi : ∀ face ∈ dvG.faces,
    (∀ v ∈ face, (coordinates (motion.map 1 v)).2 = 0) ↔
      face ∈ dvH.faces ∧ ∀ v ∈ face, (coordinates v).2 = 0
  nf5 : ∀ face ∈ arP.faces,
    (∀ v ∈ face, (coordinates (motion.map 1 v)).2 = 0) →
      ∀ v ∈ face, (coordinates v).2 = 0
  position : ∀ face ∈ dvG.faces, face ∉ dvH.faces →
    ∀ other ∈ line.faces,
      affineSpan ℝ (motion.map 1 '' (face : Set V3) ∪ (other : Set V3)) =
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
            coordinates.toContinuousLinearMap)).ker.toAffineSubspace ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (motion.map 1 '' (face : Set V3))))
          (convexHull ℝ (other : Set V3))
  ambient : I → t.Carrier ≃ₜ t.Carrier
  continuous : Qg (fun z : I × t.Carrier => ambient z.1 z.2)
  bp3 : Qg (fun z : I × t.Carrier => (ambient z.1).symm z.2)
  zero : ∀ x, ambient 0 x = x
  formula : ∀ u, EqOn (ambient u)
    ((window.right.trans chart).symm ∘ motion.map u ∘ (window.right.trans chart))
    (window.right.trans chart).source
  outside : ∀ u, EqOn (ambient u) id ((window.right.trans chart).symm '' support.space)ᶜ
  eio : ∀ u, EqOn (ambient u) id ((window.right.trans chart).symm '' fixed.space)
  dhn : ∀ u, EqOn (ambient u) id window.left.source
  region : ∀ u, (ambient u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  frontier : ∀ u, (ambient u) ⁻¹' frontier (t.projection ⁻¹' R) = frontier (t.projection ⁻¹' R)
  mark : ∀ u, (ambient u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS
  fvX : ∀ u k l, (t.charts k).symm.trans
    ((ambient u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3
  bbs : ∀ u k l, (t.charts k).symm.trans
    ((ambient u).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qc X] {aqs a3C : Set E}
  {e : ι → Qa X V3} {f : E → X} {R : Set X}
theorem aH5.mZB
    [T2Space X] (M : aH5 e f aqs a3C R)
    (hf : e5 e f aqs) (i : M.Index) (hi : M.mate i ≠ i) :
    ∃ (P Q : SimplicialComplex ℝ E) (U V : Set aqs) (O : Set X),
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space ⊆ aqs ∧ Q.space ⊆ aqs ∧
      Disjoint P.space Q.space ∧ IsOpen U ∧ IsOpen V ∧
      (Subtype.val : aqs → E) ⁻¹' M.pieces i ⊆ U ∧
      (Subtype.val : aqs → E) ⁻¹' M.pieces (M.mate i) ⊆ V ∧
      Subtype.val '' U ⊆ P.space ∧ Subtype.val '' V ⊆ Q.space ∧
      M.pieces i ⊆ P.space ∧ M.pieces (M.mate i) ⊆ Q.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ IsEmbedding (fun x : Q.space ↦ f x) ∧
      e5 e f P.space ∧ e5 e f Q.space ∧
      IsOpen O ∧ f '' M.pieces i ⊆ O ∧
      (∀ x ∈ aqs, f x ∈ O → x ∈ P.space ∪ Q.space) ∧
      O ∩ (f '' P.space ∩ f '' Q.space) = f '' M.pieces i := by
  classical
  have : Finite M.Index := M.dsM
  have him : M.mate (M.mate i) ≠ M.mate i := by
    rw [M.eDs i]
    exact hi.symm
  obtain ⟨P, Q, U, V, O₀, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hPi, hQi, bpB, akn, hO₀, mZC, kL⟩ :=
    M.mZD hf (M.compact i) (M.compact (M.mate i))
      (M.aDw i) (M.aDw (M.mate i))
      (M.disjoint hi.symm) (M.ehY i hi)
      (M.ehY (M.mate i) him) (M.cES i)
  have hiP : M.pieces i ⊆ P.space := by
    intro x hx
    exact hUP ⟨⟨x, (M.aDw i hx).1⟩, hiU hx, rfl⟩
  have hmQ : M.pieces (M.mate i) ⊆ Q.space := by
    intro x hx
    exact hVQ ⟨⟨x, (M.aDw (M.mate i) hx).1⟩, hmV hx, rfl⟩
  let C : Set E := ⋃ j : {j : M.Index // j ≠ i ∧ j ≠ M.mate i}, M.pieces j.val
  have hCc : Qh C := isCompact_iUnion (fun j ↦ M.compact j.val)
  have hCD : C ⊆ aqs := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (M.aDw j.val hj).1
  have mZE : IsClosed (f '' C) :=
    (hCc.image_of_continuousOn (hf.continuousOn.mono hCD)).isClosed
  let O := O₀ \ (f '' C)
  have hTO : f '' M.pieces i ⊆ O := by
    intro y hy
    refine ⟨mZC hy, ?_⟩
    rintro ⟨x, hx, hxy⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hxT : f x ∈ f '' M.pieces i := hxy.symm ▸ hy
    rcases (M.cES i x (M.aDw j.val hj).1).mp hxT with ha | hb
    · exact disjoint_left.mp (M.disjoint j.property.1) hj ha
    · exact disjoint_left.mp (M.disjoint j.property.2) hj hb
  refine ⟨P, Q, U, V, O, hP, hQ, hPD, hQD, hPQ, hU, hV, hiU, hmV, hUP, hVQ,
    hiP, hmQ, hPi, hQi, bpB, akn, hO₀.sdiff mZE, hTO,
    fun x hx hfx ↦ kL x hx hfx.1, ?_⟩
  apply Set.Subset.antisymm
  · rintro y ⟨hyO, ⟨x, hxP, hxy⟩, z, hzQ, hzy⟩
    have hxz : x ≠ z := by
      rintro rfl
      exact disjoint_left.mp hPQ hxP hzQ
    have hxG : x ∈ aac f aqs := ⟨hPD hxP, z, hQD hzQ, hxy.trans hzy.symm, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (M.gZp.symm ▸ hxG)
    by_cases hji : j = i
    · exact ⟨x, hji ▸ hj, hxy⟩
    by_cases hjm : j = M.mate i
    · rw [← M.gU1 i]
      exact ⟨x, hjm ▸ hj, hxy⟩
    · exact (hyO.2 ⟨x, mem_iUnion.mpr ⟨⟨j, hji, hjm⟩, hj⟩, hxy⟩).elim
  · intro y hy
    refine ⟨hTO hy, image_mono hiP hy, ?_⟩
    exact image_mono hmQ (M.gU1 i ▸ hy)
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Q₀" => Set.ofPred (fun x : P2 => depth 8 x = -1)
local notation "Q₁" => Set.ofPred (fun x : P2 => depth 8 x = 1)
local notation "Rim" => Q₀ ∪ Q₁
open Classical in
theorem acpJ
    {X : Type*} {f g : P2 → X}
    (C : aIt Ann Ann f g Rim)
    (D : aIt Ann Ann g f Rim)
    (apy : ∀ x ∈ Ann, ∀ y ∈ Ann, f x = g y → (x ∈ Rim ↔ y ∈ Rim))
    (a b : P2)
    (i2y : (Ann ∩ g ⁻¹' (f '' Ann)) ∩ Q₀ = {a})
    (i2z : (Ann ∩ f ⁻¹' (g '' Ann)) ∩ Q₀ = {b})
    (agL : ∃ i, Disjoint (C.pieces i) Rim) :
    ∃ i j, ∃ (n m : ℕ) (P : Polygon P2 (n + 3)) (Q : Polygon P2 (m + 3)),
      Function.Injective P ∧ P.vH ∧
      Function.Injective Q ∧ Q.vH ∧
      P.boundary ℝ = C.pieces i ∧ Q.boundary ℝ = D.pieces j ∧
      c8 P2 (closure P.inside) (P.boundary ℝ) ∧
      c8 P2 (closure Q.inside) (Q.boundary ℝ) ∧
      closure P.inside ⊆ {x : P2 | -1 < depth 8 x ∧ depth 8 x < 1} ∧
      closure Q.inside ⊆ {x : P2 | -1 < depth 8 x ∧ depth 8 x < 1} ∧
      g '' P.boundary ℝ = f '' Q.boundary ℝ ∧
      closure P.inside ∩ (Ann ∩ g ⁻¹' (f '' Ann)) = P.boundary ℝ ∧
      Disjoint P.inside (Ann ∩ g ⁻¹' (f '' Ann)) := by
  classical
  let := C.dtC
  let := D.dtC
  have aBf (i) : C.pieces i ⊆ Ann := fun x hx =>
    (C.bcY.subset (C.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩))).1
  have aBz (i) : D.pieces i ⊆ Ann := fun x hx =>
    (D.bcY.subset (D.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩))).1
  have btb : (⋃ i, C.pieces i) = Ann ∩ g ⁻¹' (f '' Ann) :=
    C.cover.symm.trans C.bcY
  have cft : (⋃ i, D.pieces i) = Ann ∩ f ⁻¹' (g '' Ann) :=
    D.cover.symm.trans D.bcY
  obtain ⟨i,n,P,hPi,hP,hPb,csv,c4A,c30,bWL⟩ :=
    acpB C.pieces C.disjoint
      (fun i x hx => arO.mp (aBf i hx)) C.models a
      (btb ▸ i2y) agL
  have hclosed : Disjoint (C.pieces i) Rim := by
    apply disjoint_left.mpr
    intro x hx hxr
    have hin := c4A (csv.1 (hPb.symm.subset hx))
    rcases hxr with h | h <;> change depth 8 x = _ at h <;> linarith [hin.1,hin.2]
  obtain ⟨c,hc⟩ := C.gR5 D
  let j := c.symm i
  have aar : f '' D.pieces j = g '' P.boundary ℝ := by
    rw [hc,hPb]
    simp only [j,c.apply_symm_apply]
  have cEd : Disjoint (D.pieces j) Rim := by
    apply disjoint_left.mpr
    intro x hx hxr
    obtain ⟨y,hy,hyx⟩ := aar.subset ⟨x,hx,rfl⟩
    have hyC := hPb.subset hy
    exact disjoint_left.mp hclosed hyC
      ((apy x (aBz j hx) y (aBf i hyC) hyx.symm).mp hxr)
  have mKF : ∃ (m : ℕ) (Q : Polygon P2 (m + 3)),
      Function.Injective Q ∧ Q.vH ∧ Q.boundary ℝ = D.pieces j := by
    rcases D.models j with hj | ⟨m,Q,hQi,hQ,hQb,_⟩
    · obtain ⟨u,v,_,huv⟩ := hj.brT
      have hu := huv.symm.subset (show u ∈ ({u,v} : Set P2) from Or.inl rfl)
      exact (disjoint_left.mp cEd hu.1 hu.2).elim
    · exact ⟨m,Q,hQi,hQ,hQb⟩
  obtain ⟨m,Q,hQi,hQ,hQb⟩ := mKF
  have f2M (x : P2) (hx : x ∈ Q.boundary ℝ) :
      -1 < depth 8 x ∧ depth 8 x < 1 := by
    have hxj := hQb.subset hx
    have hbounds := arO.mp (aBz j hxj)
    exact ⟨lt_of_le_of_ne hbounds.1 (fun hh =>
      disjoint_left.mp cEd hxj (Or.inl hh.symm)),
      lt_of_le_of_ne hbounds.2 (fun hh => disjoint_left.mp cEd hxj (Or.inr hh))⟩
  have bQP : Disjoint Q₀ Q₁ := disjoint_left.mpr fun x hx hy => by
    change depth 8 x = -1 at hx
    change depth 8 x = 1 at hy
    linarith
  obtain ⟨s,z,hb,hz,_,hs,_,_,_,_,_⟩ :=
    neJ D.pieces Q₀ Q₁ b bQP
      D.disjoint (cft ▸ i2z) D.models
  have hsQ : Disjoint (D.pieces s) (Q.boundary ℝ) := by
    rw [hQb]
    apply D.disjoint
    intro hsj
    exact disjoint_left.mp cEd (hsj ▸ hs.1 (Or.inl rfl)) (Or.inl hb)
  obtain ⟨bt4,ccC⟩ := rzD Q hQ hQi f2M
    hs.isConnected.2 hsQ ⟨b,hs.1 (Or.inl rfl),hb⟩ ⟨z,hs.1 (Or.inr rfl),hz⟩
  refine ⟨i,j,n,m,P,Q,hPi,hP,hQi,hQ,hPb,hQb,csv,bt4,c4A,ccC,?_,
    btb ▸ c30,btb ▸ bWL⟩
  rw [hQb]
  exact aar.symm
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
theorem aGT.acuw
    {E V X ι : Type*}
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qd V] [Qf ℝ V]
    [Qc X] {e : ι → Qa X V}
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K) {S : Set X}
    (H : K.space ≃ₜ S) (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qb p × Qb p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z)) :
    ∃ u : P2 → X,
      e5 e u (Icc (-p / 4) (p / 4) ×ˢ Icc (-p / 4) (p / 4)) ∧
      InjOn u (Icc (-p / 4) (p / 4) ×ˢ Icc (-p / 4) (p / 4)) ∧
      MapsTo u (Icc (-p / 4) (p / 4) ×ˢ Icc (-p / 4) (p / 4)) S ∧
      u 0 = (h (((p / 2 : ℝ) : Qb p), ((p / 2 : ℝ) : Qb p)) : X) ∧
      (∀ z ∈ Icc (-p / 4) (p / 4) ×ˢ Icc (-p / 4) (p / 4),
        u z = (h (AddCircle.b75 p z) : X)) ∧
      (∀ z ∈ Icc (-p / 4) (p / 4) ×ˢ Icc (-p / 4) (p / 4),
        u z ∈ range (fun t : Qb p => (h (t, ((p / 2 : ℝ) : Qb p)) : X)) ↔ z.2 = 0) ∧
      ∀ z ∈ Icc (-p / 4) (p / 4) ×ˢ Icc (-p / 4) (p / 4),
        u z ∈ range (fun t : Qb p => (h (((p / 2 : ℝ) : Qb p), t) : X)) ↔ z.1 = 0 := by
  have hp : 0 < p := Fact.out
  obtain ⟨m, hm, dIB⟩ := M.d0s
  obtain ⟨J, hJ, hJs, hJm⟩ := hm
  have hmap : MapsTo m J.space K.space := by
    intro z hz
    have bZG := hJs.subset hz
    rw [dIB (⟨z.1, bZG.1⟩, ⟨z.2, bZG.2⟩)]
    exact (M.map _).property
  have hFm : e5 e (F ∘ m) (aMN p) :=
    hJs ▸ hF.afH J hJ ⟨J, hJ, rfl, hJm⟩ hmap
  let shift := ContinuousAffineEquiv.constVAdd ℝ P2 (p / 2, p / 2)
  let A := Icc (-p / 4) (p / 4) ×ˢ Icc (-p / 4) (p / 4)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨D, hD, hDs, _⟩, _⟩, _⟩ :=
    (aa2 (show -p / 4 < p / 4 by linarith)).prod
      (aa2 (show -p / 4 < p / 4 by linarith))
  have hshift : MapsTo shift A (aMN p) := by
    intro z hz
    change (0 ≤ p / 2 + z.1 ∧ p / 2 + z.1 ≤ p) ∧
      (0 ≤ p / 2 + z.2 ∧ p / 2 + z.2 ≤ p)
    constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  let u := F ∘ m ∘ shift
  have hu : e5 e u A := by
    dsimp only [A]
    rw [← hDs]
    exact hFm.afH D hD
      ((D.wY shift.toContinuousAffineMap).afb hD)
      (fun _ hz => hshift (hDs.subset hz))
  have huv (z : P2) (hz : z ∈ A) : u z = (h (AddCircle.b75 p z) : X) := by
    have hzs := hshift hz
    let w : Square p := (⟨p / 2 + z.1, hzs.1⟩, ⟨p / 2 + z.2, hzs.2⟩)
    change F (m (p / 2 + z.1, p / 2 + z.2)) = _
    rw [dIB w, aos, ← hvalue w]
    rfl
  have hsource (z : P2) (hz : z ∈ A) : z ∈ (AddCircle.b75 p).source := by
    rw [AddCircle.fxQ, mem_ofPred_eq, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hzero : (0 : P2) ∈ A := by
    change (-p / 4 ≤ 0 ∧ 0 ≤ p / 4) ∧ (-p / 4 ≤ 0 ∧ 0 ≤ p / 4)
    constructor <;> constructor <;> linarith
  have hcoef {t : ℝ} (ht : t ∈ Icc (-p / 4) (p / 4)) :
      (((p / 2 + t : ℝ) : Qb p) = ((p / 2 : ℝ) : Qb p)) ↔ t = 0 := by
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (show p / 2 + t ∈ Ico 0 (0 + p) by constructor <;> linarith [ht.1, ht.2])
      (show p / 2 ∈ Ico 0 (0 + p) by constructor <;> linarith)]
    constructor <;> intro ht' <;> linarith
  refine ⟨u, hu, ?_, ?_, ?_, huv, ?_, ?_⟩
  · intro z hz w hw heq
    rw [huv z hz, huv w hw] at heq
    exact (AddCircle.b75 p).injOn (hsource z hz) (hsource w hw)
      (h.injective (Subtype.ext heq))
  · intro z hz
    rw [huv z hz]
    exact (h _).property
  · simpa only [AddCircle.gXi, Prod.fst_zero, Prod.snd_zero, add_zero]
      using huv 0 hzero
  · intro z hz
    rw [huv z hz, AddCircle.gXi]
    constructor
    · rintro ⟨t, ht⟩
      exact (hcoef hz.2).mp (congrArg Prod.snd (h.injective (Subtype.ext ht))).symm
    · intro ht
      refine ⟨((p / 2 + z.1 : ℝ) : Qb p), ?_⟩
      rw [ht, add_zero]
  · intro z hz
    rw [huv z hz, AddCircle.gXi]
    constructor
    · rintro ⟨t, ht⟩
      exact (hcoef hz.1).mp (congrArg Prod.fst (h.injective (Subtype.ext ht))).symm
    · intro ht
      refine ⟨((p / 2 + z.2 : ℝ) : Qb p), ?_⟩
      rw [ht, add_zero]
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
open aqa
local notation "V3" => (Fin 3 → ℝ)
theorem j3.rw6
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X}
    (he : j3 e R) (hR : Qh R) (hS : S ⊆ frontier R) (x : S)
    (xO : _root_.connectedComponentIn (frontier R) (x : X) = S)
    {p : ℝ} [Fact (0 < p)] (h : (Qb p × Qb p) ≃ₜ S)
    (v : ℝ × ℝ → X) (hv : e5 e v (aMN p))
    (bvh : ∀ z : Square p, v (z.1, z.2) = (h (projection p z) : X)) :
    IsClopen ((Subtype.val : frontier R → X) ⁻¹' S) ∧
    ∃ (s : Finset R) (phi : X → (s → ℝ × V3))
      (J : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X)
      (H : J.space ≃ₜ S) (M : aGT p J),
      Qg phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      J.faces.Finite ∧ e5 e g J.space ∧
      (∀ z : J.space, g z = (H z : X)) ∧
      (∀ z ∈ J.space, phi (g z) = z) ∧
      (∀ z : Square p, h (projection p z) = H (M.map z)) ∧
      fF (phi ∘ v) (aMN p) := by
  have hp : 0 < p := Fact.out
  obtain ⟨s, phi, J, g, H, jw, aDI, hJ, _, _, _, _, hg, clF, yQ⟩ :=
    he.acus hR hS x xO
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ :=
    (aa2 hp).prod (aa2 hp)
  have hvL : e5 e v L.space := by
    rw [hLs]
    exact hv
  have hu : fF (phi ∘ v) (aMN p) := by
    change fF (phi ∘ v) (Icc 0 p ×ˢ Icc 0 p)
    exact hLs ▸ hvL.aQN L hL aDI
  let k := h.trans H.symm
  have dZw (z : Square p) : (phi ∘ v) (z.1, z.2) = (k (projection p z) : s → ℝ × V3) := by
    change phi (v (z.1, z.2)) = (H.symm (h (projection p z)) : s → ℝ × V3)
    rw [bvh]
    have ksq := clF (H.symm (h (projection p z)))
    rw [H.apply_symm_apply] at ksq
    rw [← ksq]
    exact yQ _ (H.symm (h (projection p z))).property
  let M := aGT.acuv (p := p) k (phi ∘ v) hu dZw
  refine ⟨he.nbT hR (hS x.property) xO,
    s, phi, J, g, H, M, jw, aDI, hJ, hg, clF, yQ, ?_, hu⟩
  intro z
  change h (projection p z) = H (H.symm (h (projection p z)))
  exact (H.apply_symm_apply _).symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "E" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aes.acti
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S T : Set X} {y : X} {b : Bool}
    (C : aes e S T y b)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {r c : ℝ} (H : E ≃ₜ E)
    (apQ : H.toOpenPartialHomeomorph ∈ jz E)
    (hval : ∀ p, H p = (p.1, p.2 + c * bh9.bnL r p))
    (d0H : EqOn H id (closedBall (0 : E) r)ᶜ)
    (hball : closedBall (0 : E) r ⊆ (C.chart.trans C.coordinates).target) :
    ∃ F : X ≃ₜ X,
      EqOn F ((C.chart.trans C.coordinates).trans
        (H.toOpenPartialHomeomorph.trans (C.chart.trans C.coordinates).symm))
        (C.chart.trans C.coordinates).source ∧
      EqOn F id ((C.chart.trans C.coordinates).symm '' closedBall (0 : E) r)ᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      F ⁻¹' T = T ∧
      (∀ z ∈ (C.chart.trans C.coordinates).target,
        (C.chart.trans C.coordinates).symm z ∈ F '' S ↔
          (bh9.d0I r c z).2 = 0 ∧
            (b = true → 0 ≤ z.1.2)) ∧
      ∀ (R : Set X) (A : Set (ℝ × ℝ)),
        (∀ z ∈ C.coordinates.source,
          C.chart.symm z ∈ R ↔ (C.coordinates z).1 ∈ A) → F ⁻¹' R = R := by
  let Q := (C.chart.trans C.coordinates).symm
  have fO (p : E) : (H p).1 = p.1 := by rw [hval]
  obtain ⟨F, hFQ, bQx⟩ :=
    Q.efT H (isCompact_closedBall _ _) hball d0H
  have yI (i j : ι) : (e i).symm.trans
      (F.toOpenPartialHomeomorph.trans (e j)) ∈ jz V3 := by
    apply bh9.rAo Q (e i).symm (e j).symm H F
      (isCompact_closedBall _ _) hball d0H hFQ bQx apQ
    · have h := ((aTW V3 _).mp (C.compatible i)).1
      simpa only [Q, OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_source, preimage_inter, preimage_comp, inter_assoc,
        Function.comp_assoc] using C.bwO.comp h
    · have h := ((aTW V3 _).mp
        ((jz V3).symm (C.compatible j))).1
      simpa only [Q, OpenPartialHomeomorph.symm_symm,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        preimage_inter, preimage_comp, inter_assoc, Function.comp_assoc] using h.comp C.bQR
    · exact he i j
  have bs7 (R : Set X) (A : Set (ℝ × ℝ))
      (hR : ∀ z ∈ C.coordinates.source,
        C.chart.symm z ∈ R ↔ (C.coordinates z).1 ∈ A) : F ⁻¹' R = R := by
    apply Q.iUD H F hball d0H hFQ bQx
      (B := {p : E | p.1 ∈ A})
    · intro p hp
      have hpc : p ∈ C.coordinates.target := hp.1
      change C.chart.symm (C.coordinates.symm p) ∈ R ↔ p.1 ∈ A
      simpa only [C.coordinates.right_inv hpc] using
        hR _ (C.coordinates.map_target hpc)
    · intro p
      change (H p).1 ∈ A ↔ p.1 ∈ A
      rw [fO]
  refine ⟨F, hFQ, bQx, yI, ?_, ?_, ?_, bs7⟩
  · intro i j
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using
      (jz V3).symm (yI j i)
  · exact bs7 T {p : ℝ × ℝ | p.1 = 0 ∧ (b = true → 0 ≤ p.2)} C.bpz
  · let P : Set E := {p | p.2 = 0 ∧ (b = true → 0 ≤ p.1.2)}
    have oq : ∀ p ∈ Q.source, Q p ∈ S ↔ p ∈ P := by
      intro p hp
      have hpc : p ∈ C.coordinates.target := hp.1
      change C.chart.symm (C.coordinates.symm p) ∈ S ↔
        p.2 = 0 ∧ (b = true → 0 ≤ p.1.2)
      simpa only [C.coordinates.right_inv hpc] using
        C.bnu _ (C.coordinates.map_target hpc)
    intro z hz
    rw [bh9.actj Q H F hball d0H hFQ oq z hz]
    rw [← bh9.nfm hval]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw.1, rfl⟩, by simpa only [fO] using hw.2⟩
    · rintro ⟨⟨w, hw, rfl⟩, as2⟩
      exact ⟨w, ⟨hw, by simpa only [fO] using as2⟩, rfl⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acth
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S T R U : Set X}
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (V : Finset X) (hU : IsOpen U) (hVU : (V : Set X) ⊆ U)
    (abp : ∀ p ∈ V, p ∈ S →
      ∃ (b : Bool) (C : aes e S T p b) (A : Set (ℝ × ℝ)),
        ∀ z ∈ C.coordinates.source,
          C.chart.symm z ∈ R ↔ (C.coordinates z).1 ∈ A) :
    ∃ (F : X ≃ₜ X) (K : Set X),
      Qh K ∧ K ⊆ U ∧ EqOn F id Kᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      F ⁻¹' T = T ∧ F ⁻¹' R = R ∧ Disjoint (F '' S) (V : Set X) := by
  classical
  have hid : ∀ i j, (e i).symm.trans
      ((Homeomorph.refl X).toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 := by
    intro i j
    change (e i).symm.trans ((OpenPartialHomeomorph.refl X).trans (e j)) ∈ _
    simpa only [OpenPartialHomeomorph.refl_trans] using he i j
  induction V using Finset.induction_on generalizing U with
  | empty =>
    exact ⟨Homeomorph.refl X, ∅, isCompact_empty, empty_subset _,
      fun _ _ => rfl, hid, hid, rfl, rfl, by simp⟩
  | @insert p V hpV ih =>
    let W := U ∩ ({p} : Set X)ᶜ
    have hW : IsOpen W := hU.inter isClosed_singleton.isOpen_compl
    have hVW : (V : Set X) ⊆ W := by
      intro x hx
      refine ⟨hVU (Finset.mem_insert_of_mem hx), ?_⟩
      intro hxp
      exact hpV ((mem_singleton_iff.mp hxp) ▸ hx)
    obtain ⟨F, K, hK, hKW, bQx, akw, auc, hFT, hFR, hFV⟩ :=
      ih hW hVW (fun x hx => abp x (Finset.mem_insert_of_mem hx))
    have hpK : p ∉ K := fun hx => (hKW hx).2 (mem_singleton p)
    have hFp : F p = p := bQx hpK
    by_cases hpS : p ∈ F '' S
    · have dBK : p ∈ S := by
        obtain ⟨x, hx, hxp⟩ := hpS
        exact F.injective (hxp.trans hFp.symm) ▸ hx
      obtain ⟨b, C, A, hA⟩ := abp p (Finset.mem_insert_self _ _) dBK
      let D := C.kr8 F hK.isClosed.isOpen_compl hpK bQx
      have hDA : ∀ z ∈ D.coordinates.source,
          D.chart.symm z ∈ R ↔ (D.coordinates z).1 ∈ A := by
        intro z hz
        exact hA z hz.1
      let O := U ∩ (V : Set X)ᶜ
      have hO : IsOpen O := hU.inter V.finite_toSet.isClosed.isOpen_compl
      have hpO : p ∈ O := ⟨hVU (Finset.mem_insert_self _ _), hpV⟩
      obtain ⟨G, L, hL, hLO, dfn, anu, apS, hGT, hpG, actm⟩ :=
        D.actn he hO hpO
      have hGR := actm R A hDA
      have atp (x : X) (hx : x ∈ (V : Set X)) : G x = x :=
        dfn (fun h => (hLO h).2 hx)
      refine ⟨F.trans G, K ∪ L, hK.union hL,
        union_subset (hKW.trans inter_subset_left) (hLO.trans inter_subset_left), ?_,
        b3b e hcover F G akw anu,
        b3b e hcover G.symm F.symm apS auc, ?_, ?_, ?_⟩
      · intro x hx
        change G (F x) = x
        rw [bQx (fun h => hx (Or.inl h))]
        exact dfn (fun h => hx (Or.inr h))
      · change F ⁻¹' (G ⁻¹' T) = T
        rw [hGT, hFT]
      · change F ⁻¹' (G ⁻¹' R) = R
        rw [hGR, hFR]
      · apply disjoint_left.mpr
        intro x hx hxV
        rcases Finset.mem_insert.mp hxV with hxp | hxV
        · apply hpG
          obtain ⟨y, hy, hyx⟩ := hx
          exact ⟨F y, ⟨y, hy, rfl⟩, hyx.trans hxp⟩
        · obtain ⟨y, hy, hyx⟩ := hx
          have hFy : F y = x := G.injective (hyx.trans (atp x hxV).symm)
          exact disjoint_left.mp hFV ⟨y, hy, hFy⟩ hxV
    · refine ⟨F, K, hK, hKW.trans inter_subset_left, bQx, akw, auc,
        hFT, hFR, disjoint_left.mpr ?_⟩
      intro x hx hxV
      rcases Finset.mem_insert.mp hxV with hxp | hxV
      · exact hpS (hxp ▸ hx)
      · exact disjoint_left.mp hFV hx hxV
end PoincareMT.aY
end
section
open Set
namespace Geometry
local notation "V3" => (Fin 3 → ℝ)
variable {E F X ι : Type*}
  [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
  [Qd F] [Qf ℝ F] [FiniteDimensional ℝ F]
  [Qc X] [T2Space X]
  {e : ι → Qa X V3} {R U : Set X}
theorem acib
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hR : IsClosed R)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (K : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (HB : L.space ≃ₜ frontier R) (HC : K.space ≃ₜ frontier R)
    (c : E × ℝ → X) (d : F × ℝ → X)
    (hc : e5 e c (L.space ×ˢ Icc (0 : ℝ) 1))
    (hd : e5 e d (K.space ×ˢ Icc (0 : ℝ) 1))
    (hci : Topology.IsEmbedding (fun z : (L.space ×ˢ Icc (0 : ℝ) 1) => c z))
    (hdi : Topology.IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) 1) => d z))
    (hcR : MapsTo c (L.space ×ˢ Icc (0 : ℝ) 1) R)
    (hdT : MapsTo d (K.space ×ˢ Icc (0 : ℝ) 1) (interior R)ᶜ)
    (hc0 : ∀ x : L.space, c ((x : E), 0) = HB x)
    (hd0 : ∀ x : K.space, d ((x : F), 0) = HC x)
    (hcf : ∀ z : (L.space ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)),
      c z ∈ frontier R ↔ (z : E × ℝ).2 = 0)
    (hdf : ∀ z : (K.space ×ˢ Icc (0 : ℝ) 1 : Set (F × ℝ)),
      d z ∈ frontier R ↔ (z : F × ℝ).2 = 0)
    (aeY awi : ℝ) (aPB : 0 < aeY) (bov : 0 < awi)
    (ndo : aeY ≤ 1 / 2) (ndp : awi ≤ 1 / 2)
    (hcU : MapsTo c (L.space ×ˢ Icc 0 aeY) U)
    (hdU : MapsTo d (K.space ×ˢ Icc 0 awi) U)
    (hco : ∀ eps : ℝ, 0 < eps → eps ≤ aeY →
      IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 eps))))
    (hdo : ∀ eps : ℝ, 0 < eps → eps ≤ awi →
      IsOpen ((Subtype.val : ((interior R)ᶜ : Set X) → X) ⁻¹' (d '' (K.space ×ˢ Ico 0 eps)))) :
    ∃ C : E × ℝ → X,
      e5 e C (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
      Topology.IsEmbedding (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1) => C z) ∧
      (∀ x : L.space, C ((x : E), 0) = HB x) ∧
      (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)),
        (C z ∈ frontier R ↔ (z : E × ℝ).2 = 0) ∧
        (C z ∈ R ↔ 0 ≤ (z : E × ℝ).2) ∧
        (C z ∈ (interior R)ᶜ ↔ (z : E × ℝ).2 ≤ 0)) ∧
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
        MapsTo C (L.space ×ˢ Icc (-delta) delta) U ∧
        ∀ eps : ℝ, 0 < eps → eps ≤ delta →
          IsOpen (C '' (L.space ×ˢ Ioo (-eps) eps)) := by
  obtain ⟨Q, hQ, bwP⟩ := ab9K
    lV L hL K hK HB HC c d hc hd hc0 hd0
  have b5A : MapsTo Q L.space K.space := by
    intro x hx
    rw [bwP ⟨x, hx⟩]
    exact (HC.symm (HB ⟨x, hx⟩)).property
  have hQi : InjOn Q L.space := by
    intro x hx y hy hxy
    have heq : (HC.symm (HB ⟨x, hx⟩) : F) = HC.symm (HB ⟨y, hy⟩) :=
      (bwP ⟨x, hx⟩).symm.trans (hxy.trans (bwP ⟨y, hy⟩))
    exact congrArg Subtype.val (HB.injective (HC.symm.injective (Subtype.ext heq)))
  have dss : Q '' L.space = K.space := by
    apply Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact b5A hx)
    intro y hy
    let x := HB.symm (HC ⟨y, hy⟩)
    refine ⟨x, x.property, ?_⟩
    rw [bwP x]
    change (HC.symm (HB (HB.symm (HC ⟨y, hy⟩))) : F) = y
    rw [HB.apply_symm_apply, HC.symm_apply_apply]
  have hzero : ∀ x ∈ L.space, c (x, 0) = d (Q x, 0) := by
    intro x hx
    rw [bwP ⟨x, hx⟩, hd0, HC.apply_symm_apply]
    exact hc0 ⟨x, hx⟩
  have erA : InjOn c (L.space ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz w hw heq
    exact congrArg Subtype.val (hci.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) heq)
  have f84 : InjOn d (K.space ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz w hw heq
    exact congrArg Subtype.val (hdi.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) heq)
  let C := cjt Q c d
  have hPL : e5 e C (L.space ×ˢ Icc (-1 : ℝ) 1) :=
    ab9F hcover lV L hL hc hd hQ b5A hzero
  have hInj : InjOn C (L.space ×ˢ Icc (-1 : ℝ) 1) :=
    ab9T hR b5A hQi erA f84 hcR hdT
      (fun z hz => hcf ⟨z, hz⟩) (fun z hz => hdf ⟨z, hz⟩)
  let : CompactSpace (L.space ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) :=
    isCompact_iff_compactSpace.mp ((L.adC hL).prod isCompact_Icc)
  have fyy : Topology.IsEmbedding
      (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => C z) :=
    (hPL.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hInj x.property y.property hxy))).isEmbedding
  let delta := min aeY awi
  have hdelta : 0 < delta := lt_min aPB bov
  have grC : delta ≤ 1 / 2 := by
    change min aeY awi ≤ 1 / 2
    simpa only [min_self] using min_le_min ndo ndp
  refine ⟨C, hPL, fyy, ?_, ?_, delta, hdelta, grC, ?_, ?_⟩
  · intro x
    exact (e5d Q c d le_rfl).trans (hc0 x)
  · intro z
    exact rtH hR b5A hcR hdT
      (fun z hz => hcf ⟨z, hz⟩) (fun z hz => hdf ⟨z, hz⟩) z z.property
  · exact ab9z b5A
      (fun z hz => hcU ⟨hz.1, hz.2.1, hz.2.2.trans (min_le_left _ _)⟩)
      (fun z hz => hdU ⟨hz.1, hz.2.1, hz.2.2.trans (min_le_right _ _)⟩)
  · intro eps oQ rwR
    exact ab9A hR HB hc0 dss hzero hcR hdT
      oQ (by linarith) (hco eps oQ (rwR.trans (min_le_left _ _)))
      (hdo eps oQ (rwR.trans (min_le_right _ _)))
end Geometry
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem rn4
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R U : Set X}
    (hR : Qh R) (he : j3 e R) (hne : (interior R).Nonempty)
    (sph : oG e (frontier R))
    (hU : IsOpen U) (hBU : frontier R ⊆ U) :
    ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X),
      L.faces.Finite ∧ e5 e c (L.space ×ˢ I) ∧
      Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
      MapsTo c (L.space ×ˢ I) R ∧
      (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
      (∀ z : (L.space ×ˢ I : Set ((s → ℝ × V3) × ℝ)),
        c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ MapsTo c (L.space ×ˢ Icc 0 δ) U ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ δ →
          IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε)))) ∧
        Nonempty (oG e (c '' (L.space ×ˢ {δ / 2}))) ∧
        c '' (L.space ×ˢ {δ / 2}) ⊆ interior R ∧
        c '' (L.space ×ˢ {δ / 2}) ⊆ U := by
  classical
  obtain ⟨D, _, hDR, ⟨b⟩⟩ := he.iRl hne
  obtain ⟨s, L, HB, c, hL, hc, hi, lU, hbase, kZ,
    δ, hδ, aqC, aG1, hopen⟩ := gQ6
      hR he (hDR.trans interior_subset) b hU hBU
  obtain ⟨oW, cxk⟩ := sph.ab9W he.compatible
    L hL HB c hc hi hbase lU kZ (half_pos hδ) (by linarith)
  refine ⟨s, L, HB, c, hL, hc, hi, lU, hbase, kZ,
    δ, hδ, aqC, aG1, hopen, oW, cxk, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  apply aG1
  refine ⟨hz.1, ?_⟩
  have hzt : z.2 = δ / 2 := mem_singleton_iff.mp hz.2
  rw [hzt]
  exact ⟨(half_pos hδ).le, by linarith⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
variable (p : ℝ) [Fact (0 < p)]
noncomputable def geS : Icc (0 : ℝ) p ≃ₜ Icc (0 : ℝ) 1 where
  toFun x := ⟨(x : ℝ) / p, div_nonneg x.property.1 (Fact.out : 0 < p).le,
    (div_le_one (Fact.out : 0 < p)).mpr x.property.2⟩
  invFun x := ⟨p * (x : ℝ), mul_nonneg (Fact.out : 0 < p).le x.property.1,
    by nlinarith [x.property.2, (Fact.out : 0 < p)]⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    field_simp [ne_of_gt (Fact.out : 0 < p)]
  right_inv x := by
    apply Subtype.ext
    dsimp
    field_simp [ne_of_gt (Fact.out : 0 < p)]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def dKy : Square p ≃ₜ Square 1 :=
  (geS p).prodCongr (geS p)
theorem rEO (x y : Icc (0 : ℝ) p) :
    (((geS p x : Icc (0 : ℝ) 1) : ℝ) : Qb (1 : ℝ)) =
        (((geS p y : Icc (0 : ℝ) 1) : ℝ) : Qb (1 : ℝ)) ↔
      ((x : ℝ) : Qb p) = ((y : ℝ) : Qb p) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.coR (geS p x).property
    (geS p y).property,
    AddCircle.coR x.property y.property]
  have hp : p ≠ 0 := ne_of_gt (Fact.out : 0 < p)
  have hzero (a : ℝ) : a / p = 0 ↔ a = 0 := by simp [hp]
  have hone (a : ℝ) : a / p = 1 ↔ a = p := by rw [div_eq_iff hp, one_mul]
  change (↑x / p = ↑y / p ∨ (↑x / p = 0 ∧ ↑y / p = 1) ∨
    (↑x / p = 1 ∧ ↑y / p = 0)) ↔ _
  simp only [div_left_inj' hp, hzero, hone]
theorem acFU (z w : Square p) :
    projection 1 (dKy p z) = projection 1 (dKy p w) ↔
      projection p z = projection p w := by
  change (_, _) = (_, _) ↔ (_, _) = (_, _)
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact and_congr (rEO p z.1 w.1)
    (rEO p z.2 w.2)
noncomputable def gZS : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
  (p⁻¹) • ContinuousAffineMap.id ℝ (ℝ × ℝ)
theorem acFV :
    fF (gZS p) (aMN p) := by
  have hball := (aa2 (Fact.out : 0 < p)).prod
    (aa2 (Fact.out : 0 < p))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  exact ⟨K, hK, hKs, K.wY (gZS p)⟩
theorem rEP (z : Square p) :
    gZS p (z.1, z.2) =
      (((dKy p z).1 : ℝ), ((dKy p z).2 : ℝ)) := by
  simp [gZS, dKy, geS, div_eq_mul_inv, mul_comm]
noncomputable def aGT.acEM
    {E : Type*} [Qd E] [Qf ℝ E]
    {K : SimplicialComplex ℝ E} (M : aGT 1 K) : aGT p K := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f : C(Square p, K.space) :=
    M.map.comp ⟨dKy p, (dKy p).continuous⟩
  have hsurj : Function.Surjective f := M.surjective.comp (dKy p).surjective
  have abD (z w : Square p) : f z = f w ↔ Relation.EqvGen (dvv p) z w := by
    change M.map (dKy p z) = M.map (dKy p w) ↔ _
    rw [M.fibers, ← eED 1, acFU p,
      eED p]
  refine ⟨f, hsurj, abD, ?_⟩
  obtain ⟨F, hF, hFv⟩ := M.d0s
  have hmaps : MapsTo (gZS p) (aMN p) (aMN 1) := by
    intro z hz
    let t : Square p := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    rw [show z = ((t.1 : ℝ), (t.2 : ℝ)) from rfl, rEP]
    exact ⟨(dKy p t).1.property, (dKy p t).2.property⟩
  refine ⟨F ∘ gZS p,
    hF.comp (acFV p) hmaps, ?_⟩
  intro z
  rw [Function.comp_apply, rEP]
  exact hFv (dKy p z)
end PoincareMT.aY.aqa
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [FiniteDimensional ℝ E] in
theorem dKt (v : K.vertices) :
    (cdB K v).val = v.val := by
  change (({v} : Finset K.vertices).map (Function.Embedding.subtype _)).centroid ℝ id = v.val
  simp only [Finset.map_singleton, Function.Embedding.coe_subtype,
    Finset.centroid_singleton, id_eq]
omit [FiniteDimensional ℝ E] in
theorem gZz
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    (aRC K e).val = AffineMap.lineMap a.val b.val (1 / 2 : ℝ) := by
  change (e.val.map (Function.Embedding.subtype _)).centroid ℝ id = _
  rw [heq]
  simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype,
    Finset.centroid_pair, id_eq, vsub_eq_sub, vadd_eq_add, AffineMap.lineMap_apply]
  module
omit [FiniteDimensional ℝ E] in
theorem ktg
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    aK5 K e a = AffineMap.lineMap a.val b.val (1 / 4 : ℝ) := by
  rw [aK5, dKt, gZz K e heq]
  simp only [Finset.centroid_pair, id_eq, vsub_eq_sub, vadd_eq_add, AffineMap.lineMap_apply]
  module
omit [FiniteDimensional ℝ E] in
theorem kti
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    aK5 K e b = AffineMap.lineMap a.val b.val (3 / 4 : ℝ) := by
  rw [aK5, dKt, gZz K e heq]
  simp only [Finset.centroid_pair, id_eq, vsub_eq_sub, vadd_eq_add, AffineMap.lineMap_apply]
  module
omit [FiniteDimensional ℝ E] [DecidableEq E] in
private theorem i3i (a b : E) {u v : ℝ} (huv : u ≤ v) :
    segment ℝ (AffineMap.lineMap a b u) (AffineMap.lineMap a b v) =
      AffineMap.lineMap a b '' Icc u v := by
  rw [← image_segment ℝ (AffineMap.lineMap a b), segment_eq_Icc huv]
noncomputable def buD
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (a b : K.vertices) : Set E :=
  segment ℝ (aK5 K e a) (aK5 K e b)
omit [FiniteDimensional ℝ E] in
theorem nha
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    buD K e a b = AffineMap.lineMap a.val b.val '' Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [buD, ktg K e heq,
    kti K e heq, i3i _ _ (by norm_num)]
theorem rCT
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    buD K e a b ⊆ openSegment ℝ a.val b.val := by
  rw [nha K e heq, openSegment_eq_image_lineMap]
  apply image_mono
  intro t ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
theorem rDf [Fintype K.aaB.faces]
    (P : Qe K.vertices) (hP : P ≤ K.lJ.pZ)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (he : ¬ bEb K.lJ.toPreAbstractSimplicialComplex P e)
    (v : K.vertices) (hv : v ∈ e.val) :
    K.aaB.aH1 (aT4 K P hP) ∩
        segment ℝ v.val (aRC K e).val =
      segment ℝ v.val (aK5 K e v) := by
  have hadj := fyT K e v hv
  have n8 : ({(cdB K v).val, (aRC K e).val} :
      Finset E) ∈ K.aaB.faces := by
    have hf := hadj.2
    change (({cdB K v, aRC K e} :
      Finset K.aaB.vertices).map (Function.Embedding.subtype _)) ∈
      K.aaB.faces at hf
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using hf
  have h := (K.aaB.qQn
    (aT4 K P hP) (cdB K v) (aRC K e)
    hadj.ne n8 (i3e K P hP v)
    (ks6 K P hP e he)).2.1
  simpa only [aK5, dKt] using h
theorem ng5 [Fintype K.aaB.faces]
    (P : Qe K.vertices) (hP : P ≤ K.lJ.pZ)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (he : ¬ bEb K.lJ.toPreAbstractSimplicialComplex P e)
    {a b : K.vertices} (hab : a ≠ b) (heq : e.val = {a, b}) :
    K.aaB.aH1 (aT4 K P hP) ∩
        buD K e a b = {aK5 K e a, aK5 K e b} := by
  let l := AffineMap.lineMap (k := ℝ) a.val b.val
  have gXt : Function.Injective l :=
    AffineMap.lineMap_injective ℝ (fun h ↦ hab (Subtype.ext h))
  have ha := rDf K P hP e he a (by simp [heq])
  have hb := rDf K P hP e he b (by simp [heq])
  rw [gZz K e heq, ktg K e heq] at ha
  rw [gZz K e heq, kti K e heq] at hb
  have ha' : K.aaB.aH1 (aT4 K P hP) ∩
      l '' Icc (0 : ℝ) (1 / 2) = l '' Icc (0 : ℝ) (1 / 4) := by
    rw [← i3i _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← i3i _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    simpa only [AffineMap.lineMap_apply_zero] using ha
  have hb' : K.aaB.aH1 (aT4 K P hP) ∩
      l '' Icc (1 / 2 : ℝ) 1 = l '' Icc (3 / 4 : ℝ) 1 := by
    rw [segment_symm ℝ b.val, segment_symm ℝ b.val] at hb
    rw [← i3i _ _ (by norm_num : (1 / 2 : ℝ) ≤ 1),
      ← i3i _ _ (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    simpa only [AffineMap.lineMap_apply_one] using hb
  rw [nha K e heq, ktg K e heq,
    kti K e heq]
  ext x
  constructor
  · rintro ⟨hx, t, ht, rfl⟩
    by_cases kF : t ≤ 1 / 2
    · obtain ⟨u, hu, hut⟩ := ha'.subset ⟨hx, t, ⟨by linarith [ht.1], kF⟩, rfl⟩
      have hut' : u = t := gXt hut
      have ht' : t = 1 / 4 := by linarith [hu.2, ht.1]
      simp [ht']
    · obtain ⟨u, hu, hut⟩ := hb'.subset ⟨hx, t, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
      have hut' : u = t := gXt hut
      have ht' : t = 3 / 4 := by linarith [hu.1, ht.2]
      simp [ht']
  · intro hx
    rcases hx with rfl | hx
    · exact ⟨(ha'.symm.subset ⟨1 / 4, by norm_num, rfl⟩).1,
        1 / 4, by norm_num, rfl⟩
    · have hx' : x = l (3 / 4) := hx
      subst x
      exact ⟨(hb'.symm.subset ⟨3 / 4, by norm_num, rfl⟩).1,
        3 / 4, by norm_num, rfl⟩
theorem rDg [Fintype K.aaB.faces]
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (hab : a ≠ b) (heq : e.val = {a, b}) :
    c8 ℝ (buD K e a b)
      {aK5 K e a, aK5 K e b} := by
  let A := ContinuousAffineMap.lineMap (R := ℝ) (aK5 K e a) (aK5 K e b)
  have hne := i3f K e e a b (by simp [heq]) (by simp [heq]) (Or.inr hab)
  have hinj : InjOn A (Icc (0 : ℝ) 1) := (AffineMap.lineMap_injective ℝ hne).injOn
  have h := bNe (show (0 : ℝ) < 1 by norm_num) A hinj
  simpa only [A, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap, buD] using h
end PoincareMT.aY.ash
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
theorem dKu
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
    (azV K.lJ.toPreAbstractSimplicialComplex e).card = 2 := by
  rw [K.cwO e]
  apply k9 _ e.property.1
  simpa only [Finset.card_map] using e.property.2
noncomputable def dKx
    (P : Qe K.vertices)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    (ayq K.lJ.toPreAbstractSimplicialComplex P).bHc ↪g
      K.aaB.lJ.pZ :=
  (q8d K.lJ.toPreAbstractSimplicialComplex P
    (dKu K k9)).trans K.cME.toEmbedding
noncomputable def i3n
    (P : Qe K.vertices)
    (D : Qe (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    D.bHc ↪g K.aaB.lJ.pZ :=
  (PoincareMT.aY.ks2 K.lJ P D hD).trans
    (dKx K P k9)
noncomputable def b3T
    (P : Qe K.vertices)
    (D : Qe (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    Set K.aaB.vertices :=
  Set.range (i3n K P D hD k9)
noncomputable def geM
    (P : Qe K.vertices)
    (D : Qe (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    Set K.aaB.vertices :=
  {z | ∃ s : (ayq
      K.lJ.toPreAbstractSimplicialComplex P).edgeSet,
    s.val ∉ D.edgeSet ∧ dKx K P k9 (Sum.inr s) = z}
theorem nhA
    (P : Qe K.vertices)
    (D : Qe (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    Set.range (dKx K P k9) =
      b3T K P D hD k9 ∪ geM K P D k9 := by
  classical
  ext z
  constructor
  · rintro ⟨q | s, rfl⟩
    · exact Or.inl ⟨Sum.inl q, rfl⟩
    · by_cases hs : s.val ∈ D.edgeSet
      · exact Or.inl ⟨Sum.inr ⟨s.val, hs⟩, rfl⟩
      · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨s, _, rfl⟩)
    · exact ⟨PoincareMT.aY.ks2 K.lJ P D hD x, rfl⟩
    · exact ⟨Sum.inr s, rfl⟩
theorem nhB
    (P : Qe K.vertices) (hP : P ≤ K.lJ.pZ)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    Set.range (dKx K P k9) =
      (aT4 K P hP)ᶜ := by
  have hsize (s : Finset K.vertices) (hs : s ∈ K.lJ.faces) : s.card ≤ 3 := by
    simpa only [Finset.card_map] using hbound (s.map (Function.Embedding.subtype _)) hs
  change Set.range (K.cME.toEquiv ∘
      cWg K.lJ.toPreAbstractSimplicialComplex P
        (dKu K k9)) =
    (Set.range (K.cME.toEquiv ∘
      K.lJ.cMF P hP))ᶜ
  rw [Set.range_comp, Set.range_comp,
    K.lJ.q8k P hP
      (dKu K k9) hsize]
  exact K.cME.toEquiv.image_compl _
theorem acDh
    (P : Qe K.vertices) (hP : P ≤ K.lJ.pZ)
    (D : Qe (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    aT4 K P hP ∪ b3T K P D hD k9 ∪
      geM K P D k9 = Set.univ := by
  rw [Set.union_assoc, ← nhA K P D hD k9,
    nhB K P hP hbound k9]
  exact Set.union_compl_self _
theorem rDt [Fintype K.aaB.faces]
    {p q : K.aaB.vertices} (hpq : p ≠ q) {x : E}
    (hp : x ∈ (K.aaB.m6 {p.val}).space)
    (hq : x ∈ (K.aaB.m6 {q.val}).space) :
    K.aaB.lJ.pZ.Adj p q := by
  have n8 : ({p.val, q.val} : Finset E) ∈ K.aaB.faces := by
    by_contra h
    have hx := (K.aaB.c47 p.val q.val).subset ⟨hp, hq⟩
    rw [K.aaB.bh1
      (Finset.insert_nonempty _ _) h] at hx
    exact hx
  refine ⟨hpq, ?_⟩
  change (({p, q} : Finset K.aaB.vertices).map
    (Function.Embedding.subtype _)) ∈ K.aaB.faces
  simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using n8
theorem acDi [Fintype K.aaB.faces]
    (P : Qe K.vertices) (hP : P ≤ K.lJ.pZ)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (he : ¬ bEb K.lJ.toPreAbstractSimplicialComplex P e) :
    (K.aaB.m6 {(aRC K e).val}).space ∩
      K.aaB.aH1 (aT4 K P hP) =
      ⋃ v ∈ e.val, cdC K e v := by
  ext x
  constructor
  · rintro ⟨hx, hxP⟩
    obtain ⟨p, ⟨q, rfl⟩, hxp⟩ := mem_iUnion₂.mp hxP
    rcases q with v | f
    · have hne : cdB K v ≠ aRC K e := by
        intro h
        exact ks6 K P hP e he
          (h ▸ i3e K P hP v)
      have ha := rDt K hne hxp hx
      have ha' := K.cME.map_rel_iff.mp ha
      have hv : v ∈ e.val := by
        have hinc := (K.lJ.toPreAbstractSimplicialComplex.kkn
          ⟨{v}, K.lJ.singleton_mem v⟩ ⟨e.val, e.property.1⟩ (by
            change ({v} : Finset K.vertices).card < e.val.card
            rw [Finset.card_singleton, e.property.2]
            omega)).mp ha'
        exact Finset.singleton_subset_iff.mp hinc
      exact mem_iUnion₂.mpr ⟨v, hv,
        (K.aaB.c47
          (cdB K v).val (aRC K e).val).subset ⟨hxp, hx⟩⟩
    · let fl := K.lJ.cMF P hP (Sum.inr f)
      have hne : fl ≠ (⟨e.val, e.property.1⟩ : K.lJ.faces) := by
        intro h
        apply ks6 K P hP e he
        exact ⟨Sum.inr f, congrArg K.cME h⟩
      have hc : fl.val.card = e.val.card :=
        (K.lJ.gVm P hP f).trans e.property.2.symm
      exact (Set.disjoint_left.mp (ks7 K fl _ hne hc) hxp hx).elim
  · intro hx
    obtain ⟨v, _, hxv⟩ := mem_iUnion₂.mp hx
    have hh := (K.aaB.c47
      (cdB K v).val (aRC K e).val).symm.subset hxv
    exact ⟨hh.2, mem_iUnion₂.mpr ⟨cdB K v,
      i3e K P hP v, hh.1⟩⟩
theorem acC8 [Fintype K.aaB.faces]
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (P : Qe K.vertices)
    (D : Qe (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (dhB : D.IsTree) :
    c8 (ℝ × ℝ)
      (K.aaB.aH1 (b3T K P D hD k9))
      (K.aaB.bez (b3T K P D hD k9)) := by
  classical
  have hfinite : (b3T K P D hD k9).Finite :=
    Set.finite_range (i3n K P D hD k9)
  let S := hfinite.toFinset
  have hS : (S : Set K.aaB.vertices) = b3T K P D hD k9 :=
    hfinite.coe_toFinset
  have htree : (K.aaB.lJ.pZ.induce
      (S : Set K.aaB.vertices)).IsTree := by
    rw [hS]
    exact (i3n K P D hD k9).isoInduceRange.isTree_iff.mp
      (SimpleGraph.IsTree.bHc D dhB)
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, ht⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  have cjc : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs
    exact ⟨t, ht, hc, hst⟩
  have hball := K.aaB.kh5
    (K.eCS cjc)
    (K.fuY hbound k9)
    (fun p hp => K.khN cjc
      (fun q hq => by simpa only [K.aYo] using abz q hq) hp)
    S htree
  rwa [hS] at hball
theorem acDj [Fintype K.aaB.faces]
    (P : SimpleGraph K.vertices)
    (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (s : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet)
    (hs : s.val ∉ D.edgeSet) :
    let r := dKx K P k9
    (K.aaB.m6 {(r (Sum.inr s)).val}).space ∩
      K.aaB.aH1 (b3T K P D hD k9) =
      ⋃ q ∈ s.val, (K.aaB.m6
        {(r (Sum.inr s)).val, (r (Sum.inl q)).val}).space := by
  intro r
  have hout : r (Sum.inr s) ∉ b3T K P D hD k9 :=
    rCS P D hD r rfl s hs
  ext x
  constructor
  · rintro ⟨hx, hxD⟩
    obtain ⟨p, ⟨q, rfl⟩, hxp⟩ := mem_iUnion₂.mp hxD
    have hne : r (Sum.inr s) ≠ i3n K P D hD k9 q := by
      intro h
      exact hout (h ▸ (show i3n K P D hD k9 q ∈
        b3T K P D hD k9 from ⟨q, rfl⟩))
    have ha := rDt K hne hx hxp
    have ha' : (ayq
        K.lJ.toPreAbstractSimplicialComplex P).bHc.Adj
        (Sum.inr s) (PoincareMT.aY.ks2 K.lJ P D hD q) :=
      r.map_rel_iff.mp ha
    rcases q with q | f
    · exact mem_iUnion₂.mpr ⟨q, ha',
        (K.aaB.c47
          (r (Sum.inr s)).val (r (Sum.inl q)).val).subset ⟨hx, hxp⟩⟩
    · exact ha'.elim
  · intro hx
    obtain ⟨q, _, hxq⟩ := mem_iUnion₂.mp hx
    have hh := (K.aaB.c47
      (r (Sum.inr s)).val (r (Sum.inl q)).val).symm.subset hxq
    exact ⟨hh.1, mem_iUnion₂.mpr ⟨r (Sum.inl q), ⟨Sum.inl q, rfl⟩, hh.2⟩⟩
theorem acC4 [Fintype K.aaB.faces]
    (P : Qe K.vertices)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (s t : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet)
    (hst : s ≠ t) :
    Disjoint
      (K.aaB.m6
        {(dKx K P k9 (Sum.inr s)).val}).space
      (K.aaB.m6
        {(dKx K P k9 (Sum.inr t)).val}).space := by
  let counts := dKu K k9
  apply ks7 K
    (cWg K.lJ.toPreAbstractSimplicialComplex P counts (Sum.inr s))
    (cWg K.lJ.toPreAbstractSimplicialComplex P counts (Sum.inr t))
  · intro h
    exact hst (Sum.inr.inj (q8b
      K.lJ.toPreAbstractSimplicialComplex P counts h))
  · rw [f93, f93]
theorem acDa [Fintype K.aaB.faces]
    (P : Qe K.vertices) (hP : P ≤ K.lJ.pZ)
    (D : Qe (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    K.aaB.aH1 (b3T K P D hD k9) ∪
      K.aaB.aH1 (geM K P D k9) =
      K.aaB.aH1 (aT4 K P hP)ᶜ := by
  rw [← K.aaB.gUa,
    ← nhA K P D hD k9,
    nhB K P hP hbound k9]
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
open Classical
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem rCP
    {s : Set E} {a b c : E}
    (hs : c8 ℝ s {a, c})
    (hb : b ∈ s) (hac : a ≠ c) (hab : a ≠ b) (hbc : b ≠ c) :
    ∃ W R : Set E,
      c8 ℝ W {a, b} ∧
      c8 ℝ R {b, c} ∧
      W ∪ R = s ∧ W ∩ R = {b} ∧ c ∉ W ∧ a ∉ R := by
  obtain ⟨e, he, hea, hec⟩ :=
    hs.aDH hac
  obtain ⟨f, hf, hfe⟩ := he
  let α : ℝ := (e.symm ⟨b, hb⟩ : ℝ)
  have ekf : α ∈ Icc (0 : ℝ) 1 := (e.symm ⟨b, hb⟩).property
  have hα0 : 0 < α := by
    by_contra h
    have hzero : α = 0 := le_antisymm (le_of_not_gt h) ekf.1
    have hf0 : f 0 = a := (hfe ⟨0, by simp⟩).symm.trans hea
    have hfb : f α = b := (hfe ⟨α, ekf⟩).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩))
    exact hab (hf0.symm.trans (hzero ▸ hfb))
  have hα1 : α < 1 := by
    by_contra h
    have hone : α = 1 := le_antisymm ekf.2 (le_of_not_gt h)
    have hf1 : f 1 = c := (hfe ⟨1, by simp⟩).symm.trans hec
    have hfb : f α = b := (hfe ⟨α, ekf⟩).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩))
    exact hbc ((hone ▸ hfb).symm.trans hf1)
  have hf0 : f 0 = a := (hfe ⟨0, by simp⟩).symm.trans hea
  have hf1 : f 1 = c := (hfe ⟨1, by simp⟩).symm.trans hec
  have hfin : fF f (Icc (0 : ℝ) 1) := hf
  have hinj : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hfe ⟨x, hx⟩).trans (hxy.trans (hfe ⟨y, hy⟩).symm))))
  let W := f '' Icc (0 : ℝ) α
  let R := f '' Icc α 1
  have hleft : Icc (0 : ℝ) α ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.trans ekf.2⟩
  have hright : Icc α 1 ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨ekf.1.trans hx.1, hx.2⟩
  have hW : c8 ℝ W {a, b} := by
    have h := (aa2 hα0).aqT hfin hleft hinj
    have hf0 : f 0 = a := (hfe ⟨0, by simp⟩).symm.trans hea
    have hfb : f α = b := (hfe ⟨α, ekf⟩).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩))
    simpa only [W, image_pair, hf0, hfb] using h
  have hR : c8 ℝ R {b, c} := by
    have h := (aa2 hα1).aqT hfin hright hinj
    have hf1 : f 1 = c := (hfe ⟨1, by simp⟩).symm.trans hec
    have hfb : f α = b := (hfe ⟨α, ekf⟩).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩))
    simpa only [R, image_pair, hfb, hf1] using h
  have himage : f '' Icc (0 : ℝ) 1 = s := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hfe ⟨t, ht⟩ ▸ (e ⟨t, ht⟩).property
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).property, ?_⟩
      exact (hfe _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
  have hcover : (Icc (0 : ℝ) α : Set ℝ) ∪ Icc α 1 = Icc (0 : ℝ) 1 :=
    Icc_union_Icc_eq_Icc hα0.le hα1.le
  have hinter : (Icc (0 : ℝ) α : Set ℝ) ∩ Icc α 1 = ({α} : Set ℝ) := by
    ext t
    constructor
    · intro ht
      exact le_antisymm ht.1.2 ht.2.1
    · rintro rfl
      exact ⟨⟨ekf.1, le_rfl⟩, ⟨le_rfl, ekf.2⟩⟩
  have hcW : c ∉ W := by
    rintro ⟨t, ht, hft⟩
    have ht1 : t = 1 := hinj (hleft ht)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (hft.trans hf1.symm)
    exact (not_le_of_gt hα1) (ht1 ▸ ht.2)
  have haR : a ∉ R := by
    rintro ⟨t, ht, hft⟩
    have ht0 : t = 0 := hinj (hright ht)
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (hft.trans hf0.symm)
    exact (not_le_of_gt hα0) (ht0 ▸ ht.1)
  refine ⟨W, R, hW, hR, ?_, ?_, hcW, haR⟩
  · rw [← image_union, hcover, himage]
  · have hmap := image_inter_on (s := Icc (0 : ℝ) α) (t := Icc α 1)
      (fun x hx y hy hxy => hinj (hright hx) (hleft hy) hxy)
    rw [← hmap, hinter, image_singleton]
    exact congrArg (fun x : E => ({x} : Set E)) ((hfe ⟨α, ekf⟩).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)))
end PoincareMT.aY.aqa
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ Topology
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aceR
    {S : Set P2} (hS : IsClosed S)
    (ahb : S ⊆ depth 8 ⁻¹' Ioo (-1 : ℝ) 1)
    (J : I → S ≃ₜ S) (hzero : J 0 = Homeomorph.refl S)
    (hfix : ∀ t (x : S), (x : P2) ∈ frontier S → J t x = x)
    (hc : Qg (fun z : I × S => J z.1 z.2))
    (hci : Qg (fun z : I × S => (J z.1).symm z.2))
    (f fi : (ℝ × P2) → P2)
    (hf : fF f (Icc (0 : ℝ) 1 ×ˢ S))
    (hfi : fF fi (Icc (0 : ℝ) 1 ×ˢ S))
    (hv : ∀ t : I, ∀ x : S, f (t, x) = (J t x : P2))
    (hiv : ∀ t : I, ∀ x : S, fi (t, x) = ((J t).symm x : P2)) :
    ∃ (A : I → Ann ≃ₜ Ann) (F Fi : (ℝ × P2) → P2),
      A 0 = Homeomorph.refl Ann ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      (∀ t : I, ∀ x : Ann, F (t, x) = (A t x : P2)) ∧
      (∀ t : I, ∀ x : Ann, Fi (t, x) = ((A t).symm x : P2)) ∧
      Qg (fun z : I × Ann => A z.1 z.2) ∧
      Qg (fun z : I × Ann => (A z.1).symm z.2) ∧
      (∀ t side z, A t (ab3 side z) = ab3 side z) ∧
      (∀ t (x : Ann), (x : P2) ∉ interior S → A t x = x) ∧
      ∀ t (x : S) (hx : (x : P2) ∈ Ann),
        (A t ⟨x, hx⟩ : P2) = J t x := by
  have d0t : S ⊆ Ann := fun x hx => arO.mpr
    ⟨(ahb hx).1.le, (ahb hx).2.le⟩
  let G (t : I) := (J t).aY7 hS (hfix t)
  have cUl (t : I) (x : S) (hx : (x : P2) ∈ frontier S) : (J t).symm x = x :=
    (J t).symm_apply_eq.mpr (hfix t x hx).symm
  obtain ⟨F, hFv, hF⟩ := Homeomorph.kqM
    hS J hfix hc f hf hv
  obtain ⟨Fi, b3O, hFi⟩ := Homeomorph.kqM
    hS (fun t => (J t).symm) cUl hci fi hfi hiv
  have hGc := Homeomorph.gYF J hS hc hfix
  have ejS := Homeomorph.kqN J hS hci hfix
  have nT (t : I) (x : P2) (hx : x ∉ interior S) : G t x = x := by
    by_cases hxs : x ∈ S
    · exact (J t).ga1 hS (hfix t) ⟨subset_closure hxs, hx⟩
    · exact (J t).b7E hS (hfix t) hxs
  have ncJ (t : I) : MapsTo (G t) S S := by
    intro x hx
    change (J t).aY7 hS (hfix t) x ∈ S
    rw [(J t).bBo hS (hfix t) hx]
    exact (J t ⟨x, hx⟩).property
  have aq5 (t : I) (x : P2) : x ∈ Ann ↔ G t x ∈ Ann := by
    by_cases hx : x ∈ S
    · exact ⟨fun _ => d0t (ncJ t hx), fun _ => d0t hx⟩
    · rw [nT t x (fun hi => hx (interior_subset hi))]
  let A (t : I) : Ann ≃ₜ Ann := (G t).subtype (aq5 t)
  obtain ⟨K, hK, hKs⟩ := _root_.dO.c4T
    (by norm_num : (0 : ℝ) < 1) (by norm_num : 4 * (1 : ℝ) < 8)
  refine ⟨A, F, Fi, ?_, hKs ▸ hF K hK, hKs ▸ hFi K hK,
    (fun t x => hFv t x), (fun t x => b3O t x), ?_, ?_, ?_, ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change (J 0).aY7 hS (hfix 0) x = x
    by_cases hx : (x : P2) ∈ S
    · rw [(J 0).bBo hS (hfix 0) hx, hzero]
      rfl
    · exact (J 0).b7E hS (hfix 0) hx
  · exact (hGc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact (ejS.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro t side z
    apply Subtype.ext
    apply nT
    intro hi
    have hd := ahb (interior_subset hi)
    change depth 8 (ab3 side z : P2) ∈ Ioo (-1 : ℝ) 1 at hd
    rw [bcZ] at hd
    cases side <;> norm_num at hd
  · intro t x hx
    exact Subtype.ext (nT t x hx)
  · intro t x hx
    exact (J t).bBo hS (hfix t) x.property
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "I" => unitInterval
noncomputable def b3P (n : ℤ) : Ann ≃ₜ Ann :=
  (iZN n).choose
theorem rvG (n : ℤ) : (b3P n).f8 :=
  (iZN n).choose_spec.1
theorem kq1 (n : ℤ) (t : I) (z : Circle) :
    b3P n (axd (t, z)) =
      axd (t, z + ((32 * (n : ℝ) * (t : ℝ) : ℝ) : Circle)) := by
  simp only [cWT]
  exact (iZN n).choose_spec.2.1 t z
theorem kq0 (n : ℤ) (b : Bool) (z : Circle) :
    b3P n (ab3 b z) = ab3 b z :=
  (iZN n).choose_spec.2.2 b z
theorem ncA (n : ℤ) (z : Circle) :
    b3P n (aU1 z) =
      aU1 (z + ((16 * (n : ℝ) : ℝ) : Circle)) := by
  change b3P n (axd (⟨1 / 2, by norm_num⟩, z)) = _
  rw [kq1]
  change axd (⟨1 / 2, by norm_num⟩,
    z + ((32 * (n : ℝ) * (1 / 2) : ℝ) : Circle)) = _
  rw [show 32 * (n : ℝ) * (1 / 2) = 16 * n by ring]
  rfl
theorem rvD (n : ℤ) :
    b3P n '' range aU1 = range aU1 := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, (ncA n z).symm⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨aU1 (z - ((16 * (n : ℝ) : ℝ) : Circle)), mem_range_self _, ?_⟩
    rw [ncA, sub_add_cancel]
theorem ace8 (n : ℤ) :
    ∃ a : ℝ → P2, fF a (Icc (0 : ℝ) 1) ∧
      InjOn a (Icc (0 : ℝ) 1) ∧
      (∀ t : I, a t = (b3P n (axd (t, 0)) : P2)) ∧
      a 0 = (ab3 false 0 : P2) ∧ a 1 = (ab3 true 0 : P2) := by
  let d : ℝ →ᴬ[ℝ] P2 := (ContinuousAffineMap.const ℝ ℝ 0).prod
    ((2 : ℝ) • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ 1)
  have hd (t : ℝ) : d t = (0, 2 * t - 1) := rfl
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have dXx : fF d (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY d⟩
  let r : ℝ → P2 := aRz 8 ∘ d
  have hr : fF r (Icc (0 : ℝ) 1) :=
    (cpr (L := 8) (d := 1)
      (by norm_num) (by norm_num)).comp dXx (by
        intro t ht
        rw [hd]
        exact ⟨⟨le_rfl, by norm_num⟩, by constructor <;> linarith [ht.1, ht.2]⟩)
  have aDn (t : I) : r t = (axd (t, 0) : P2) := by
    rw [cWT]
    change aRz 8 (0, 2 * (t : ℝ) - 1) =
      aen 8 (by norm_num) (0, 2 * (t : ℝ) - 1)
    exact (bBr (s := 0) (by norm_num)
      (by have h : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr
            ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
          linarith)
      (by constructor <;> norm_num)).symm
  obtain ⟨f, hf, hfv⟩ := rvG n
  have hrmem : MapsTo r (Icc (0 : ℝ) 1) Ann := by
    intro t ht
    rw [aDn ⟨t, ht⟩]
    exact (axd (⟨t, ht⟩, 0)).property
  have hvalue (t : I) : (f ∘ r) t =
      (b3P n (axd (t, 0)) : P2) := by
    rw [Function.comp_apply, aDn, ← hfv]
  refine ⟨f ∘ r, hf.comp hr hrmem, ?_, hvalue, ?_, ?_⟩
  · intro s hs t ht hst
    rw [hvalue ⟨s, hs⟩, hvalue ⟨t, ht⟩] at hst
    have h := axd.injective
      ((b3P n).injective (Subtype.ext hst))
    exact congrArg (fun z : I × Circle => (z.1 : ℝ)) h
  · change (f ∘ r) ((0 : I) : ℝ) = _
    rw [hvalue 0, dtM, kq0]
  · change (f ∘ r) ((1 : I) : ℝ) = _
    rw [hvalue 1, dJ6, kq0]
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acfz
    {p : ℝ} [Fact (0 < p)]
    (H : C(I × I, Qb p)) (r₀ r₁ : C(I, ℝ))
    (h₀ : ∀ s, H (0, s) = (r₀ s : Qb p))
    (h₁ : ∀ s, H (1, s) = (r₁ s : Qb p))
    (hleft : ∀ t, H (t, 0) = H (0, 0))
    (hright : ∀ t, H (t, 1) = H (0, 1))
    (hbase : r₀ 0 = r₁ 0) : r₀ 1 = r₁ 1 := by
  let cov := AddCircle.isCoveringMap_coe p
  let L := cov.liftHomotopy H r₀ h₀
  have hL (x : I × I) : (L x : Qb p) = H x :=
    congrFun (cov.liftHomotopy_lifts H r₀ h₀) x
  have hL₀ (s : I) : L (0, s) = r₀ s := cov.liftHomotopy_zero H r₀ h₀ s
  have kdp (t : I) : L (t, 0) = r₀ 0 := by
    rw [cov.const_of_comp (g := fun t : I => L (t, 0)) (by fun_prop)
      (fun t u => by rw [hL, hL, hleft t, hleft u]) t 0, hL₀]
  have eIR (t : I) : L (t, 1) = r₀ 1 := by
    rw [cov.const_of_comp (g := fun t : I => L (t, 1)) (by fun_prop)
      (fun t u => by rw [hL, hL, hright t, hright u]) t 0, hL₀]
  have aap : (fun s : I => L (1, s)) = r₁ :=
    cov.eq_of_comp_eq (by fun_prop) r₁.continuous
      (funext fun s => (hL (1, s)).trans (h₁ s)) 0 ((kdp 1).trans hbase)
  exact (eIR 1).symm.trans (congrFun aap 1)
theorem acfA
    (gamma : C(I, Ann)) (H : I → Ann ≃ₜ Ann)
    (hH : Qg (fun x : I × Ann => H x.1 x.2))
    (hzero : H 0 = Homeomorph.refl Ann)
    (apy : ∀ t side z, H t (ab3 side z) = ab3 side z)
    (foO : gamma 0 = ab3 false 0)
    (d6Q : gamma 1 = ab3 true 0)
    (r₀ r₁ : C(I, P2))
    (dGR : ∀ s, (r₀ s).2 ∈ Icc (-1 : ℝ) 1)
    (dBZ : ∀ s, (r₁ s).2 ∈ Icc (-1 : ℝ) 1)
    (i1M : ∀ s, aen 8 (by norm_num)
      (((r₀ s).1 : Circle), (r₀ s).2) = gamma s)
    (acfB : ∀ s, aen 8 (by norm_num)
      (((r₁ s).1 : Circle), (r₁ s).2) = H 1 (gamma s))
    (hbase : (r₀ 0).1 = (r₁ 0).1) : (r₀ 1).1 = (r₁ 1).1 := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨C, hC⟩ := cEp
    (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : 4 * (1 : ℝ) < 8)
  let F : C(I × I, Circle) :=
    ⟨fun x => (C.symm (H x.1 (gamma x.2))).1,
      continuous_fst.comp (C.symm.continuous.comp
        (hH.comp (continuous_fst.prodMk (gamma.continuous.comp continuous_snd))))⟩
  have jU (r : C(I, P2)) (ju : ∀ s, (r s).2 ∈ Icc (-1 : ℝ) 1)
      (s : I) (y : Ann)
      (hy : aen 8 (by norm_num) (((r s).1 : Circle), (r s).2) = y) :
      (C.symm y).1 = ((r s).1 : Circle) := by
    have hv : C (((r s).1 : Circle), ⟨(r s).2, ju s⟩) = y :=
      Subtype.ext ((hC _).trans hy)
    rw [← hv, C.symm_apply_apply]
  exact acfz F
    ⟨fun s => (r₀ s).1, by fun_prop⟩ ⟨fun s => (r₁ s).1, by fun_prop⟩
    (fun s => by
      change (C.symm (H 0 (gamma s))).1 = _
      rw [hzero]
      exact jU r₀ dGR s (gamma s) (i1M s))
    (fun s => jU r₁ dBZ s (H 1 (gamma s)) (acfB s))
    (fun t => by change (C.symm (H t (gamma 0))).1 = (C.symm (H 0 (gamma 0))).1
                 rw [foO, apy, apy])
    (fun t => by change (C.symm (H t (gamma 1))).1 = (C.symm (H 0 (gamma 1))).1
                 rw [d6Q, apy, apy]) hbase
theorem acfC
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma)
    (f : ℝ → P2) (hf : fF f (Icc 0 1))
    (hfv : ∀ t : I, f t = (gamma t : P2))
    (foO : gamma 0 = ab3 false 0)
    (d6Q : gamma 1 = ab3 true 0)
    (r₀ : ℝ → P2) (hr₀ : fF r₀ (Icc 0 1))
    (ncS : r₀ 0 = (0, -1)) (ncT : r₀ 1 = (0, 1))
    (dGR : ∀ t : I, (r₀ t).2 ∈ Icc (-1 : ℝ) 1)
    (i1M : ∀ t : I, aen 8 (by norm_num)
      (((r₀ t).1 : Circle), (r₀ t).2) = gamma t)
    (G : Ann ≃ₜ Ann) (hG : bHk G) :
    ∃ r : ℝ → P2, fF r (Icc 0 1) ∧
      InjOn r (Icc 0 1) ∧ r 0 = (0, -1) ∧ r 1 = (0, 1) ∧
      (∀ t : I, (r t).2 = depth 8 (G (gamma t) : P2)) ∧
      (∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) = G (gamma t)) ∧
      ∀ (t s : I) (k : ℤ), r t = r s + (32 * (k : ℝ), 0) → t = s ∧ k = 0 := by
  let gamma' : C(I, Ann) := ⟨fun t => G (gamma t), G.continuous.comp gamma.continuous⟩
  obtain ⟨v, hv, hGv⟩ := hG.ncG
  have hvf : fF (v ∘ f) (Icc 0 1) := hv.comp hf (by
    intro t ht
    rw [hfv ⟨t, ht⟩]
    exact (gamma ⟨t, ht⟩).property)
  obtain ⟨n, r, hr, hi, bBO, enj, ahb, r8, adx⟩ :=
    rvO gamma' (G.injective.comp hinj) (v ∘ f) hvf
      (fun t => by change v (f t) = _; rw [hfv, ← hGv]; rfl)
      (by change G (gamma 0) = _; rw [foO, hG.aia])
      (by change G (gamma 1) = _; rw [d6Q, hG.aia])
  obtain ⟨H, _, _, hzero, hone, _, _, _, _, hc, _, apy⟩ := hG
  let R₀ : C(I, P2) := ⟨fun t => r₀ t, hr₀.continuousOn.domRestrict⟩
  let R₁ : C(I, P2) := ⟨fun t => r t, hr.continuousOn.domRestrict⟩
  have ncU := acfA gamma H hc hzero apy foO d6Q
    R₀ R₁ dGR
    (fun t => by change (r t).2 ∈ _; rw [ahb]; exact arO.mp (gamma' t).property)
    i1M (fun t => by rw [hone]; exact r8 t)
    (by change (r₀ 0).1 = (r 0).1; rw [ncS, bBO])
  have acfD : r 1 = (0, 1) := by
    apply Prod.ext
    · change (r₀ 1).1 = (r 1).1 at ncU
      rw [ncT] at ncU
      exact ncU.symm
    · rw [enj]
  exact ⟨r, hr, hi, bBO, acfD, ahb, r8, adx⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
theorem acgo {f : ℝ → ℝ}
    (hf : fF f (Icc 0 1)) {c x : ℝ}
    (hfinite : {y ∈ Icc (0 : ℝ) 1 | f y = c}.Finite)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hfx : c < f x) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧
      (a = 0 ∨ f a = c) ∧ (b = 1 ∨ f b = c) ∧
      c ≤ f a ∧ c ≤ f b ∧ ∀ y ∈ Ioo a b, c < f y := by
  let Z : Set ℝ := {0, 1} ∪ {y ∈ Icc (0 : ℝ) 1 | f y = c}
  have hZ : Z.Finite := (show ({0, 1} : Set ℝ).Finite by simp).union hfinite
  obtain ⟨a, ha, hamax⟩ := (hZ.isCompact.inter_right isClosed_Icc).exists_isGreatest
    (show (Z ∩ Icc 0 x).Nonempty from ⟨0, Or.inl (by simp), le_rfl, hx.1.le⟩)
  obtain ⟨b, hb, hbmin⟩ := (hZ.isCompact.inter_right isClosed_Icc).exists_isLeast
    (show (Z ∩ Icc x 1).Nonempty from ⟨1, Or.inl (by simp), hx.2.le, le_rfl⟩)
  have hxZ : x ∉ Z := by
    rintro (h | h)
    · rcases h with h | h
      · have : x = 0 := h
        linarith [hx.1]
      · have : x = 1 := h
        linarith [hx.2]
    · linarith [h.2]
  have hax : a < x := lt_of_le_of_ne ha.2.2 (by intro h; exact hxZ (h ▸ ha.1))
  have hxb : x < b := lt_of_le_of_ne hb.2.1 (by intro h; exact hxZ (h.symm ▸ hb.1))
  have acgp : a = 0 ∨ f a = c := by
    rcases ha.1 with h | h
    · rcases h with h | h
      · exact Or.inl h
      · have : a = 1 := h
        linarith [hx.2]
    · exact Or.inr h.2
  have q1J : b = 1 ∨ f b = c := by
    rcases hb.1 with h | h
    · rcases h with h | h
      · have : b = 0 := h
        linarith [hx.1]
      · exact Or.inl h
    · exact Or.inr h.2
  have hpos : ∀ y ∈ Ioo a b, c < f y := by
    intro y hy
    by_contra h
    have hfy : f y ≤ c := le_of_not_gt h
    rcases le_total y x with hyx | hxy
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hyx
        (hf.continuousOn.mono (fun z hz =>
          ⟨ha.2.1.trans (hy.1.le.trans hz.1), hz.2.trans hx.2.le⟩)) ⟨hfy, hfx.le⟩
      have hza : z ≤ a := hamax ⟨Or.inr ⟨⟨ha.2.1.trans (hy.1.le.trans hz.1),
        hz.2.trans hx.2.le⟩, hfz⟩, ha.2.1.trans (hy.1.le.trans hz.1), hz.2⟩
      linarith [hy.1, hz.1]
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hxy
        (hf.continuousOn.mono (fun z hz =>
          ⟨hx.1.le.trans hz.1, hz.2.trans (hy.2.le.trans hb.2.2)⟩)) ⟨hfy, hfx.le⟩
      have hbz : b ≤ z := hbmin ⟨Or.inr ⟨⟨hx.1.le.trans hz.1,
        hz.2.trans (hy.2.le.trans hb.2.2)⟩, hfz⟩, hz.1, hz.2.trans (hy.2.le.trans hb.2.2)⟩
      linarith [hy.2, hz.2]
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici c) :=
    hf.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcl : Icc a b ⊆ Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici c := by
    rw [← closure_Ioo (hax.trans hxb).ne]
    apply closure_minimal _ hclosed
    intro y hy
    exact ⟨⟨ha.2.1.trans hy.1.le, hy.2.le.trans hb.2.2⟩, (hpos y hy).le⟩
  exact ⟨a, b, ha.2.1, hax, hxb, hb.2.2, acgp, q1J,
    (hcl ⟨le_rfl, (hax.trans hxb).le⟩).2,
    (hcl ⟨(hax.trans hxb).le, le_rfl⟩).2, hpos⟩
theorem acgq {f : ℝ → ℝ}
    (hf : fF f (Icc 0 1)) {c : ℝ}
    (h0 : f 0 ≠ c) (h1 : f 1 ≠ c)
    (hreg : ∀ x ∈ Icc (0 : ℝ) 1, f x = c →
      ∃ u v m : ℝ, u < x ∧ x < v ∧ m ≠ 0 ∧
        ∀ y ∈ Icc u v, f y - c = m * (y - x)) :
    {x ∈ Icc (0 : ℝ) 1 | c ≤ f x} ⊆ closure {x ∈ Ioo (0 : ℝ) 1 | c < f x} := by
  let g : ℝ → ℝ := fun x => f (projIcc (0 : ℝ) 1 zero_le_one x)
  have hgc : Qg g := hf.continuousOn.domRestrict.comp continuous_projIcc
  have hgv {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : g x = f x := by
    dsimp [g]
    rw [projIcc_of_mem zero_le_one hx]
  intro x hx
  rcases hx.2.eq_or_lt with hfx | hfx
  · have hfx := hfx.symm
    have hx0 : 0 < x := lt_of_le_of_ne hx.1.1 (by intro h; exact h0 (h.symm ▸ hfx))
    have hx1 : x < 1 := lt_of_le_of_ne hx.1.2 (by intro h; exact h1 (h ▸ hfx))
    obtain ⟨u, v, m, hux, hxv, hm, oA⟩ := hreg x hx.1 hfx
    rcases lt_or_gt_of_ne hm with hm | hm
    · have hu : max u 0 < x := max_lt hux hx0
      apply closure_mono (s := Ioo (max u 0) x) ?_ (by
        rw [closure_Ioo hu.ne]
        exact ⟨hu.le, le_rfl⟩)
      intro y hy
      have hyu := (le_max_left u 0).trans_lt hy.1
      have hfy := oA y ⟨hyu.le, hy.2.le.trans hxv.le⟩
      refine ⟨⟨(le_max_right u 0).trans_lt hy.1, hy.2.trans hx1⟩, ?_⟩
      have := mul_pos_of_neg_of_neg hm (sub_neg.mpr hy.2)
      linarith
    · have hv : x < min v 1 := lt_min hxv hx1
      apply closure_mono (s := Ioo x (min v 1)) ?_ (by
        rw [closure_Ioo hv.ne]
        exact ⟨le_rfl, hv.le⟩)
      intro y hy
      have hyv := hy.2.trans_le (min_le_left v 1)
      have hfy := oA y ⟨hux.le.trans hy.1.le, hyv.le⟩
      refine ⟨⟨hx0.trans hy.1, hy.2.trans_le (min_le_right v 1)⟩, ?_⟩
      have := mul_pos hm (sub_pos.mpr hy.1)
      linarith
  · have hopen : IsOpen {y | c < g y} := isOpen_lt continuous_const hgc
    have an3 : x ∈ closure (Ioo (0 : ℝ) 1) ∩ {y | c < g y} := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨hx.1, by change c < g x; rwa [hgv hx.1]⟩
    apply closure_mono (s := Ioo (0 : ℝ) 1 ∩ {y | c < g y}) ?_
      (hopen.closure_inter an3)
    intro y hy
    exact ⟨hy.1, hgv (Ioo_subset_Icc_self hy.1) ▸ hy.2⟩
theorem acgr {f : ℝ → ℝ} {c : ℝ}
    (hreg : ∀ x ∈ Icc (0 : ℝ) 1, f x = c →
      ∃ u v m : ℝ, u < x ∧ x < v ∧ m ≠ 0 ∧
        ∀ y ∈ Icc u v, f y - c = m * (y - x))
    {a b d e : ℝ} (hab : a < b) (hde : d < e)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (he1 : e ≤ 1)
    (hfa : a = 0 ∨ f a = c) (hfb : b = 1 ∨ f b = c)
    (hfd : d = 0 ∨ f d = c) (hfe : e = 1 ∨ f e = c)
    (hpos : ∀ y ∈ Ioo a b, c < f y) (hpos' : ∀ y ∈ Ioo d e, c < f y)
    (hne : (a, b) ≠ (d, e)) : Disjoint (Icc a b) (Icc d e) := by
  have aj4 {a b d e : ℝ} (hab : a < b) (hde : d < e)
      (ha : 0 ≤ a) (hb : b ≤ 1) (hfd : d = 0 ∨ f d = c)
      (hpos : ∀ y ∈ Ioo a b, c < f y) (hpos' : ∀ y ∈ Ioo d e, c < f y)
      (had : a < d) : b < d := by
    have hfd : f d = c := hfd.resolve_left (by intro h; linarith)
    by_contra h
    have hdb : d ≤ b := le_of_not_gt h
    rcases hdb.eq_or_lt with hdb | hdb
    · subst d
      exact acgd hab hde hpos hpos'
        (hreg b ⟨ha.trans hab.le, hb⟩ hfd)
    · have := hpos d ⟨had, hdb⟩
      linarith
  rcases lt_trichotomy a d with had | had | hda
  · exact disjoint_left.mpr (fun x hx hy =>
      (not_le_of_gt (aj4 hab hde ha0 hb1 hfd hpos hpos' had)) (hy.1.trans hx.2))
  · subst d
    have hbe : b = e := by
      rcases lt_trichotomy b e with hbe | hbe | heb
      · have hfb := hfb.resolve_left (by intro h; linarith)
        have := hpos' b ⟨hab, hbe⟩
        linarith
      · exact hbe
      · have hfe := hfe.resolve_left (by intro h; linarith)
        have := hpos e ⟨hde, heb⟩
        linarith
    exact (hne (Prod.ext rfl hbe)).elim
  · exact disjoint_left.mpr (fun x hx hy =>
      (not_le_of_gt (aj4 hde hab hd0 he1 hfa hpos' hpos hda)) (hx.1.trans hy.2))
theorem acgc {f : ℝ → ℝ}
    (hf : fF f (Icc 0 1)) {c : ℝ}
    (h0 : f 0 ≠ c) (h1 : f 1 ≠ c)
    (hfinite : {x ∈ Icc (0 : ℝ) 1 | f x = c}.Finite)
    (hreg : ∀ x ∈ Icc (0 : ℝ) 1, f x = c →
      ∃ u v m : ℝ, u < x ∧ x < v ∧ m ≠ 0 ∧
        ∀ y ∈ Icc u v, f y - c = m * (y - x)) :
    ∃ J : Finset (ℝ × ℝ),
      (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧
        (p.1 = 0 ∨ f p.1 = c) ∧ (p.2 = 1 ∨ f p.2 = c) ∧
        c ≤ f p.1 ∧ c ≤ f p.2 ∧ ∀ y ∈ Ioo p.1 p.2, c < f y) ∧
      (∀ p ∈ J, ∀ q ∈ J, p ≠ q → Disjoint (Icc p.1 p.2) (Icc q.1 q.2)) ∧
      {x ∈ Icc (0 : ℝ) 1 | c ≤ f x} = ⋃ p ∈ J, Icc p.1 p.2 := by
  classical
  let Z : Set ℝ := {0, 1} ∪ {x ∈ Icc (0 : ℝ) 1 | f x = c}
  have hZ : Z.Finite := (show ({0, 1} : Set ℝ).Finite by simp).union hfinite
  let P : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧
    (p.1 = 0 ∨ f p.1 = c) ∧ (p.2 = 1 ∨ f p.2 = c) ∧
    c ≤ f p.1 ∧ c ≤ f p.2 ∧ ∀ y ∈ Ioo p.1 p.2, c < f y}
  have hP : P.Finite := (hZ.prod hZ).subset (by
    rintro p ⟨ha, hab, hb, hfa, hfb, _⟩
    constructor
    · rcases hfa with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨⟨ha, hab.le.trans hb⟩, h⟩
    · rcases hfb with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨⟨ha.trans hab.le, hb⟩, h⟩)
  let J := hP.toFinset
  have hJ (p : ℝ × ℝ) (hp : p ∈ J) : p ∈ P := hP.mem_toFinset.mp hp
  have hclosed : IsClosed (⋃ p ∈ J, Icc p.1 p.2) :=
    (J.isCompact_biUnion (fun _ _ => isCompact_Icc)).isClosed
  have hcover : {x ∈ Ioo (0 : ℝ) 1 | c < f x} ⊆ ⋃ p ∈ J, Icc p.1 p.2 := by
    rintro x ⟨hx, hfx⟩
    obtain ⟨a, b, ha, hax, hxb, hb, hfa, hfb, hpa, hpb, hpos⟩ :=
      acgo hf hfinite hx hfx
    exact mem_iUnion₂.mpr ⟨(a, b), hP.mem_toFinset.mpr
      ⟨ha, hax.trans hxb, hb, hfa, hfb, hpa, hpb, hpos⟩, hax.le, hxb.le⟩
  refine ⟨J, hJ, ?_, ?_⟩
  · intro p hp q hq hne
    obtain ⟨ha, hab, hb, hfa, hfb, _, _, hpos⟩ := hJ p hp
    obtain ⟨hd, hde, he, hfd, hfe, _, _, hpos'⟩ := hJ q hq
    exact acgr hreg hab hde ha hb hd he
      hfa hfb hfd hfe hpos hpos' (by simpa only [Prod.mk.eta] using hne)
  · apply Subset.antisymm
    · exact (acgq hf h0 h1 hreg).trans
        (closure_minimal hcover hclosed)
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      obtain ⟨ha, hab, hb, _, _, hpa, hpb, hpos⟩ := hJ p hp
      refine ⟨⟨ha.trans hxp.1, hxp.2.trans hb⟩, ?_⟩
      rcases hxp.1.eq_or_lt with h | h
      · simpa only [h] using hpa
      · rcases hxp.2.eq_or_lt with h' | h'
        · simpa only [h'] using hpb
        · exact (hpos x ⟨h, h'⟩).le
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
private theorem ru3 {q : ℝ → V}
    (hq : fF q (Icc 0 1)) (hi : InjOn q (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ T : SimplicialComplex ℝ V, T.faces.Finite ∧ T.space = q '' Icc a b := by
  have hball : c8 ℝ (q '' Icc a b) {q a, q b} := by
    simpa only [image_pair] using (aa2 hab).aqT hq
      (fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩) hi
  obtain ⟨_, C, _, _, _, e, ⟨f, ⟨T, hT, hTs, _⟩, _⟩, _⟩ := hball
  exact ⟨T, hT, hTs⟩
theorem acdH
    {r q : ℝ → V} (hr : fF r (Icc 0 1))
    (hq : fF q (Icc 0 1)) (hi : InjOn q (Icc 0 1))
    {L u v R : ℝ} (hL : 0 < L) (hLu : L < u) (huv : u < v)
    (hvR : v < R) (hR : R < 1)
    (mo : ∀ x ∈ Ioo u v, 0 < (r x).2)
    (hleft : ∃ a b m : ℝ, 0 ≤ a ∧ a < u ∧ u < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, (r x).2 = m * (x - u))
    (hright : ∃ a b m : ℝ, 0 ≤ a ∧ a < v ∧ v < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, (r x).2 = m * (x - v))
    (nT : ∀ x ∈ Icc (0 : ℝ) 1 \ Ioo u v, q x = r x)
    (hflat : q '' Icc u v = segment ℝ (r u) (r v))
    {m n : ℝ} (hm : 0 < m) (hn : n < 0)
    (kqQ : ∀ x ∈ Icc L u, (r x).2 = m * (x - u))
    (kqR : ∀ x ∈ Icc v R, (r x).2 = n * (x - v))
    {U E : Set V} (hU : IsOpen U) (ddI : segment ℝ (r u) (r v) ⊆ U)
    (hE : IsClosed E) (iba : Disjoint (segment ℝ (r u) (r v)) E)
    (acH : ∀ x ∈ Icc (0 : ℝ) 1 \ Ioo L R, r x ∈ E) :
    ∃ (D : Set V) (H : I → V ≃ₜ V) (F Fi : (ℝ × V) → V),
      c8 V D (frontier D) ∧ D ⊆ U ∧
      H 0 = Homeomorph.refl V ∧
      Qg (fun z : I × V => H z.1 z.2) ∧
      Qg (fun z : I × V => (H z.1).symm z.2) ∧
      (∀ s : I, ∀ x : V, x ∉ interior D → H s x = x) ∧
      (∀ s : I, ∀ x ∈ E, H s x = x) ∧
      {x ∈ Icc (0 : ℝ) 1 | (H 1 (q x)).2 = 0} =
        {x ∈ Icc (0 : ℝ) 1 | (r x).2 = 0} \ {u, v} ∧
      (∀ s : I, ∀ x : V, F ((s : ℝ), x) = H s x) ∧
      (∀ s : I, ∀ x : V, Fi ((s : ℝ), x) = (H s).symm x) ∧
      (∀ K : SimplicialComplex ℝ V, K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space)) ∧
      ∃ l t : ℝ, L < l ∧ l < u ∧ v < t ∧ t < R ∧
        (∀ s : I, ∀ x ∈ Icc (0 : ℝ) 1 \ Ioo l t, H s (q x) = q x) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, (H 1 (q x)).2 = 0 →
          ∃ η : ℝ, 0 < η ∧ ∀ s : I, ∀ y ∈ Icc (0 : ℝ) 1,
            |y - x| < η → H s (q y) = r y := by
  let δ := min (u - L) (R - v)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hLu) (sub_pos.mpr hvR)
  obtain ⟨ε, l, t, C, hε, _, hl, hlu, hvt, ht, _, hC, hCU, _, az2,
      _, _, hql, hqt, _, hpos, _, _, kqS, kqT⟩ :=
    acdI hr hq hi huv hδ
      mo hleft hright nT hflat (hU.inter hE.isOpen_compl)
      (fun x hx => ⟨ddI hx, disjoint_left.mp iba hx⟩)
  have hLl : L < l := by have := min_le_left (u - L) (R - v); dsimp [δ] at kqS; linarith
  have htR : t < R := by have := min_le_right (u - L) (R - v); dsimp [δ] at kqT; linarith
  have hlt : l < t := hlu.trans (huv.trans hvt)
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨(hL.trans hLu).le, (huv.trans (hvR.trans hR)).le⟩
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨(hL.trans (hLu.trans huv)).le, (hvR.trans hR).le⟩
  have cph (x : ℝ) (hx : x ∈ Icc L u) : q x = r x :=
    nT x ⟨⟨hL.le.trans hx.1, hx.2.trans huI.2⟩, fun hh => (not_lt_of_ge hx.2) hh.1⟩
  have dhv (x : ℝ) (hx : x ∈ Icc v R) : q x = r x :=
    nT x ⟨⟨hvI.1.trans hx.1, hx.2.trans hR.le⟩, fun hh => (not_lt_of_ge hx.1) hh.2⟩
  have hml : m * (l - u) = -ε := by
    rw [← kqQ l ⟨hLl.le, hlu.le⟩, ← cph l ⟨hLl.le, hlu.le⟩]
    exact hql
  have hnt : n * (t - v) = -ε := by
    rw [← kqR t ⟨hvt.le, htR.le⟩, ← dhv t ⟨hvt.le, htR.le⟩]
    exact hqt
  obtain ⟨TL, hTL, hTLs⟩ := ru3 hq hi hL.le hLl (hlt.trans ht).le
  obtain ⟨TR, hTR, hTRs⟩ := ru3 hq hi (hl.trans hlt).le htR hR.le
  obtain ⟨T, hT, hTs⟩ := TL.a8k TR hTL hTR
  rw [hTLs, hTRs] at hTs
  have nW : ∀ x ∈ T.space, x.2 ≤ -ε := by
    intro x hx
    rw [hTs] at hx
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [cph s ⟨hs.1, hs.2.trans hlu.le⟩, kqQ s ⟨hs.1, hs.2.trans hlu.le⟩]
      nlinarith [hs.2]
    · rw [dhv s ⟨hvt.le.trans hs.1, hs.2⟩, kqR s ⟨hvt.le.trans hs.1, hs.2⟩]
      nlinarith [hs.1]
  have edW : ∀ x ∈ T.space, x.2 = -ε → x = q l ∨ x = q t := by
    intro x hx hz
    rw [hTs] at hx
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [cph s ⟨hs.1, hs.2.trans hlu.le⟩, kqQ s ⟨hs.1, hs.2.trans hlu.le⟩] at hz
      have he : s = l := by nlinarith
      exact Or.inl (congrArg q he)
    · rw [dhv s ⟨hvt.le.trans hs.1, hs.2⟩, kqR s ⟨hvt.le.trans hs.1, hs.2⟩] at hz
      have he : s = t := by nlinarith
      exact Or.inr (congrArg q he)
  have aVp : ∀ x ∈ Icc (0 : ℝ) 1 \ Icc l t, q x ∈ T.space ∪ E := by
    intro x hx
    by_cases nct : x ∉ Ioo L R
    · apply Or.inr
      rw [nT x ⟨hx.1, fun hh => nct ⟨hLu.trans hh.1, hh.2.trans hvR⟩⟩]
      exact acH x ⟨hx.1, nct⟩
    · have iJ : x ∈ Ioo L R := not_not.mp nct
      apply Or.inl
      rw [hTs]
      by_cases hxl : x < l
      · exact Or.inl (mem_image_of_mem q ⟨iJ.1.le, hxl.le⟩)
      · exact Or.inr (mem_image_of_mem q ⟨(lt_of_not_ge (fun hxt => hx.2 ⟨le_of_not_gt hxl, hxt⟩)).le,
          iJ.2.le⟩)
  obtain ⟨D, H, F, Fi, hD, hDU, hzero, hcont, ncr, hfix, hres, _, blA,
      hF, hFi, hPL⟩ := acdA hq hi hl.le hlt ht.le
    (neg_neg_of_pos hε) hql hqt hpos hC az2 hU
    (fun x hx => (hCU hx).1) hE
    (disjoint_left.mpr (fun x hx hxE => (hCU hx).2 hxE)) T hT nW edW aVp
  have abY (s : I) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1 \ Ioo l t) :
      H s (q x) = q x := by
    apply hres s (q x)
    by_cases he : x = l
    · apply Or.inl
      rw [he, hTs]
      exact Or.inl (mem_image_of_mem q ⟨hLl.le, le_rfl⟩)
    by_cases he' : x = t
    · apply Or.inl
      rw [he', hTs]
      exact Or.inr (mem_image_of_mem q ⟨le_rfl, htR.le⟩)
    exact aVp x ⟨hx.1, fun hh => hx.2
      ⟨lt_of_le_of_ne hh.1 (Ne.symm he), lt_of_le_of_ne hh.2 he'⟩⟩
  have hlocal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hz : (H 1 (q x)).2 = 0) :
      ∃ η : ℝ, 0 < η ∧ ∀ s : I, ∀ y ∈ Icc (0 : ℝ) 1,
        |y - x| < η → H s (q y) = r y := by
    have hout : x ∉ Icc l t := (blA.subset ⟨hx, hz⟩).2
    by_cases hxl : x < l
    · refine ⟨(l - x) / 2, by linarith, ?_⟩
      intro s y hy hdist
      have hyl : y < l := by have := (abs_lt.mp hdist).2; linarith
      rw [abY s y ⟨hy, fun hh => (not_lt_of_ge hyl.le) hh.1⟩]
      exact nT y ⟨hy, fun hh => (not_lt_of_ge (hyl.trans hlu).le) hh.1⟩
    · have htx : t < x := lt_of_not_ge (fun hxt => hout ⟨le_of_not_gt hxl, hxt⟩)
      refine ⟨(x - t) / 2, by linarith, ?_⟩
      intro s y hy hdist
      have hty : t < y := by have := (abs_lt.mp hdist).1; linarith
      rw [abY s y ⟨hy, fun hh => (not_lt_of_ge hty.le) hh.2⟩]
      exact nT y ⟨hy, fun hh => (not_lt_of_ge (hvt.trans hty).le) hh.2⟩
  refine ⟨D, H, F, Fi, hD, hDU, hzero, hcont, ncr, hfix,
    (fun s x hx => hres s x (Or.inr hx)), ?_, hF, hFi, hPL,
    l, t, hLl, hlu, hvt, htR, abY, hlocal⟩
  rw [blA]
  ext x
  constructor
  · rintro ⟨⟨hx, amE⟩, hout⟩
    have kqU : x ∉ Ioo u v := fun hh => hout ⟨hlu.le.trans hh.1.le, hh.2.le.trans hvt.le⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rwa [nT x ⟨hx, kqU⟩] at amE
    · rintro (rfl | rfl)
      · exact hout ⟨hlu.le, (huv.trans hvt).le⟩
      · exact hout ⟨(hlu.trans huv).le, hvt.le⟩
  · rintro ⟨⟨hx, amE⟩, rP⟩
    have kqU : x ∉ Ioo u v := fun hh => (mo x hh).ne' amE
    refine ⟨⟨hx, by rw [nT x ⟨hx, kqU⟩]; exact amE⟩, ?_⟩
    intro aJB
    by_cases hxu : x ≤ u
    · have he := kqQ x ⟨hLl.le.trans aJB.1, hxu⟩
      have hxe : x = u := by rw [amE] at he; nlinarith
      exact rP (Or.inl hxe)
    · have hvx : v ≤ x := le_of_not_gt (fun hxv => kqU ⟨lt_of_not_ge hxu, hxv⟩)
      have he := kqR x ⟨hvx, aJB.2.trans htR.le⟩
      have hxe : x = v := by rw [amE] at he; nlinarith
      exact rP (Or.inr hxe)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
def a6b {X : Type*} [Qc X]
    {B : Set X} (H : Ann ≃ₜ B) : Set X :=
  Subtype.val '' {x : B | -1 < depth 8 (H.symm x : ℝ × ℝ) ∧
    depth 8 (H.symm x : ℝ × ℝ) < 1}
theorem cM3 {X : Type*} [Qc X]
    {B : Set X} (H : Ann ≃ₜ B) : a6b H ⊆ B := by
  rintro x ⟨y, _, rfl⟩
  exact y.property
theorem gdJ {X : Type*} [Qc X]
    {B : Set X} (H : Ann ≃ₜ B) (x : B) :
    (x : X) ∈ a6b H ↔
      -1 < depth 8 (H.symm x : ℝ × ℝ) ∧ depth 8 (H.symm x : ℝ × ℝ) < 1 := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have heq : y = x := Subtype.ext hxy
    exact heq ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩
theorem accR {X : Type*} [Qc X]
    {B : Set X} (H : Ann ≃ₜ B) (z : Circle) :
    (H (aU1 z) : X) ∈ a6b H := by
  rw [gdJ, H.symm_apply_apply, gSM]
  have hd : depth 8 (aen 8 (by norm_num) (z, 0)) = 0 :=
    bpu                         (by norm_num) (by norm_num) z
  rw [hd]
  norm_num
theorem accQ
    {X V ι : Type*} [Qc X]
    [Qd V] [Qf ℝ V] [FiniteDimensional ℝ V]
    (e : ι → Qa X V)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {N B R : Set X} (H : Ann ≃ₜ B)
    (F : (ℝ × ℝ) → X) (hF : e5 e F Ann)
    (aos : ∀ x : Ann, F x = (H x : X))
    (hNB : N ⊆ B) (hBR : B ⊆ R)
    (ahb : ∀ x : N, -1 < depth 8 (H.symm ⟨x, hNB x.property⟩ : ℝ × ℝ) ∧
      depth 8 (H.symm ⟨x, hNB x.property⟩ : ℝ × ℝ) < 1)
    (gamma : C(Q2, N)) (hinj : Function.Injective gamma)
    (g : V2 → X) (hg : e5 e g Q2)
    (ag6 : ∀ x : Q2, g x = (gamma x : X))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map
        (((ContinuousMap.inclusion (hNB.trans hBR)).comp gamma).continuous))) ≠ 1) :
    ∃ q : Q2 ≃ₜ Circle,
      Nonempty (((ContinuousMap.inclusion hNB).comp gamma).Homotopy
        ((⟨H, H.continuous⟩ : C(Ann, B)).comp
          (aU1.comp ⟨q, q.continuous⟩))) := by
  let kqL : C(Q2, B) := (ContinuousMap.inclusion hNB).comp gamma
  have hiB : Function.Injective kqL := by
    intro x y h
    apply hinj
    exact Subtype.ext (congrArg (fun z : B => (z : X)) h)
  have heB : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map kqL.continuous)) ≠ 1 := by
    intro hn
    have h := congrArg
      (FundamentalGroup.map (ContinuousMap.inclusion hBR) (kqL ajf)) hn
    rw [map_one] at h
    exact anv h
  exact accT e lV H F hF aos
    kqL hiB g hg ag6 (fun x => ahb (gamma x)) heB
end PoincareMT.aY.dO
end
section
open Set Geometry Topology
namespace PoincareMT.aY.aqa
variable {E : Type*} [Qd E] [Qf ℝ E]
  {p : ℝ} [Fact (0 < p)]
theorem aGT.accF
    {K : SimplicialComplex ℝ E} (M : aGT p K)
    {r : ℝ} (hr : 0 < r) (oT : r < p / 2) :
    ∃ (h : (Qb p × Qb p) ≃ₜ K.space)
      (b : C(Qb p × Icc (-r) r, K.space)) (u : (ℝ × ℝ) → E),
      (∀ z : Square p, h (projection p z) = M.map z) ∧
      IsEmbedding b ∧
      (∀ z, b z = h (z.1, ((p / 2 + (z.2 : ℝ) : ℝ) : Qb p))) ∧
      IsOpen (b '' {z | (z.2 : ℝ) ∈ Ioo (-r) r}) ∧
      fF u (Icc (0 : ℝ) p ×ˢ Icc (-r) r) ∧
      (∀ s : Icc (0 : ℝ) p, ∀ t : Icc (-r) r,
        u ((s : ℝ), (t : ℝ)) = (b ((s : ℝ), t) : E)) ∧
      ∃ retract : C(K.space, Qb p), ∀ z, retract (b z) = z.1 := by
  classical
  obtain ⟨h, hval⟩ := ncd p M
  obtain ⟨v, hv, atL⟩ := M.d0s
  let b : C(Qb p × Icc (-r) r, K.space) :=
    ⟨fun z => h (z.1, ((p / 2 + (z.2 : ℝ) : ℝ) : AddCircle p)), by fun_prop⟩
  have hinj : Function.Injective b := by
    intro z w heq
    have hh := h.injective heq
    apply Prod.ext
    · exact congrArg (fun v : Qb p × Qb p => v.1) hh
    apply Subtype.ext
    have hnormal := congrArg Prod.snd hh
    have hz : p / 2 + (z.2 : ℝ) ∈ Ico (0 : ℝ) p := by
      constructor <;> linarith [z.2.property.1, z.2.property.2]
    have hw : p / 2 + (w.2 : ℝ) ∈ Ico (0 : ℝ) p := by
      constructor <;> linarith [w.2.property.1, w.2.property.2]
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show p / 2 + (z.2 : ℝ) ∈ Ico 0 (0 + p) by simpa using hz)
      (show p / 2 + (w.2 : ℝ) ∈ Ico 0 (0 + p) by simpa using hw)).mp hnormal
    linarith
  have hi : IsEmbedding b := (b.continuous.isClosedEmbedding hinj).isEmbedding
  have himage : b '' {z | (z.2 : ℝ) ∈ Ioo (-r) r} =
      h '' (univ ×ˢ (((↑) : ℝ → Qb p) '' Ioo (p / 2 - r) (p / 2 + r))) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z.1, ((p / 2 + (z.2 : ℝ) : ℝ) : Qb p)), ?_, rfl⟩
      exact ⟨mem_univ _, p / 2 + (z.2 : ℝ), by constructor <;> linarith [hz.1, hz.2], rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨_, v, hv, rfl⟩, rfl⟩
      let t : Icc (-r) r := ⟨v - p / 2, by constructor <;> linarith [hv.1, hv.2]⟩
      refine ⟨(s, t), ?_, ?_⟩
      · change v - p / 2 ∈ Ioo (-r) r
        constructor <;> linarith [hv.1, hv.2]
      · change h (s, ((p / 2 + (v - p / 2) : ℝ) : AddCircle p)) = h (s, (v : AddCircle p))
        rw [show p / 2 + (v - p / 2) = v by ring]
  have hopen : IsOpen (b '' {z | (z.2 : ℝ) ∈ Ioo (-r) r}) := by
    rw [himage]
    apply h.isOpenMap
    exact isOpen_univ.prod (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  let A : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) := ContinuousAffineMap.id ℝ (ℝ × ℝ) +
    ContinuousAffineMap.const ℝ (ℝ × ℝ) (0, p / 2)
  have hA (z : ℝ × ℝ) : A z = (z.1, p / 2 + z.2) := by
    ext <;> simp [A, add_comm]
  have hball := (aa2 (Fact.out : (0 : ℝ) < p)).prod
    (aa2 (by linarith : -r < r))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := hball
  have ha : fF A (Icc (0 : ℝ) p ×ˢ Icc (-r) r) := by
    rw [← hJs]
    exact (J.wY A).afb hJ
  have hmap : MapsTo A (Icc (0 : ℝ) p ×ˢ Icc (-r) r) (aMN p) := by
    intro z hz
    rw [hA]
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  refine ⟨h, b, v ∘ A, hval, hi, fun _ => rfl, hopen, hv.comp ha hmap, ?_,
    ⟨fun x => (h.symm x).1, h.symm.continuous.fst⟩, ?_⟩
  · intro s t
    let z : Square p := (s, ⟨p / 2 + (t : ℝ), by
      constructor <;> linarith [t.property.1, t.property.2]⟩)
    change v (A ((s : ℝ), (t : ℝ))) = (h (projection p z) : E)
    rw [hA, hval]
    exact atL z
  · intro z
    exact congrArg Prod.fst (h.symm_apply_apply _)
end PoincareMT.aY.aqa
end
section
open Set
namespace amA.cMM
variable {X : Type*} [Qc X] {S : Set X} (C : cMM S)
noncomputable def cpO : S × Ioo (-1 : ℝ) 1 → C.cxb := fun z =>
  if 0 ≤ (z.2 : ℝ) then C.duJ (dZJ z)
  else C.eDT (dhx z)
theorem abrX : Qg C.cpO := by
  apply continuous_if_le continuous_const (continuous_subtype_val.comp continuous_snd)
    (C.klH.continuous.comp abrY).continuousOn
    (C.klI.continuous.comp abrZ).continuousOn
  intro z hz
  change C.duJ (dZJ z) = C.eDT (dhx z)
  rw [abr0 z hz.symm, abr1 z hz.symm]
  apply Subtype.ext
  rw [C.klG, C.mZ8]
theorem m0h (z : S × Ico (0 : ℝ) 1) :
    C.cpO (duK z) = C.duJ z := by
  have hz : 0 ≤ ((duK z).2 : ℝ) := z.2.property.1
  rw [cpO, if_pos hz, abr2]
theorem rc8 (s : S) : (C.cpO (aT1 s) : X) = (s : X) := by
  rw [← rc9, C.m0h]
  exact C.klG s
theorem m0i (z : S × Ico (0 : ℝ) 1) :
    C.cpO (cWq z) = C.eDT z := by
  by_cases hz0 : (z.2 : ℝ) = 0
  · have cbq : z = aeM z.1 := Prod.ext rfl (Subtype.ext hz0)
    have abr3 : cWq z = aT1 z.1 := by
      rw [cbq, rda]
      rfl
    apply Subtype.ext
    rw [abr3, C.rc8, cbq, C.mZ8]
    rfl
  · have hz : ¬0 ≤ ((cWq z).2 : ℝ) := by
      change ¬0 ≤ -(z.2 : ℝ)
      have hpos : 0 < (z.2 : ℝ) := lt_of_le_of_ne z.2.property.1 (Ne.symm hz0)
      linarith
    rw [cpO, if_neg hz, abr4]
theorem abr5 (u v : S × Ico (0 : ℝ) 1)
    (h : C.duJ u = C.eDT v) :
    ∃ s : S, u = aeM s ∧ v = aeM s := by
  have hp : (C.duJ u : X) ∈ C.dZF :=
    (C.fwE u).property
  have hm : (C.duJ u : X) ∈ C.dZG := by
    rw [h]
    exact (C.fwF v).property
  let s : S := ⟨C.duJ u, C.abrp.subset ⟨hp, hm⟩⟩
  have heq : C.duJ u = C.duJ (aeM s) :=
    Subtype.ext (C.klG s).symm
  have hb : C.duJ (aeM s) = C.eDT (aeM s) := by
    apply Subtype.ext
    rw [C.klG, C.mZ8]
  exact ⟨s, C.klH.injective heq,
    C.klI.injective (h.symm.trans (heq.trans hb))⟩
theorem abr6 : Function.Injective C.cpO := by
  have mD (a b : S × Ioo (-1 : ℝ) 1) (ha : 0 ≤ (a.2 : ℝ))
      (hb : (b.2 : ℝ) ≤ 0)
      (heq : C.duJ (dZJ a) = C.eDT (dhx b)) :
      a = b := by
    obtain ⟨s, hpa, hmb⟩ := C.abr5 _ _ heq
    calc
      a = duK (dZJ a) :=
        (klM a ha).symm
      _ = duK (aeM s) := congrArg duK hpa
      _ = cWq (aeM s) := by
        rw [rc9, rda]
      _ = cWq (dhx b) := congrArg cWq hmb.symm
      _ = b := iV1 b hb
  intro a b h
  by_cases ha : 0 ≤ (a.2 : ℝ)
  · by_cases hb : 0 ≤ (b.2 : ℝ)
    · simp only [cpO, if_pos ha, if_pos hb] at h
      have heq := C.klH.injective h
      have hin := congrArg duK heq
      simpa only [klM a ha,
        klM b hb] using hin
    · simp only [cpO, if_pos ha, if_neg hb] at h
      exact mD a b ha (le_of_lt (lt_of_not_ge hb)) h
  · by_cases hb : 0 ≤ (b.2 : ℝ)
    · simp only [cpO, if_neg ha, if_pos hb] at h
      exact (mD b a hb (le_of_lt (lt_of_not_ge ha)) h.symm).symm
    · simp only [cpO, if_neg ha, if_neg hb] at h
      have heq := C.klI.injective h
      have hin := congrArg cWq heq
      simpa only [iV1 a (le_of_lt (lt_of_not_ge ha)),
        iV1 b (le_of_lt (lt_of_not_ge hb))] using hin
theorem abr7 : Function.Surjective C.cpO := by
  intro y
  rcases y.property with hp | hm
  · let yp : C.dZF := ⟨y.val, hp⟩
    refine ⟨duK (C.fwE.symm yp), ?_⟩
    rw [C.m0h]
    apply Subtype.ext
    change (C.fwE (C.fwE.symm yp) : X) = y.val
    exact congrArg Subtype.val (C.fwE.apply_symm_apply yp)
  · let ym : C.dZG := ⟨y.val, hm⟩
    refine ⟨cWq (C.fwF.symm ym), ?_⟩
    rw [C.m0i]
    apply Subtype.ext
    change (C.fwF (C.fwF.symm ym) : X) = y.val
    exact congrArg Subtype.val (C.fwF.apply_symm_apply ym)
theorem abr8 (F : Set (S × Ioo (-1 : ℝ) 1)) :
    C.cpO '' F =
      C.duJ '' (duK ⁻¹' F) ∪
      C.eDT '' (cWq ⁻¹' F) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases ht : 0 ≤ (z.2 : ℝ)
    · refine Or.inl ⟨dZJ z, ?_, ?_⟩
      · change duK (dZJ z) ∈ F
        rwa [klM z ht]
      · rw [cpO, if_pos ht]
    · refine Or.inr ⟨dhx z, ?_, ?_⟩
      · change cWq (dhx z) ∈ F
        rwa [iV1 z (le_of_lt (lt_of_not_ge ht))]
      · rw [cpO, if_neg ht]
  · rintro (hy | hy)
    · rcases hy with ⟨z, hz, heq⟩
      refine ⟨duK z, hz, ?_⟩
      rw [C.m0h]
      exact heq
    · rcases hy with ⟨z, hz, heq⟩
      refine ⟨cWq z, hz, ?_⟩
      rw [C.m0i]
      exact heq
theorem abr9 : IsClosedMap C.cpO := by
  intro F hF
  rw [C.abr8]
  exact (C.klH.isClosedMap _
    (hF.preimage absa)).union
      (C.klI.isClosedMap _
        (hF.preimage absb))
noncomputable def cMN : (S × Ioo (-1 : ℝ) 1) ≃ₜ C.cxb :=
  (Equiv.ofBijective C.cpO
    ⟨C.abr6, C.abr7⟩).toHomeomorphOfContinuousClosed
      C.abrX C.abr9
theorem ga5 (s : S) :
    (C.cMN (aT1 s) : X) = (s : X) := C.rc8 s
end amA.cMM
end
section
open Set Metric
namespace PoincareMT.aY
theorem abHX
    {E F : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qc F]
    {K : Set F} (hK : Qh K) {U N : Set (E × F)}
    (hU : IsOpen U) (hN : IsOpen N)
    (hsource : closedBall (0 : E) 1 ×ˢ K ⊆ U)
    (fq : sphere (0 : E) 1 ×ˢ K ⊆ N) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ball (0 : E) b ×ˢ K ⊆ U ∧
      {x : E | a < ‖x‖ ∧ ‖x‖ < b} ×ˢ K ⊆ N ∩ U := by
  let C : Set (E × F) := closedBall (0 : E) 2 ×ˢ K
  let B : Set ℝ := (fun x : E × F => ‖x.1‖) '' (C \ (N ∩ U))
  have hC : Qh C := (isCompact_closedBall (0 : E) 2).prod hK
  have hB : Qh B :=
    (hC.diff (hN.inter hU)).image continuous_fst.norm
  have hone : (1 : ℝ) ∈ Bᶜ := by
    rintro ⟨x, hx, he⟩
    have bTG : ‖x.1‖ = 1 := he
    exact hx.2 ⟨fq ⟨by simpa only [mem_sphere, dist_zero_right] using bTG, hx.1.2⟩,
      hsource ⟨mem_closedBall_zero_iff.mpr bTG.le, hx.1.2⟩⟩
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.mp hB.isClosed.isOpen_compl 1 hone
  let δ := min (ε / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have aqE : δ ≤ 1 / 2 := min_le_right _ _
  have sW : {x : E | 1 - δ < ‖x‖ ∧ ‖x‖ < 1 + δ} ×ˢ K ⊆ N ∩ U := by
    intro x hx
    by_contra hout
    have hxC : x ∈ C :=
      ⟨mem_closedBall_zero_iff.mpr (by linarith [hx.1.2]), hx.2⟩
    have hxB : ‖x.1‖ ∈ B := ⟨x, ⟨hxC, hout⟩, rfl⟩
    have hdist : ‖x.1‖ ∈ ball (1 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    exact hεB hdist hxB
  refine ⟨1 - δ, 1 + δ, by linarith, by linarith, by linarith, ?_, sW⟩
  intro x hx
  have hxnorm : ‖x.1‖ < 1 + δ := mem_ball_zero_iff.mp hx.1
  by_cases cQ : ‖x.1‖ ≤ 1
  · exact hsource ⟨mem_closedBall_zero_iff.mpr cQ, hx.2⟩
  · exact (sW ⟨⟨by linarith, hxnorm⟩, hx.2⟩).2
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
theorem cdk.iWM
    (C : cdk T c) (h3 : Module.finrank ℝ E = 3)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1) :
    Nonempty (dZV T C) := by
  classical
  obtain ⟨F⟩ := C.iWt h3 kZ
  let S := {s : Finset E // s ∈ T.disk.faces ∧ 2 ≤ s.card}
  have aiE (s : S) : ∃ P : knn C s,
      (∀ t ∈ T.disk.faces, t.card = 3 → (s : Finset E) ⊆ t →
        ∀ x ∈ T.apH t ×ˢ I, P.map x = F.map t x.2) ∧
      ((s : Finset E).card = 2 → (s : Finset E) ∈ T.boundary.faces →
        (fun t : ℝ => P.map ((s : Finset E).centroid ℝ id, t)) '' I =
          T.ad3 s ∩ frontier R) := by
    have hbound := T.cE2 s.property.1
    by_cases hc : (s : Finset E).card = 2
    · obtain ⟨P, hP, hPF⟩ := F.ft4 h3 kZ s.property.1 hc
      exact ⟨P, hP, fun _ => hPF⟩
    · have hsc : (s : Finset E).card = 3 := by omega
      obtain ⟨P, hP⟩ := F.iWz kZ s.property.1 hsc
      refine ⟨P, ?_, fun h => False.elim (hc h)⟩
      intro t _ htc hst x _
      have he : (s : Finset E) = t := Finset.eq_of_subset_of_card_le hst (by omega)
      exact (hP x).trans (congrArg (fun v : Finset E => F.map v x.2) he)
  choose P htri cW using aiE
  let g : Finset E → E × ℝ → E := fun s =>
    if h : s ∈ T.disk.faces ∧ 2 ≤ s.card then (P ⟨s, h⟩).map else fun _ => 0
  have hval (s : S) : g s = (P s).map := by
    simp only [g, dif_pos s.property]
    rfl
  have arT {s t : Finset E} (hs : s ∈ T.disk.faces) (hsc : 2 ≤ s.card)
      (ht : t ∈ T.disk.faces) (hst : s ⊆ t) :
      EqOn (g s) (g t) (T.apH t ×ˢ I) := by
    have htc : 2 ≤ t.card := hsc.trans (Finset.card_le_card hst)
    by_cases he : s = t
    · subst t
      exact fun _ _ => rfl
    · have hc3 : t.card = 3 := by
        have hstrict := Finset.card_lt_card (hst.ssubset_of_ne he)
        have hbound := T.cE2 ht
        omega
      intro x hx
      rw [hval ⟨s, hs, hsc⟩, hval ⟨t, ht, htc⟩]
      exact (htri ⟨s, hs, hsc⟩ t ht hc3 hst x hx).trans
        (htri ⟨t, ht, htc⟩ t ht hc3 Subset.rfl x hx).symm
  have fwV (s t : Finset E) :
      T.apH s ∩ T.apH t = T.apH (s ∪ t) := by
    change (T.ad3 s ∩ D) ∩ (T.ad3 t ∩ D) = T.ad3 (s ∪ t) ∩ D
    rw [← T.duU]
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩
  have hempty {s t : Finset E} (hs : s ∈ T.disk.faces) (ht : t ∈ T.disk.faces)
      (hu : s ∪ t ∉ T.disk.faces) : T.ad3 (s ∪ t) = ∅ := by
    apply T.gbY
      ((T.disk.nonempty_of_mem_faces hs).mono Finset.subset_union_left) ?_ hu
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact T.disk.ala hs hx
    · exact T.disk.ala ht hx
  have fwW {s t : Finset E} (hs : s ∈ T.disk.faces) (ht : t ∈ T.disk.faces)
      (hu : s ∪ t ∉ T.disk.faces) : T.apH (s ∪ t) = ∅ := by
    change T.ad3 (s ∪ t) ∩ D = ∅
    rw [hempty hs ht hu, empty_inter]
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).afd
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).injective
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).image_eq
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).central
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).proper
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).rim
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).positive
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).negative
  · intro s hs hc t ht hst x hx
    exact arT hs hc ht hst hx
  · intro s hs hsc t ht htc x hx
    have hxU : x ∈ T.apH (s ∪ t) ×ˢ I :=
      ⟨(fwV s t).subset hx.1, hx.2⟩
    by_cases hu : s ∪ t ∈ T.disk.faces
    · exact (arT hs hsc hu Finset.subset_union_left hxU).trans
        (arT ht htc hu Finset.subset_union_right hxU).symm
    · exact False.elim ((fwW hs ht hu).subset hxU.1)
  · intro s hs hsc t ht htc
    rw [fwV, T.duU]
    by_cases hu : s ∪ t ∈ T.disk.faces
    · have huc : 2 ≤ (s ∪ t).card :=
        hsc.trans (Finset.card_le_card Finset.subset_union_left)
      calc
        g s '' (T.apH (s ∪ t) ×ˢ I) =
            g (s ∪ t) '' (T.apH (s ∪ t) ×ˢ I) :=
          image_congr (arT hs hsc hu Finset.subset_union_left)
        _ = T.ad3 (s ∪ t) := by
          rw [hval ⟨s ∪ t, hu, huc⟩]
          exact (P ⟨s ∪ t, hu, huc⟩).image_eq
    · rw [fwW hs ht hu, empty_prod, image_empty, hempty hs ht hu]
  · intro s hs hc hsF
    have hsc : 2 ≤ s.card := by omega
    rw [hval ⟨s, hs, hsc⟩]
    exact cW ⟨s, hs, hsc⟩ hc hsF
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "M" => (ℝ × (Fin 2 → ℝ))
variable {X : Type*} [Qc X]
private theorem knN
    (c d : Qa X V3)
    (h : c.symm.trans d ∈ jz V3)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    (c.restrOpen U hU).symm.trans (d.restrOpen V hV) ∈ jz V3 := by
  apply (amL _).mpr
  exact ((amL _).mp h).mono
    ((c.restrOpen U hU).symm.trans (d.restrOpen V hV)).open_source
    (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
private theorem m5e
    (c d : Qa X V3)
    (h : c.symm.trans d ∈ jz V3)
    {U : Set X} (hU : IsOpen U) :
    (c.restrOpen U hU).symm.trans d ∈ jz V3 := by
  apply (amL _).mpr
  exact ((amL _).mp h).mono
    ((c.restrOpen U hU).symm.trans d).open_source (fun _ hx => ⟨hx.1.1, hx.2⟩)
private theorem gcg
    {c d : Qa X V3}
    (h : c.symm.trans d ∈ jz V3) :
    d.symm.trans c ∈ jz V3 := by
  simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm] using (jz V3).symm h
private theorem m5f
    (c d : Qa X V3) (h : Disjoint c.source d.source) :
    c.symm.trans d ∈ jz V3 := by
  apply (amL _).mpr
  apply k7.locality
  intro p hp
  exact False.elim (Set.disjoint_left.mp h (c.map_target hp.1) hp.2)
theorem rjn
    {Y : Set X} [Nonempty Y] (hY : IsOpen Y)
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph Y V3) {K S : Set Y}
    (hKD : j3 e K) (s : oG e S)
    {H D : Set X} (d : κ → OpenPartialHomeomorph X V3) (hd : j3 d H)
    (hD : IsClosed D) (cW : frontier D = (Subtype.val : Y → X) '' S)
    (hSK : S ⊆ frontier K) {N : Set Y} (hN : IsOpen N) (hSN : S ⊆ N)
    (hlocal : ∀ y ∈ N, (y : X) ∈ D ↔ y ∉ interior K)
    (hball : aPk V3 D ((Subtype.val : Y → X) '' S))
    {V O : Set X} (hV : IsOpen V) (hO : IsOpen O) (hDV : D ⊆ V)
    (hVO : Disjoint V O) (fq : frontier H ⊆ O)
    (m4M : H \ D ⊆ Y) (o9 : Hᶜ ⊆ O) :
    let j : OpenPartialHomeomorph Y X :=
      hY.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Y → X)
    (∀ i l, (j.symm.trans (e i)).symm.trans ((d l).restrOpen O hO) ∈
      jz V3) →
    ∃ charts : Set (OpenPartialHomeomorph X V3),
      j3 (fun c : charts => (c : OpenPartialHomeomorph X V3)) H ∧
      (∀ i, (j.symm.trans (e i)).restrOpen Dᶜ hD.isOpen_compl ∈ charts) ∧
      ∀ l, (d l).restrOpen O hO ∈ charts := by
  classical
  dsimp only
  let j : OpenPartialHomeomorph Y X :=
    hY.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Y → X)
  have hjs : j.source = univ := rfl
  have hj (y : Y) : y ∈ j.source := by rw [hjs]; exact mem_univ y
  let ew : ι → OpenPartialHomeomorph X V3 := fun i => j.symm.trans (e i)
  let outer : κ → OpenPartialHomeomorph X V3 := fun l => (d l).restrOpen O hO
  intro ad6
  have rj2 (i : ι) : (ew i).source = (Subtype.val : Y → X) '' (e i).source := by
    ext x
    constructor
    · intro hx
      exact ⟨j.symm x, hx.2, j.right_inv hx.1⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨j.map_source (hj y), ?_⟩
      change j.symm (j y) ∈ (e i).source
      rw [j.left_inv (hj y)]
      exact hy
  have abJE (i : ι) (y : Y) : ew i y = e i y := by
    change e i (j.symm (j y)) = e i y
    rw [j.left_inv (hj y)]
  have hew (i l : ι) : (ew i).symm.trans (ew l) ∈ jz V3 := by
    apply OpenPartialHomeomorph.iYS
      (Subtype.val : Y → X) Subtype.val_injective (e i) (e l) (hKD.compatible i l)
      (ContinuousAffineEquiv.refl ℝ V3) (ContinuousAffineEquiv.refl ℝ V3) (ew i) (ew l)
    · intro p hp
      exact ⟨hp.1, rfl⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := (rj2 l).subset hx
      exact ⟨y, hy, rfl, abJE l y⟩
  obtain ⟨sw, _, _⟩ := s.abJF hY
  let sD : oG ew (frontier D) := {
    parametrization := sw.parametrization.trans (Homeomorph.setCongr cW.symm)
    map := sw.map
    map_eq := sw.map_eq
    afd := sw.afd }
  have abJG : aPk V3 D (frontier D) := by rw [cW]; exact hball
  obtain ⟨phi, U, g, _, abJH, _, hU, ag6, _, aLD, hgS⟩ :=
    abHY abJG sD.parametrization
  obtain ⟨C, hCs, _, aMK, _⟩ :=
    abJI phi rfl abJH
  have hg (p : frontier D × Ico (0 : ℝ) (1 / 8)) : ((g p : D) : X) ∈ D :=
    (g p : D).property
  have hCg (p : frontier D × Ico (0 : ℝ) (1 / 8)) : C ((g p : D) : X) =
      cjm ((sD.parametrization.symm p.1 : V3), (p.2 : ℝ)) := by
    rw [aMK]
    exact ag6 p
  choose B a c hB bmz azf a6y kNR using
    fun y : S => hKD.abJJ hY hD y
      (hSK y.property) N hN (hSN y.property) hlocal (by norm_num : (0 : ℝ) < 1 / 8)
      hU g aLD hgS
  let q : M ≃ᴬ[ℝ] V3 := (Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)).toContinuousAffineEquiv
  let iYT : S → OpenPartialHomeomorph X V3 :=
    fun y => (c y).chart.transHomeomorph q.toHomeomorph
  let cap : S → OpenPartialHomeomorph X V3 := fun y => (iYT y).restrOpen V hV
  let old : ι → OpenPartialHomeomorph X V3 :=
    fun i => (ew i).restrOpen Dᶜ hD.isOpen_compl
  have aiA (y : S) (i : ι) : (ew i).symm.trans
      ((c y).original.transHomeomorph (a y).symm.toHomeomorph) ∈
        jz V3 := by
    apply OpenPartialHomeomorph.iYS
      (Subtype.val : Y → X) Subtype.val_injective (e i) (B y) (hB y i)
      (ContinuousAffineEquiv.refl ℝ V3) (ContinuousAffineEquiv.refl ℝ V3) (ew i)
      ((c y).original.transHomeomorph (a y).symm.toHomeomorph)
    · intro p hp
      exact ⟨hp.1, rfl⟩
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := (bmz y).subset hx
      refine ⟨z, hz.1, rfl, ?_⟩
      change (a y).symm ((c y).original z) = B y z
      rw [azf y z hz, (a y).symm_apply_apply]
  have rj3 (y : S) (i : ι) : (cap y).symm.trans (old i) ∈
      jz V3 :=
    m5e (iYT y) (old i)
      ((c y).abJK (a y).symm q (ew i)
        (gcg (aiA y i)) hD hg) hV
  have daI (y : S) : (cap y).symm.trans C ∈ jz V3 :=
    m5e (iYT y) C
      ((c y).abI3 sD (a y).symm q C (aiA y) hg hCs hCg) hV
  have abJL (y z : S) : (cap y).symm.trans (cap z) ∈ jz V3 :=
    knN (iYT y) (iYT z)
      (hKD.abJM g (c y) (c z) (B y) (B z)
        (hB y) (hB z) (a y) (a z) (a6y y) (bmz z) (azf z) q) hV hV
  have abJN (i l : ι) : (old i).symm.trans (old l) ∈ jz V3 :=
    knN (ew i) (ew l) (hew i l) hD.isOpen_compl hD.isOpen_compl
  have rj4 (i : ι) (l : κ) : (old i).symm.trans (outer l) ∈
      jz V3 :=
    m5e (ew i) (outer l) (ad6 i l) hD.isOpen_compl
  have abJO (i l : κ) : (outer i).symm.trans (outer l) ∈
      jz V3 :=
    knN (d i) (d l) (hd.compatible i l) hO hO
  have rj5 (i : ι) : (old i).symm.trans C ∈ jz V3 := by
    apply m5f
    apply Set.disjoint_left.mpr
    intro x hx hxC
    exact hx.2 (interior_subset (hCs.subset hxC))
  have rj6 (y : S) (l : κ) : (cap y).symm.trans (outer l) ∈
      jz V3 := by
    apply m5f
    exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hVO hx.2 hy.2)
  have daO (l : κ) : C.symm.trans (outer l) ∈ jz V3 := by
    apply m5f
    exact Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp hVO (hDV (interior_subset (hCs.subset hx))) hy.2)
  let f : (ι ⊕ S ⊕ Unit ⊕ κ) → OpenPartialHomeomorph X V3 :=
    Sum.elim old (Sum.elim cap (Sum.elim (fun _ => C) outer))
  have hf (i l : ι ⊕ S ⊕ Unit ⊕ κ) : (f i).symm.trans (f l) ∈
      jz V3 := by
    rcases i with i | i | i | i <;> rcases l with l | l | l | l
    · exact abJN i l
    · exact gcg (rj3 l i)
    · exact rj5 i
    · exact rj4 i l
    · exact rj3 i l
    · exact abJL i l
    · exact daI i
    · exact rj6 i l
    · exact gcg (rj5 l)
    · exact gcg (daI l)
    · exact C.kip
    · exact daO l
    · exact gcg (rj4 l i)
    · exact gcg (rj6 l i)
    · exact gcg (daO i)
    · exact abJO i l
  let charts : Set (OpenPartialHomeomorph X V3) := range f
  have rj7 (i : ι) : old i ∈ charts := ⟨Sum.inl i, rfl⟩
  have abJP (y : S) : cap y ∈ charts := ⟨Sum.inr (Sum.inl y), rfl⟩
  have jB6 : C ∈ charts := ⟨Sum.inr (Sum.inr (Sum.inl ())), rfl⟩
  have m5g (l : κ) : outer l ∈ charts := ⟨Sum.inr (Sum.inr (Sum.inr l)), rfl⟩
  have abp (c d : charts) : (c : OpenPartialHomeomorph X V3).symm.trans d ∈
      jz V3 := by
    obtain ⟨i, hi⟩ := c.property
    obtain ⟨l, hl⟩ := d.property
    simpa only [hi, hl] using hf i l
  refine ⟨charts, ⟨?_, abp, hd.closed, ?_⟩, rj7, m5g⟩
  · intro x
    by_cases hxH : x ∈ H
    · by_cases hxD : x ∈ D
      · by_cases hxi : x ∈ interior D
        · exact ⟨⟨C, jB6⟩, hCs.symm.subset hxi⟩
        · have hxf : x ∈ frontier D := hD.frontier_eq.symm.subset ⟨hxD, hxi⟩
          obtain ⟨y, hy, rfl⟩ := cW.subset hxf
          exact ⟨⟨cap ⟨y, hy⟩, abJP ⟨y, hy⟩⟩, kNR ⟨y, hy⟩, hDV hxD⟩
      · let y : Y := ⟨x, m4M ⟨hxH, hxD⟩⟩
        obtain ⟨i, hi⟩ := hKD.cover y
        exact ⟨⟨old i, rj7 i⟩, (rj2 i).symm.subset ⟨y, hi, rfl⟩, hxD⟩
    · obtain ⟨l, hl⟩ := hd.cover x
      exact ⟨⟨outer l, m5g l⟩, hl, o9 hxH⟩
  · intro x hx
    obtain ⟨ell, v, B0, hv, m5h, hzero, hB0, kF⟩ := hd.halfspace x hx
    refine ⟨ell, v, B0.restrOpen O hO, hv, ⟨m5h, fq hx⟩, hzero, ?_, ?_⟩
    · intro c0
      apply iOk outer
      · intro y hy
        obtain ⟨l, hl⟩ := hd.cover y
        exact ⟨l, hl, hy.2.2⟩
      · intro l
        exact abp ⟨outer l, m5g l⟩ c0
      · intro l
        exact knN (d l) B0 (hB0 l) hO hO
    · intro y hy
      exact kF y hy.1
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "V3" => (Fin 3 → ℝ)
private theorem abOd {R : Set V3}
    (hR : IsClosed R) (hreg : closure (interior R) = R)
    (e : frontier R ≃ₜ frontier atW) (he : e.f8) :
    j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R := by
  have htri := he
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := htri
  have hlocal (x : frontier R) : ∃ d q : Set V3,
      c8 (ℝ × ℝ) d q ∧ d ⊆ frontier R ∧ (x : V3) ∈ d \ q ∧
        IsOpen ((Subtype.val : frontier R → V3) ⁻¹' (d \ q)) := by
    obtain ⟨D, Q, hD, hDS, kno, hopen⟩ :=
      abGv (e x).property
    have hcopy := he
    obtain ⟨f, _, hf⟩ := hcopy
    let d := frontier R ∩ f ⁻¹' D
    let q := frontier R ∩ f ⁻¹' Q
    have hd : c8 (ℝ × ℝ) d q := he.dHT hD hDS hf
    have hx : (x : V3) ∈ d \ q := by
      refine ⟨⟨x.property, ?_⟩, ?_⟩
      · change f x ∈ D
        rw [← hf]
        exact kno.1
      · intro hxq
        apply kno.2
        rw [hf x]
        exact hxq.2
    refine ⟨d, q, hd, inter_subset_left, hx, ?_⟩
    have heq : (Subtype.val : frontier R → V3) ⁻¹' (d \ q) =
        e ⁻¹' ((Subtype.val : frontier atW → W) ⁻¹' (D \ Q)) := by
      ext y
      change (((y : V3) ∈ frontier R ∧ f y ∈ D) ∧
        ¬ ((y : V3) ∈ frontier R ∧ f y ∈ Q)) ↔
        ((e y : W) ∈ D ∧ (e y : W) ∉ Q)
      simp only [y.property, true_and, hf]
    rw [heq]
    exact hopen.preimage e.continuous
  apply rlq hR hreg K hK hKs
  rw [hKs]
  exact hlocal
theorem riT
    (a : W ≃ᴬ[ℝ] V3) {B T : Set W}
    (hB : IsClosed B) (bLL : closure (interior B) = B) (hBL : B ⊆ aoP)
    (hT : IsClosed T) (cW : frontier B = T ∪ aV2)
    (kS : B ∩ frontier aoP = aV2)
    (apy : T ∩ frontier aoP = bc7)
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x) :
    Qh (a '' aCJ B) ∧
      j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph)
        (a '' aCJ B) := by
  obtain ⟨abOe, m6o, fwN⟩ :=
    iYM hB bLL hBL hT cW kS apy
  obtain ⟨e, he, _, _⟩ := rjR tau kB apy hfix
  let ea := a.toHomeomorph.image (T ∪ cE4)
  have hea : ea.f8 := by
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := he.symm
    exact ⟨a, ⟨K, hK, hKs, K.wY a.toContinuousAffineMap⟩,
      fun _ => rfl⟩
  have himage : a '' (T ∪ cE4) = frontier (a '' aCJ B) := by
    rw [← fwN]
    exact a.toHomeomorph.image_frontier _
  let H := (e.trans ea).trans (Homeomorph.setCongr himage)
  have hH : H.f8 := by
    obtain ⟨f, hf, hfeq⟩ := he.trans hea
    exact ⟨f, hf, hfeq⟩
  have rlA : Qh (a '' aCJ B) := abOe.image a.continuous
  refine ⟨rlA, abOd rlA.isClosed ?_ H.symm hH.symm⟩
  change closure (interior (a.toHomeomorph '' aCJ B)) =
    a.toHomeomorph '' aCJ B
  rw [← a.toHomeomorph.image_interior, ← a.toHomeomorph.image_closure, m6o]
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
noncomputable def aK4 (p : V2 × ℝ) : W :=
  (p.1 0, -((7 / 4 : ℝ), (7 / 4 : ℝ)) +
    wZ.aen (7 / 2) (by norm_num)
      (((p.2 : ℝ) : Qb (4 * (7 / 2 : ℝ))), -p.1 1 / 4))
private theorem rly :
    ∃ P : Qa (ℝ × ℝ) (ℝ × ℝ),
      P.source = Ioo (-7) 7 ×ˢ Ioo (-(1 / 2)) (1 / 2) ∧
      P ∈ jz (ℝ × ℝ) ∧
      (∀ p : ℝ × ℝ, P p = -((7 / 4 : ℝ), (7 / 4 : ℝ)) +
        wZ.aen (7 / 2) (by norm_num)
          (((p.1 : ℝ) : Qb (4 * (7 / 2 : ℝ))), p.2)) ∧
      (∀ p ∈ P.source, ‖P p‖ = 7 / 4 - p.2) ∧
      ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), P (0, t) = (t - 7 / 4, t - 7 / 4) := by
  let : Fact (0 < 4 * (7 / 2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨e, heS, heval, cdb⟩ := wZ.iSx
    (by norm_num : (0 : ℝ) < 7 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : 4 * (1 / 2 : ℝ) < 7 / 2)
  let C := (AddCircle.openPartialHomeomorphCoe (4 * (7 / 2 : ℝ)) (-7)).prod
    (OpenPartialHomeomorph.refl ℝ)
  let a : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-((7 / 4 : ℝ), (7 / 4 : ℝ)))
  let P := (C.trans e).transHomeomorph a.toHomeomorph
  have hsource : P.source = Ioo (-7) 7 ×ˢ Ioo (-(1 / 2)) (1 / 2) := by
    ext p
    change (p ∈ C.source ∧ C p ∈ e.source) ↔ _
    rw [heS]
    change ((p.1 ∈ Ioo (-7) (-7 + 4 * (7 / 2 : ℝ)) ∧ p.2 ∈ univ) ∧
      (C p).1 ∈ univ ∧ p.2 ∈ Ioo (-(1 / 2)) (1 / 2)) ↔ _
    norm_num
  have hPL : P ∈ jz (ℝ × ℝ) := by
    apply (amL P).mpr
    have h := (adV a.toContinuousAffineMap isOpen_univ).comp
      (cdb (-7)).1
    change k7 (fun x => a (e (C x))) (C.trans e).source
    simpa only [preimage_univ, inter_univ, Function.comp_def,
      ContinuousAffineEquiv.coe_toContinuousAffineMap,
      OpenPartialHomeomorph.trans_apply] using h
  have hval (p : ℝ × ℝ) : P p = a
      (wZ.aen (7 / 2) (by norm_num)
        ((p.1 : Qb (4 * (7 / 2 : ℝ))), p.2)) := by
    change a (e (C p)) = _
    rw [heval]
    rfl
  have oT {t : ℝ} (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
      4 * |t| < (7 / 2 : ℝ) := by
    have h := abs_lt.mpr ht
    linarith
  refine ⟨P, hsource, hPL, fun p => hval p, ?_, ?_⟩
  · intro p hp
    have ht : p.2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := (hsource ▸ hp).2
    have hd := wZ.bpu (by norm_num : (0 : ℝ) < 7 / 2)
      (oT ht) (p.1 : Qb (4 * (7 / 2 : ℝ)))
    have abN9 : P p + ((7 / 4 : ℝ), (7 / 4 : ℝ)) =
        wZ.aen (7 / 2) (by norm_num)
          ((p.1 : Qb (4 * (7 / 2 : ℝ))), p.2) := by
      rw [hval]
      change -((7 / 4 : ℝ), (7 / 4 : ℝ)) + _ + _ = _
      abel
    rw [← abN9, iZa] at hd
    linarith
  · intro t ht
    rw [hval]
    rw [wZ.bBr (by norm_num : (0 : ℝ) < 7 / 2)
      (oT ht) (by norm_num : (0 : ℝ) ∈ Icc 0 (4 * (7 / 2)))]
    have hb := wZ.dZo (oT ht)
      (by norm_num : (0 : ℝ) ∈ Icc 0 (7 / 2)) (0 : Fin 4)
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add] at hb
    rw [hb]
    change (- (7 / 4 : ℝ) + wZ.coordinate (7 / 2) 0 t,
      - (7 / 4 : ℝ) + t) = _
    rw [(wZ.bHg (oT ht)).1]
    apply Prod.ext <;> ring
private noncomputable def rlz : (V2 × ℝ) ≃ₗ[ℝ] W where
  toFun p := (p.1 0, (p.2, -p.1 1 / 4))
  invFun p := (![p.1, -4 * p.2.2], p.2.1)
  left_inv p := by
    apply Prod.ext
    · ext i
      fin_cases i
      · rfl
      · change -4 * (-p.1 1 / 4) = p.1 1
        ring
    · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change -(-4 * p.2.2) / 4 = p.2.2
        ring
  map_add' p q := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change -(p.1 1 + q.1 1) / 4 = -p.1 1 / 4 + -q.1 1 / 4
        ring
  map_smul' a p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change -(a * p.1 1) / 4 = a * (-p.1 1 / 4)
        ring
private theorem abOa :
    ∃ F : (V2 × ℝ) → W, F = aK4 ∧
      fF F (Q ×ˢ I) ∧ InjOn F (Q ×ˢ I) ∧
      MapsTo F (Q ×ˢ I) (frontier atW) ∧
      (∀ x : Q, F ((x : V2), 0) =
        ((x : V2) 0, (-(((x : V2) 1 + 7) / 4), -(((x : V2) 1 + 7) / 4)))) ∧
      IsOpen ((Subtype.val : frontier atW → W) ⁻¹'
        (F '' (Q ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4)))) := by
  obtain ⟨P, hPS, bpB, oA, hnorm, hzero⟩ := rly
  let a := rlz.toContinuousLinearEquiv.toContinuousAffineEquiv
  let H := a.toHomeomorph.toOpenPartialHomeomorph.trans ((OpenPartialHomeomorph.refl ℝ).prod P)
  have anh (p : V2 × ℝ) : H p = (p.1 0, P (p.2, -p.1 1 / 4)) := rfl
  have hbounds (x : Q) (i : Fin 2) : |(x : V2) i| ≤ 1 := by
    have h := norm_le_pi_norm (x : V2) i
    simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp x.property] using h
  have hsource : Q ×ˢ I ⊆ H.source := by
    intro p hp
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    change (p.2, -p.1 1 / 4) ∈ P.source
    rw [hPS]
    have hb := abs_le.mp (hbounds ⟨p.1, hp.1⟩ 1)
    change -1 ≤ p.1 1 ∧ p.1 1 ≤ 1 at hb
    change (-7 < p.2 ∧ p.2 < 7) ∧ -(1 / 2 : ℝ) < -p.1 1 / 4 ∧
      -p.1 1 / 4 < 1 / 2
    exact ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩,
      ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩⟩
  let C : Set (V2 × ℝ) := closedBall (0 : V2) 1 ×ˢ univ
  have himage : H.IsImage C atW := by
    intro p hp
    have hn := hnorm (p.2, -p.1 1 / 4) hp.2.2
    change ‖P (p.2, -p.1 1 / 4)‖ = 7 / 4 - (-p.1 1 / 4) at hn
    constructor
    · intro hm
      have hs : p.1 0 ∈ Icc (-1 : ℝ) 1 := hm.1
      have hr : ‖P (p.2, -p.1 1 / 4)‖ ∈ Icc (3 / 2 : ℝ) 2 := hm.2
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i
      · exact hs
      · change -1 ≤ p.1 1 ∧ p.1 1 ≤ 1
        constructor <;> linarith [hr.1, hr.2]
    · intro hm
      have hb := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
        (mem_closedBall_zero_iff.mp hm.1)
      have h0 : |p.1 0| ≤ 1 := by simpa only [Real.norm_eq_abs] using hb 0
      have h1 := abs_le.mp (show |p.1 1| ≤ 1 by simpa only [Real.norm_eq_abs] using hb 1)
      refine ⟨abs_le.mp h0, ?_⟩
      change ‖P (p.2, -p.1 1 / 4)‖ ∈ Icc (3 / 2 : ℝ) 2
      constructor <;> linarith [h1.1, h1.2]
  have cW : H.IsImage (Q ×ˢ (univ : Set ℝ)) (frontier atW) := by
    simpa only [C, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] using himage.frontier
  have hPL : k7 H H.source := by
    exact ((adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ).prodMap
      bpB.1).comp (adV a.toContinuousAffineMap isOpen_univ)
  have akv : fF (id : V2 → V2) Q := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      arl (ι := Fin 2)
    let J := K.aVZ (closedBall (0 : V2) 1)
    have hJ := K.a8i (closedBall (0 : V2) 1) hK
    have hJs := K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKs
    rw [frontier_closedBall _ one_ne_zero] at hJs
    exact ⟨J, hJ, hJs, J.wY (ContinuousAffineMap.id ℝ V2)⟩
  have mP0 : fF (id : ℝ → ℝ) I := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      aa2 (by norm_num : -(1 / 4 : ℝ) < 1 / 4)
    exact ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  obtain ⟨K, hK, hKs, _⟩ := akv.prodMap mP0
  have akw : fF H (Q ×ˢ I) := by
    rw [← hKs]
    exact hPL.afb K hK (hKs ▸ hsource)
  have abOb : (H : V2 × ℝ → W) = aK4 := by
    funext p
    rw [anh, oA]
    rfl
  refine ⟨H, abOb, akw, H.injOn.mono hsource, ?_, ?_, ?_⟩
  · intro p hp
    exact (cW.apply_mem_iff (hsource hp)).mpr ⟨hp.1, mem_univ _⟩
  · intro x
    rw [anh, hzero]
    · apply Prod.ext
      · rfl
      · apply Prod.ext <;> ring
    · have hb := abs_le.mp (hbounds x 1)
      constructor <;> linarith [hb.1, hb.2]
  · let U : Set W := H.target ∩ H.symm ⁻¹' (univ ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4))
    have hU : IsOpen U := H.isOpen_inter_preimage_symm (isOpen_univ.prod isOpen_Ioo)
    have heq : H '' (Q ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4)) = frontier atW ∩ U := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hpS := hsource ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
        refine ⟨(cW.apply_mem_iff hpS).mpr ⟨hp.1, mem_univ _⟩,
          H.map_source hpS, ?_⟩
        change H.symm (H p) ∈ univ ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4)
        rw [H.left_inv hpS]
        exact ⟨mem_univ _, hp.2⟩
      · rintro ⟨hyf, hyT, hyw⟩
        have hpS := H.map_target hyT
        have hpq := (cW.apply_mem_iff hpS).mp (by rwa [H.right_inv hyT])
        exact ⟨H.symm y, ⟨hpq.1, hyw.2⟩, H.right_inv hyT⟩
    have heq' : (Subtype.val : frontier atW → W) ⁻¹'
        (H '' (Q ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4))) =
        (Subtype.val : frontier atW → W) ⁻¹' U := by
      ext y
      rw [heq]
      exact and_iff_right y.property
    rw [heq']
    exact hU.preimage continuous_subtype_val
theorem knP :
    fF aK4 (Q ×ˢ I) ∧
      InjOn aK4 (Q ×ˢ I) ∧
      MapsTo aK4 (Q ×ˢ I) (frontier atW) ∧
      (∀ x : Q, aK4 ((x : V2), 0) =
        ((x : V2) 0, (-(((x : V2) 1 + 7) / 4), -(((x : V2) 1 + 7) / 4)))) ∧
      IsOpen ((Subtype.val : frontier atW → W) ⁻¹'
        (aK4 '' (Q ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4)))) := by
  obtain ⟨F, rfl, hPL, hinj, hmap, hzero, hopen⟩ :=
    abOa
  exact ⟨hPL, hinj, hmap, hzero, hopen⟩
theorem abNl :
    ∃ F : (V2 × ℝ) → W, fF F (Q ×ˢ I) ∧ InjOn F (Q ×ˢ I) ∧
      MapsTo F (Q ×ˢ I) (frontier atW) ∧
      (∀ x : Q, F ((x : V2), 0) =
        ((x : V2) 0, (-(((x : V2) 1 + 7) / 4), -(((x : V2) 1 + 7) / 4)))) ∧
      IsOpen ((Subtype.val : frontier atW → W) ⁻¹'
        (F '' (Q ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4)))) :=
  ⟨aK4, knP⟩
theorem abLG :
    ∃ H : Qa (V2 × ℝ) W,
      (H : (V2 × ℝ) → W) = aK4 ∧
      closedBall (0 : V2) 1 ×ˢ I ⊆ H.source ∧
      k7 H H.source ∧
      H.IsImage (closedBall (0 : V2) 1 ×ˢ (univ : Set ℝ)) atW ∧
      ∀ x ∈ closedBall (0 : V2) 1, H (x, 0) =
        (x 0, (-((x 1 + 7) / 4), -((x 1 + 7) / 4))) := by
  obtain ⟨P, hPS, bpB, oA, hnorm, hzero⟩ := rly
  let a := rlz.toContinuousLinearEquiv.toContinuousAffineEquiv
  let H := a.toHomeomorph.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl ℝ).prod P)
  have anh (p : V2 × ℝ) : H p = (p.1 0, P (p.2, -p.1 1 / 4)) := rfl
  have hbounds {x : V2} (hx : x ∈ closedBall (0 : V2) 1) (i : Fin 2) :
      |x i| ≤ 1 := by
    have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
      (mem_closedBall_zero_iff.mp hx) i
    simpa only [Real.norm_eq_abs] using h
  have hsource : closedBall (0 : V2) 1 ×ˢ I ⊆ H.source := by
    intro p hp
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    change (p.2, -p.1 1 / 4) ∈ P.source
    rw [hPS]
    have hb := abs_le.mp (hbounds hp.1 1)
    change (-7 < p.2 ∧ p.2 < 7) ∧ -(1 / 2 : ℝ) < -p.1 1 / 4 ∧
      -p.1 1 / 4 < 1 / 2
    exact ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩,
      ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩⟩
  have himage : H.IsImage (closedBall (0 : V2) 1 ×ˢ (univ : Set ℝ)) atW := by
    intro p hp
    have hn := hnorm (p.2, -p.1 1 / 4) hp.2.2
    change ‖P (p.2, -p.1 1 / 4)‖ = 7 / 4 - (-p.1 1 / 4) at hn
    constructor
    · intro hm
      have hs : p.1 0 ∈ Icc (-1 : ℝ) 1 := hm.1
      have hr : ‖P (p.2, -p.1 1 / 4)‖ ∈ Icc (3 / 2 : ℝ) 2 := hm.2
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i
      · exact hs
      · change -1 ≤ p.1 1 ∧ p.1 1 ≤ 1
        constructor <;> linarith [hr.1, hr.2]
    · intro hm
      have h0 := abs_le.mp (hbounds hm.1 0)
      have h1 := abs_le.mp (hbounds hm.1 1)
      refine ⟨h0, ?_⟩
      change ‖P (p.2, -p.1 1 / 4)‖ ∈ Icc (3 / 2 : ℝ) 2
      constructor <;> linarith [h1.1, h1.2]
  have hPL : k7 H H.source := by
    exact ((adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ).prodMap
      bpB.1).comp (adV a.toContinuousAffineMap isOpen_univ)
  refine ⟨H, ?_, hsource, hPL, himage, ?_⟩
  · funext p
    rw [anh, oA]
    rfl
  · intro x hx
    rw [anh, hzero]
    · apply Prod.ext
      · rfl
      · apply Prod.ext <;> ring
    · have hb := abs_le.mp (hbounds hx 1)
      constructor <;> linarith [hb.1, hb.2]
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (ℝ × ℝ)
local notation "W" => (ℝ × V2)
def bRd : Set W := Icc (-1) 1 ×ˢ closedBall 0 (3 / 2)
private theorem rki :
    c8 W bRd (aNn ∪ aV2) := by
  have hbase := alF.b22 (by norm_num : (0 : ℝ) < 3 / 2)
  have oD : alF.base (3 / 2) = closedBall (0 : V2) (3 / 2) := by
    ext v
    simp only [alF.base, mem_prod, mem_Icc, mem_closedBall_zero_iff,
      Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  have fq : alF.bgk (3 / 2) = sphere (0 : V2) (3 / 2) := by
    rw [← hbase.aGR rfl, oD, frontier_closedBall _ (by norm_num)]
  have h := (aa2 (by norm_num : (-1 : ℝ) < 1)).prod hbase
  rw [oD, fq, union_comm] at h
  exact h
private theorem abKD :
    fF (id : W → W) aV2 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := rki
  let A : W →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ V2).toAffineMap
  obtain ⟨L, hL, hLs⟩ := K.co9 hK A (-1)
  obtain ⟨U, hU, hUs⟩ := K.co9 hK A 1
  have hcover : L.space ∪ U.space = aV2 := by
    rw [hLs, hUs, hKs]
    ext x
    change ((x ∈ bRd ∧ x.1 = -1) ∨
      (x ∈ bRd ∧ x.1 = 1)) ↔
      (x.1 ∈ ({-1, 1} : Set ℝ) ∧ x.2 ∈ closedBall (0 : V2) (3 / 2))
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨hx, hm⟩ | ⟨hx, hp⟩)
      · exact ⟨Or.inl hm, hx.2⟩
      · exact ⟨Or.inr hp, hx.2⟩
    · rintro ⟨hm | hp, hv⟩
      · exact Or.inl ⟨⟨by rw [hm]; norm_num, hv⟩, hm⟩
      · exact Or.inr ⟨⟨by rw [hp]; norm_num, hv⟩, hp⟩
  have h := bJZ
    (L.wY (ContinuousAffineMap.id ℝ W) |>.afb hL)
    (U.wY (ContinuousAffineMap.id ℝ W) |>.afb hU)
  exact hcover ▸ h
private theorem m5r : aNn ∩ aV2 = bc7 := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.2.1, hx.1.2⟩
  · intro hx
    have hs : x.1 = -1 ∨ x.1 = 1 := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hx.1
    have hi : x.1 ∈ Icc (-1 : ℝ) 1 := by
      rcases hs with hs | hs <;> rw [hs] <;> norm_num
    exact ⟨⟨hi, hx.2⟩, ⟨hx.1, sphere_subset_closedBall hx.2⟩⟩
private theorem abKE : aV2 ⊆ frontier aoP := by
  intro x hx
  have hs : x.1 = -1 ∨ x.1 = 1 := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hx.1
  have hi : x.1 ∈ Icc (-1 : ℝ) 1 := by
    rcases hs with hs | hs <;> rw [hs] <;> norm_num
  have hv : ‖x.2‖ ≤ (3 / 2 : ℝ) := mem_closedBall_zero_iff.mp hx.2
  refine ⟨subset_closure ⟨hi, mem_closedBall_zero_iff.mpr (by linarith)⟩, ?_⟩
  intro hxi
  rw [aoP, interior_prod_eq, interior_Icc] at hxi
  rcases hs with hs | hs
  · exact (lt_irrefl (-1 : ℝ)) (hs ▸ hxi.1.1)
  · exact (lt_irrefl (1 : ℝ)) (hs ▸ hxi.1.2)
theorem rkh {B T : Set W}
    (hB : c8 W B (T ∪ aV2))
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (apy : T ∩ frontier aoP = bc7)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x) :
    ∃ phi : bRd ≃ₜ B, phi.f8 ∧
      (∀ x : aNn, ∀ hx : (x : W) ∈ bRd,
        (phi ⟨x, hx⟩ : W) = tau x) ∧
      (∀ x : aV2, ∀ hx : (x : W) ∈ bRd,
        (phi ⟨x, hx⟩ : W) = x) ∧
      ∀ x : bRd,
        (x : W) ∈ aNn ↔ (phi x : W) ∈ T := by
  have abKF : T ∩ aV2 = bc7 := by
    ext x
    constructor
    · intro hx
      exact apy ▸ ⟨hx.1, abKE hx.2⟩
    · intro hx
      have h := apy.symm ▸ hx
      exact ⟨h.1, hx.1, sphere_subset_closedBall hx.2⟩
  let d := Homeomorph.refl aV2
  have hd : d.f8 := ⟨id, abKD, fun _ => rfl⟩
  have hover (x : aNn) : (x : W) ∈ aV2 ↔
      (tau x : W) ∈ aV2 := by
    constructor
    · intro hx
      have hr : (x : W) ∈ bc7 := m5r ▸ ⟨x.property, hx⟩
      rwa [hfix x hr]
    · intro hx
      have hr : (tau x : W) ∈ bc7 := abKF ▸ ⟨(tau x).property, hx⟩
      have hp := m5r.symm ▸ hr
      let y : aNn := ⟨tau x, hp.1⟩
      have heq : tau y = tau x := Subtype.ext (hfix y hr)
      have hval : (x : W) = tau x := (congrArg Subtype.val (tau.injective heq)).symm
      rwa [hval]
  obtain ⟨e, he, hei, hec⟩ := Homeomorph.a8h tau d kB hd hover
    (fun x hxI hxC => hfix ⟨x, hxI⟩ (m5r ▸ ⟨hxI, hxC⟩))
  obtain ⟨phi, jw, hbound, _⟩ := rki.exists_extension hB e he
  have hinner (x : aNn) (hx : (x : W) ∈ bRd) :
      (phi ⟨x, hx⟩ : W) = tau x := by
    have h := congrArg Subtype.val (hbound ⟨x, Or.inl x.property⟩)
    exact h.trans (hei x)
  refine ⟨phi, jw, hinner, ?_, ?_⟩
  · intro x hx
    have h := congrArg Subtype.val (hbound ⟨x, Or.inr x.property⟩)
    exact h.trans (hec x)
  · intro x
    constructor
    · intro hx
      rw [hinner ⟨x, hx⟩ x.property]
      exact (tau ⟨x, hx⟩).property
    · intro hx
      let y := tau.symm ⟨phi x, hx⟩
      have hyM : (y : W) ∈ bRd := ⟨y.property.1,
        sphere_subset_closedBall y.property.2⟩
      have mFT : phi ⟨y, hyM⟩ = phi x := by
        apply Subtype.ext
        rw [hinner y hyM]
        exact congrArg Subtype.val (tau.apply_symm_apply ⟨phi x, hx⟩)
      have heq : (y : W) = x := congrArg Subtype.val (phi.injective mFT)
      exact heq ▸ y.property
end PoincareMT.aY.afP
end
section
open Set Metric
namespace PoincareMT.aY
variable {X α : Type*} [Qc X] [T2Space X]
  {U : TopologicalSpace.Opens X} {H : Set X}
  {e : α → Qa U (Fin 3 → ℝ)} {K S : Set U}
local notation "R" => ((Subtype.val : U → X) ⁻¹' H)
theorem j3.rju [Nonempty U]
    (hH : IsCompact H) (hHU : frontier H ⊆ (U : Set X))
    (hK : IsCompact K) (hKD : j3 e K)
    (hS : S ⊆ interior R) (cW : frontier K = frontier R ∪ S)
    (alI : (Subtype.val : R → U) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → U) ⁻¹' K)) :
    let D := H \ ((Subtype.val : U → X) '' ((Subtype.val : R → U) ''
      interior ((Subtype.val : R → U) ⁻¹' K)))
    IsCompact D ∧ D ⊆ interior H ∧ frontier D = (Subtype.val : U → X) '' S ∧
      ∀ y : U, y ∈ interior R → ((y : X) ∈ D ↔ y ∉ interior K) := by
  classical
  let D := H \ ((Subtype.val : U → X) '' ((Subtype.val : R → U) ''
    interior ((Subtype.val : R → U) ⁻¹' K)))
  let Kr : Set R := (Subtype.val : R → U) ⁻¹' K
  let B : Set X := (Subtype.val : U → X) '' K
  let j : R → H := fun z => ⟨((z : U) : X), z.property⟩
  have hj : Topology.IsEmbedding j :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).codRestrict
      H (fun z => z.property)
  have dui : _root_.Set.range j = (Subtype.val : H → X) ⁻¹' (U : Set X) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (z : U).property
    · intro hx
      exact ⟨⟨⟨x, hx⟩, x.property⟩, rfl⟩
  have abKr : IsOpenMap j := by
    apply Topology.IsOpenEmbedding.isOpenMap
    refine ⟨hj, ?_⟩
    rw [dui]
    exact U.isOpen.preimage continuous_subtype_val
  have egc : D = (Subtype.val : H → X) '' (j '' interior Kr)ᶜ := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      rintro ⟨z, hz, heq⟩
      exact hx.2 ⟨z, ⟨z, hz, rfl⟩, congrArg Subtype.val heq⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.property, ?_⟩
      rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
      exact hx ⟨z, hz, Subtype.ext ((congrArg Subtype.val hzy).trans hyx)⟩
  have bhY : IsCompact D := by
    let : CompactSpace H := isCompact_iff_compactSpace.mp hH
    rw [egc]
    exact (abKr _ isOpen_interior).isClosed_compl.isCompact.image continuous_subtype_val
  have bBl : frontier R = (Subtype.val : U → X) ⁻¹' frontier H :=
    (U.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      (continuous_subtype_val : Continuous (Subtype.val : U → X)) H).symm
  have blO : D ⊆ interior H := by
    intro x hx
    by_contra hxi
    have hxf : x ∈ frontier H := ⟨hH.isClosed.closure_eq.symm ▸ hx.1, hxi⟩
    let y : U := ⟨x, hHU hxf⟩
    have hyR : y ∈ R := hx.1
    have hyf : y ∈ frontier R := bBl.symm ▸ hxf
    have hyK : (⟨y, hyR⟩ : R) ∈ interior Kr := alI hyf
    exact hx.2 ⟨y, ⟨⟨y, hyR⟩, hyK, rfl⟩, rfl⟩
  have bJd (y : U) (hy : y ∈ interior R) :
      (y : X) ∈ D ↔ y ∉ interior K := by
    let z : R := ⟨y, interior_subset hy⟩
    have hmem : (y : X) ∈ D ↔ z ∉ interior Kr := by
      constructor
      · intro hx hz
        exact hx.2 ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      · intro hz
        refine ⟨z.property, ?_⟩
        rintro ⟨w, ⟨v, hv, hvw⟩, hwy⟩
        have hvz : v = z := Subtype.ext
          (Subtype.ext ((congrArg Subtype.val hvw).trans hwy))
        exact hz (hvz ▸ hv)
    have hint : z ∈ interior Kr ↔ y ∈ interior K := by
      rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
      change (Subtype.val : R → U) ⁻¹' K ∈ nhds z ↔ K ∈ nhds y
      rw [preimage_coe_mem_nhds_subtype,
        nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hy)]
    exact hmem.trans (not_congr hint)
  let u : OpenPartialHomeomorph U X :=
    U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  have hus : u.source = univ := rfl
  have huK : u.IsImage K B := by
    intro y _
    change (y : X) ∈ (Subtype.val : U → X) '' K ↔ y ∈ K
    exact Subtype.val_injective.mem_set_image
  have huR : u.IsImage R H := by
    intro y _
    rfl
  have hB : IsCompact B := hK.image continuous_subtype_val
  have bLL : closure (interior B) = B := by
    apply Subset.antisymm (closure_minimal interior_subset hB.isClosed)
    rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ closure (interior K) := hKD.aJn.symm ▸ hy
    exact closure_mono (U.isOpen.isOpenMap_subtype_val.image_interior_subset K)
      (image_closure_subset_closure_image continuous_subtype_val ⟨y, hy', rfl⟩)
  have dFo : D = (interior B)ᶜ ∩ interior H := by
    ext x
    by_cases hxU : x ∈ (U : Set X)
    · let y : U := ⟨x, hxU⟩
      have hyH : x ∈ interior H ↔ y ∈ interior R :=
        huR.interior.apply_mem_iff (x := y) (hus.symm ▸ mem_univ y)
      have hyB : x ∈ interior B ↔ y ∈ interior K :=
        huK.interior.apply_mem_iff (x := y) (hus.symm ▸ mem_univ y)
      constructor
      · intro hx
        have hxi := blO hx
        exact ⟨fun hb => (bJd y (hyH.mp hxi)).mp hx (hyB.mp hb), hxi⟩
      · intro hx
        exact (bJd y (hyH.mp hx.2)).mpr (fun hk => hx.1 (hyB.mpr hk))
    · have hxB : x ∉ interior B := by
        rintro hx
        obtain ⟨y, _, rfl⟩ := interior_subset hx
        exact hxU y.property
      constructor
      · intro hx
        exact ⟨hxB, blO hx⟩
      · intro hx
        refine ⟨interior_subset hx.2, ?_⟩
        rintro ⟨y, _, rfl⟩
        exact hxU y.property
  have a6D : frontier B = (Subtype.val : U → X) '' frontier K := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := hB.isClosed.frontier_subset hx
      exact ⟨y, (huK.frontier.apply_mem_iff (hus.symm ▸ mem_univ y)).mp hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (huK.frontier.apply_mem_iff (hus.symm ▸ mem_univ y)).mpr hy
  have abKs : frontier (interior B)ᶜ = frontier B := by
    rw [frontier_compl]
    simp only [frontier, bLL, interior_interior, hB.isClosed.closure_eq]
  have abKt : frontier D = frontier B ∩ interior H := by
    have hsub : frontier D ⊆ interior H := bhY.isClosed.frontier_subset.trans blO
    calc
      frontier D = frontier D ∩ interior H := (inter_eq_left.mpr hsub).symm
      _ = frontier (interior B)ᶜ ∩ interior H := by
        rw [dFo]
        exact frontier_inter_open_inter isOpen_interior
      _ = frontier B ∩ interior H := by rw [abKs]
  have bhB : frontier D = (Subtype.val : U → X) '' S := by
    rw [abKt, a6D, cW]
    apply Subset.antisymm
    · rintro x ⟨⟨y, hy | hy, rfl⟩, hxH⟩
      · have hyf : (y : X) ∈ frontier H := bBl.subset hy
        exact (hyf.2 hxH).elim
      · exact ⟨y, hy, rfl⟩
    · rintro x ⟨y, hy, rfl⟩
      exact ⟨⟨y, Or.inr hy, rfl⟩,
        (huR.interior.apply_mem_iff (hus.symm ▸ mem_univ y)).mpr (hS hy)⟩
  exact ⟨bhY, blO, bhB, bJd⟩
end PoincareMT.aY
end
section
open Set Module
namespace PoincareMT.aY
def afI (κ : Type*) : Submodule ℤ (κ → ℝ) :=
  Submodule.pi univ fun _ =>
    (AddSubgroup.zmultiples (4 * (128 : ℝ))).toIntSubmodule
variable (κ : Type*) [Fintype κ]
private noncomputable def iYO : Basis κ ℝ (κ → ℝ) :=
  (Pi.basisFun ℝ κ).unitsSMul fun _ =>
    Units.mk0 (4 * (128 : ℝ)) (by norm_num)
private theorem abI5 (x : κ → ℝ) (i : κ) :
    (iYO κ).repr x i = (1 / 512 : ℝ) * x i := by
  simp [iYO, Basis.repr_unitsSMul, Pi.basisFun_repr, Units.smul_def]
  norm_num
private theorem rjz :
    afI κ = Submodule.span ℤ (range (iYO κ)) := by
  ext x
  rw [(iYO κ).mem_span_iff_repr_mem ℤ x]
  change (∀ i ∈ (univ : Set κ),
    x i ∈ AddSubgroup.zmultiples (4 * (128 : ℝ))) ↔ _
  simp only [mem_univ, forall_const, AddSubgroup.mem_zmultiples_iff,
    abI5, mem_range]
  constructor
  · intro hx i
    obtain ⟨n, hn⟩ := hx i
    refine ⟨n, ?_⟩
    change (n : ℝ) = (1 / 512 : ℝ) * x i
    rw [← hn, zsmul_eq_mul]
    ring
  · intro hx i
    obtain ⟨n, hn⟩ := hx i
    refine ⟨n, ?_⟩
    change (n : ℝ) = (1 / 512 : ℝ) * x i at hn
    rw [zsmul_eq_mul]
    nlinarith
omit [Fintype κ] in
instance [Finite κ] : DiscreteTopology (afI κ) := by
  let : Fintype κ := Fintype.ofFinite κ
  rw [rjz]
  infer_instance
instance : IsZLattice ℝ (afI κ) := by
  refine ⟨?_⟩
  rw [rjz]
  exact ZSpan.span_top (iYO κ)
noncomputable def aHc :
    ((κ → ℝ) ⧸ (afI κ).toAddSubgroup) ≃ₜ
      (κ → Qb (4 * (128 : ℝ))) := by
  classical
  let m : κ → Submodule ℤ ℝ := fun _ =>
    (AddSubgroup.zmultiples (4 * (128 : ℝ))).toIntSubmodule
  let e := Submodule.quotientPi m
  refine
    { toEquiv := e.toEquiv
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have hq : IsOpenQuotientMap (QuotientAddGroup.mk : (κ → ℝ) →
        (κ → ℝ) ⧸ (afI κ).toAddSubgroup) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    apply hq.continuous_comp_iff.mp
    change Continuous (fun x : κ → ℝ => fun i =>
      (QuotientAddGroup.mk (x i) : Qb (4 * (128 : ℝ))))
    exact continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  · have hpi : IsOpenQuotientMap (fun x : κ → ℝ => fun i =>
        (QuotientAddGroup.mk (x i) : Qb (4 * (128 : ℝ)))) :=
      IsOpenQuotientMap.piMap (fun _ : κ => QuotientAddGroup.isOpenQuotientMap_mk)
    apply hpi.continuous_comp_iff.mp
    change Continuous (fun x : κ → ℝ =>
      e.symm (fun i => (QuotientAddGroup.mk (x i) : Qb (4 * (128 : ℝ)))))
    have he : (fun x : κ → ℝ =>
        e.symm (fun i => (QuotientAddGroup.mk (x i) : Qb (4 * (128 : ℝ))))) =
        (QuotientAddGroup.mk : (κ → ℝ) →
          (κ → ℝ) ⧸ (afI κ).toAddSubgroup) := by
      funext x
      exact e.symm_apply_apply ((afI κ).mkQ x)
    rw [he]
    exact QuotientAddGroup.continuous_mk
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace Geometry.aIv
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem kn6
    (hdim : Module.finrank ℝ E = 3)
    {C : Set E} (hC : Qh C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKC : K.space = C)
    (base : ∀ W : aIv E,
      W.bwY → W.cxf →
      (∀ c, W.aDx c = 0) → W.carrier ⊆ interior C →
      (∃ e : W.carrier ≃ₜ frontier (aqr 1), e.f8) →
      bY7 W.carrier C)
    (W : aIv E) (dJV : W.bRc)
    (fxV : W.bwY)
    (bi8 : W.cxf) (hWC : W.carrier ⊆ interior C)
    (oq : ∃ e : W.carrier ≃ₜ frontier (aqr 1), e.f8) :
    bY7 W.carrier C := by
  let Admissible (P : aIv E) : Prop :=
    P.bRc ∧ P.bwY ∧
      P.cxf ∧ P.carrier ⊆ interior C ∧
      ∃ e : P.carrier ≃ₜ frontier (aqr 1), e.f8
  have iZo : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  apply abSh (Admissible := Admissible)
    (Q := fun S => bY7 S C) ?_ ?_ W
    ⟨dJV, fxV, bi8, hWC, oq⟩
  · rintro P ⟨_, m7g, m7h, hPC, mJ7⟩ hzero
    exact base P m7g m7h hzero hPC mJ7
  · rintro P ⟨abSi, m7g, m7h, hPC, e, he⟩ c hc
    obtain ⟨v, hv, d, s, s', rim, hd, hs, hs', aiW, _, hss, hinter,
        hsd, fxX, _, _, _, H, G, cWL, cWM, _, _, hHC, hGC,
        L, R, hL, hR, _, _, hLC, hRC, aRe, gcv, gcw,
        gcx, gcy, gcz, gcA, m7i, m7j⟩ :=
      P.abSj hdim
        abSi m7g m7h c hc (cMf (Or.inl rfl))
        iZo (c43 (Or.inl rfl))
        (by simp [Module.finrank_prod]) e he hcv hPC zero_lt_one
    refine ⟨L, R, ⟨gcv, gcx, gcz, hLC, m7i⟩,
      ⟨gcw, gcy, gcA, hRC, m7j⟩, aRe, ?_⟩
    intro hLB hRB
    have hleft : bY7 (H '' (s ∪ d)) C := hL ▸ hLB
    have hright : bY7 (G '' (s' ∪ d)) C := hR ▸ hRB
    have bkd := bY7.abSk hdim hs hs' hd
      hinter hsd fxX P.height v (by rw [hv]; exact zero_lt_one) aiW
      H G cWL cWM hHC hGC hleft hright K hK hC hcv hne hKC
    exact hss ▸ bkd
end Geometry.aIv
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
  {D : Type v} [Qc D] (label : dsJ F T hT → D)
local instance : LocallyConnectedSpace (F.slice (F.event T hT).kQ).carrier :=
  ChartedSpace.locallyConnectedSpace cZ _
local instance : LocallyConnectedSpace (bQD F T hT) :=
  (bQD F T hT).isOpen.locallyConnectedSpace
local instance : LocallyConnectedSpace (azS F T hT) :=
  (azS F T hT).isOpen.locallyConnectedSpace
noncomputable def z8l : C(bQD F T hT, D) :=
  ⟨fun x => label (Sum.inl (ConnectedComponents.mk x)),
    (continuous_of_discreteTopology : Qg
      (fun c : ConnectedComponents (bQD F T hT) => label (Sum.inl c))).comp
        ConnectedComponents.continuous_coe⟩
noncomputable def z8m : C(azS F T hT, D) :=
  ⟨fun x => label (Sum.inr (ConnectedComponents.mk x)),
    (continuous_of_discreteTopology : Qg
      (fun c : ConnectedComponents (azS F T hT) => label (Sum.inr c))).comp
        ConnectedComponents.continuous_coe⟩
noncomputable def dW3 (j : Bool ⊕ {i // i ∉ S}) :
    TopologicalSpace.Opens (aEE F T hT P S) :=
  let k : Bool ⊕ Fin (F.event T hT).w6 := j.map id Subtype.val
  ⟨Subtype.val ⁻¹' (qFc F T hT P k : Set _),
    (qFc F T hT P k).isOpen.preimage continuous_subtype_val⟩
noncomputable def f4O (j : Bool ⊕ {i // i ∉ S}) :
    C(dW3 F T hT P S j, D) :=
  match j with
  | .inl false => (z8l F T hT label).comp
      ⟨fun x => ⟨x.val.val, x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  | .inl true => (z8m F T hT label).comp
      ⟨fun x => ⟨x.val.val, x.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  | .inr i => ContinuousMap.const _
      (label (.inl (ConnectedComponents.mk (P i.val).cDI)))
theorem qFd (j : Bool ⊕ {i // i ∉ S})
    (x : aEE F T hT P S) (hxj : x ∈ dW3 F T hT P S j)
    (hx : x.val ∈ bQD F T hT) :
    f4O F T hT P S label j ⟨x, hxj⟩ =
      label (.inl (ConnectedComponents.mk (⟨x.val, hx⟩ : bQD F T hT))) := by
  cases j with
  | inl b =>
      cases b with
      | false => rfl
      | true => exact (hxj (interior_subset hx)).elim
  | inr i =>
      have hneg : x.val ∈ (P i.val).collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
        rw [← (P i.val).z8n]
        exact ⟨hxj, hx⟩
      exact congrArg (fun c => label (.inl c))
        ((P i.val).mzQ ⟨x.val, hx⟩ hneg).symm
variable (aFy : ∀ i, i ∉ S →
  label (.inl (ConnectedComponents.mk (P i).cDI)) =
    label (.inr (ConnectedComponents.mk (P i).bDM)))
include aFy in
theorem qFe (j : Bool ⊕ {i // i ∉ S})
    (x : aEE F T hT P S) (hxj : x ∈ dW3 F T hT P S j)
    (hx : x.val ∈ azS F T hT) :
    f4O F T hT P S label j ⟨x, hxj⟩ =
      label (.inr (ConnectedComponents.mk (⟨x.val, hx⟩ : azS F T hT))) := by
  cases j with
  | inl b =>
      cases b with
      | false => exact (hx (interior_subset hxj)).elim
      | true => rfl
  | inr i =>
      have hpos : x.val ∈ (P i.val).collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
        rw [← (P i.val).mzR]
        exact ⟨hxj, hx⟩
      exact (aFy i.val i.property).trans (congrArg (fun c => label (.inr c))
        ((P i.val).mzS ⟨x.val, hx⟩ hpos).symm)
include aFy in
theorem qFf (j k : Bool ⊕ {i // i ∉ S})
    (x : aEE F T hT P S)
    (hxj : x ∈ dW3 F T hT P S j) (hxk : x ∈ dW3 F T hT P S k) :
    f4O F T hT P S label j ⟨x, hxj⟩ =
      f4O F T hT P S label k ⟨x, hxk⟩ := by
  by_cases hr : x.val ∈ bQD F T hT
  · rw [qFd F T hT P S label j x hxj hr,
      qFd F T hT P S label k x hxk hr]
  by_cases hd : x.val ∈ azS F T hT
  · rw [qFe F T hT P S label aFy j x hxj hd,
      qFe F T hT P S label aFy k x hxk hd]
  cases j with
  | inl b => cases b <;> first | exact (hr hxj).elim | exact (hd hxj).elim
  | inr i =>
      cases k with
      | inl b => cases b <;> first | exact (hr hxk).elim | exact (hd hxk).elim
      | inr j =>
          by_cases hij : i.val = j.val
          · have heq : i = j := Subtype.ext hij
            subst j
            rfl
          · exact (Set.disjoint_left.mp
              ((P i.val).f4P (P j.val) hij) hxj hxk).elim
theorem qFg (x : aEE F T hT P S) :
    ∃ j, (dW3 F T hT P S j : Set (aEE F T hT P S)) ∈ 𝓝 x := by
  by_cases hr : x.val ∈ bQD F T hT
  · exact ⟨.inl false, (dW3 F T hT P S (.inl false)).isOpen.mem_nhds hr⟩
  by_cases hd : x.val ∈ azS F T hT
  · exact ⟨.inl true, (dW3 F T hT P S (.inl true)).isOpen.mem_nhds hd⟩
  have hret : x.val ∈ (F.event T hT).acu := by
    by_contra h
    exact hd h
  have hf : x.val ∈ frontier (F.event T hT).acu := by
    rw [(F.event T hT).bq8.isClosed.frontier_eq]
    exact ⟨hret, hr⟩
  rw [(F.event T hT).bm0] at hf
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
  rw [← (P i).eA4] at hi
  have hiS : i ∉ S := by
    intro h
    exact x.property (Set.mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
  refine ⟨.inr ⟨i, hiS⟩, (dW3 F T hT P S (.inr ⟨i, hiS⟩)).isOpen.mem_nhds ?_⟩
  apply Set.image_mono _ hi
  intro z hz
  have hz0 : z.2 = 0 := hz.2
  exact ⟨hz.1, by simpa only [hz0] using (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)⟩
noncomputable def f4Q : C(aEE F T hT P S, D) :=
  ContinuousMap.liftCover (fun j => dW3 F T hT P S j)
    (f4O F T hT P S label) (qFf F T hT P S label aFy)
    (qFg F T hT P S)
theorem qFh (j : Bool ⊕ {i // i ∉ S})
    (x : dW3 F T hT P S j) :
    f4Q F T hT P S label aFy x.val = f4O F T hT P S label j x :=
  ContinuousMap.liftCover_coe
    (S := fun j : Bool ⊕ {i // i ∉ S} =>
      (dW3 F T hT P S j : Set (aEE F T hT P S)))
    (φ := f4O F T hT P S label)
    (hφ := qFf F T hT P S label aFy)
    (hS := qFg F T hT P S) (i := j) x
theorem z8o (x : aEE F T hT P S)
    (hx : x.val ∈ bQD F T hT) :
    f4Q F T hT P S label aFy x =
      label (.inl (ConnectedComponents.mk (⟨x.val, hx⟩ : bQD F T hT))) :=
  qFh F T hT P S label aFy (.inl false) ⟨x, hx⟩
theorem z8p (x : aEE F T hT P S)
    (hx : x.val ∈ azS F T hT) :
    f4Q F T hT P S label aFy x =
      label (.inr (ConnectedComponents.mk (⟨x.val, hx⟩ : azS F T hT))) :=
  qFh F T hT P S label aFy (.inl true) ⟨x, hx⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency true
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (C : ahm A)
  (p : aqG.{u}.carrier) {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
  (B₀ B₁ : ahm A)
  (hB₀ : B₀.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1)
  (hB₁ : B₁.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1)
local notation "D₀" => bNa B₀ C p ha ha8 hB₀
local notation "D₁" => bNa B₁ C p ha ha8 hB₁
theorem mBT : IsOpen ((D₀).closedBall ∪ (D₁).closedBall)ᶜ :=
  ((bGR D₀ 1 (by norm_num)).isClosed.union
    (bGR D₁ 1 (by norm_num)).isClosed).isOpen_compl
theorem kbi :
    (cDK p ha ha8).map '' Metric.ball 0 2 ⊆
      ((D₀).closedBall ∪ (D₁).closedBall)ᶜ := by
  intro y hy hbad
  have hdis := Set.disjoint_left.mp (aabt p ha ha8) hy
  rcases hbad with hbad | hbad
  · exact hdis (qJF B₀ C p ha ha8 hB₀
      (cwb D₀ hbad))
  · exact hdis (qJF B₁ C p ha ha8 hB₁
      (cwb D₁ hbad))
variable
  (H : @ae2 (aqG.{u}).carrier
    (aqG.{u}).topologicalSpace (aqG.{u}).chartedSpace
      ((bNa B₀ C p ha ha8 hB₀).closedBall ∪
        (bNa B₁ C p ha ha8 hB₁).closedBall)ᶜ)
  (beta : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
theorem mBU :
    IsOpen ((cUS.{u} beta)ᶜ) := by
  rw [← qJG beta (1 / 4) (by norm_num)]
  exact (aafc (mBV beta (1 / 4) (by norm_num))
    (by norm_num : (0 : ℝ) < 1 / 4) rfl).isOpen_compl
noncomputable def f5q : ahm (bwE.{u} beta) :=
  f4K
    (A := aqG.{u}) (D := bwE.{u} beta)
    (U := ((D₀).closedBall ∪ (D₁).closedBall)ᶜ)
    (V := (cUS.{u} beta)ᶜ)
    (cDK p ha ha8)
    (cDP.{u} D₀ D₁ H beta)
    (mBT C p ha ha8 B₀ B₁ hB₀ hB₁)
    (mBU beta)
    (kbi C p ha ha8 B₀ B₁ hB₀ hB₁)
theorem aagM (x : cZ) :
    (f5q C p ha ha8 B₀ B₁ hB₀ hB₁ H beta).map x =
      (cDP.{u} D₀ D₁ H beta).map
        ((cDK p ha ha8).map x) := rfl
theorem aagT :
    (f5q C p ha ha8 B₀ B₁ hB₀ hB₁ H beta).closedBall =
      (cDP.{u} D₀ D₁ H beta).map ''
        (cDK p ha ha8).closedBall :=
  ka0 _ _ _ _ _
theorem aagU :
    (f5q C p ha ha8 B₀ B₁ hB₀ hB₁ H beta).closedBall ⊆
      (cUS beta)ᶜ := by
  rw [aagT]
  rintro _ ⟨x, hx, rfl⟩
  exact (cDP.{u} D₀ D₁ H beta).aoi.subset ⟨x,
    kbi C p ha ha8 B₀ B₁ hB₀ hB₁
      (cwb (cDK p ha ha8) hx), rfl⟩
theorem aagV :
    ((D₀).closedBall ∪ (D₁).closedBall)ᶜ \ (cDK p ha ha8).closedBall =
      efN C p ha ha8 B₀ B₁ hB₀ hB₁ := by
  change ((D₀).closedBall ∪ (D₁).closedBall)ᶜ ∩ (cDK p ha ha8).closedBallᶜ =
    ((bBj p).map '' Metric.ball 0 (3 / 2)) ∩
      ((D₀).closedBall ∪ (D₁).closedBall)ᶜ
  rw [aabr, Set.inter_comm]
theorem aagW :
    (f5q C p ha ha8 B₀ B₁ hB₀ hB₁ H beta).closedBallᶜ =
      (cDP.{u} D₀ D₁ H beta).map ''
        efN C p ha ha8 B₀ B₁ hB₀ hB₁ ∪
          cUS beta := by
  let F := cDP.{u} D₀ D₁ H beta
  let D := f5q C p ha ha8 B₀ B₁ hB₀ hB₁ H beta
  have hdiff : F.map '' efN C p ha ha8 B₀ B₁ hB₀ hB₁ =
      (cUS beta)ᶜ \ D.closedBall := by
    rw [← aagV C p ha ha8 B₀ B₁ hB₀ hB₁]
    exact qH2 (cDK p ha ha8) F
      (mBT C p ha ha8 B₀ B₁ hB₀ hB₁)
      (mBU beta)
      (kbi C p ha ha8 B₀ B₁ hB₀ hB₁)
  ext y
  constructor
  · intro hy
    by_cases hz : y ∈ cUS beta
    · exact Or.inr hz
    · exact Or.inl (hdiff.symm ▸ ⟨hz, hy⟩)
  · rintro (hy | hy)
    · exact (hdiff.subset hy).2
    · exact fun hD => aagU C p ha ha8 B₀ B₁ hB₀ hB₁ H beta hD hy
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
noncomputable def iLH (i : Fin (F.event T hT).w6) : Sym2 (dsJ F T hT) :=
  s(Sum.inl (ConnectedComponents.mk (P i).cDI),
    Sum.inr (ConnectedComponents.mk (P i).bDM))
theorem qJ5 (i : Fin (F.event T hT).w6) (x y : dsJ F T hT) :
    (f5s F T hT P).IsLink i x y ↔ iLH F T hT P i = s(x, y) :=
  (qJZ F T hT P i).isLink_iff_sym2_eq
structure dHt where
  graph : Qe (dsJ F T hT)
  aahA : graph ≤ iLF F T hT P
  acyclic : graph.IsAcyclic
  aahB : graph.Reachable = (iLF F T hT P).Reachable
theorem z9c : Nonempty (dHt F T hT P) := by
  obtain ⟨S, hle, aahC, hreach⟩ :=
    (iLF F T hT P).exists_isAcyclic_reachable_eq_le
  exact ⟨⟨S, hle, aahC, hreach⟩⟩
namespace dHt
variable {F T hT P} (S : dHt F T hT P)
theorem qJ6 (e : S.graph.edgeSet) :
    ∃ i, iLH F T hT P i = e.val := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective e.val
  change s(x, y) = e.val at hxy
  have hmem : s(x, y) ∈ S.graph.edgeSet := hxy.symm ▸ e.property
  have hadj : S.graph.Adj x y := S.graph.mem_edgeSet.mp hmem
  obtain ⟨i, hi⟩ := (qJ3 F T hT P x y).mp (S.aahA hadj)
  exact ⟨i, ((qJ5 F T hT P i x y).mp hi).trans hxy⟩
noncomputable def coG (e : S.graph.edgeSet) : Fin (F.event T hT).w6 :=
  Classical.choose (S.qJ6 e)
theorem kbm (e : S.graph.edgeSet) :
    iLH F T hT P (S.coG e) = e.val := Classical.choose_spec (S.qJ6 e)
theorem aaah {x y : dsJ F T hT} (h : S.graph.Adj x y) :
    (f5s F T hT P).IsLink (S.coG ⟨s(x, y), h⟩) x y :=
  (qJ5 F T hT P _ x y).mpr (S.kbm ⟨s(x, y), h⟩)
def fso : Set (Fin (F.event T hT).w6) := Set.range S.coG
def fr6 : Set (Fin (F.event T hT).w6) := S.fsoᶜ
theorem aaak (i : Fin (F.event T hT).w6) :
    ∃ p : S.graph.Walk
      (Sum.inl (ConnectedComponents.mk (P i).cDI))
      (Sum.inr (ConnectedComponents.mk (P i).bDM)), p.IsPath := by
  apply SimpleGraph.Reachable.exists_isPath
  rw [S.aahB]
  exact ((qJ3 F T hT P _ _).mpr
    ⟨i, qJZ F T hT P i⟩).reachable
end dHt
end PoincareMT.M38
end
section
open Set Topology
universe u
namespace PoincareMT.M38
theorem qGr
    (B C : ahm aqG.{u})
    (hdisjoint : Disjoint (frontier B.closedBall) (frontier C.closedBall))
    (p : aqG.{u}.carrier) (hpB : p ∉ B.closedBall) (hpC : p ∉ C.closedBall) :
    Disjoint B.closedBall C.closedBall ∨
      B.closedBall ⊆ C.closedBall ∨ C.closedBall ⊆ B.closedBall :=
  qEZ
    (bGR B 1 (by norm_num)).isClosed
    (bGR C 1 (by norm_num)).isClosed
    (iKI B).isPreconnected
    (aafE B).isPreconnected
    (f4V C).isPreconnected hdisjoint p hpB hpC
theorem aafk {I : Type*} [Finite I] [Nonempty I]
    (B : I → ahm aqG.{u})
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint (frontier (B i).closedBall) (frontier (B j).closedBall))
    (p : aqG.{u}.carrier) (hp : ∀ i, p ∉ (B i).closedBall) :
    ∃ i : I, ∀ j : I, j ≠ i →
      Disjoint (B i).closedBall (frontier (B j).closedBall) := by
  obtain ⟨i, hmin⟩ := Set.Finite.exists_minimalFor
    (fun k : I => (B k).closedBall) Set.univ (Set.toFinite Set.univ) Set.univ_nonempty
  refine ⟨i, ?_⟩
  intro j hji
  have hij : i ≠ j := Ne.symm hji
  have cW := hdisjoint i j hij
  rcases qGr (B i) (B j) cW p (hp i) (hp j) with
    hsep | hsub | hsub
  · exact hsep.mono_right
      (bGR (B j) 1 (by norm_num)).isClosed.frontier_subset
  · have hinner := iKv
      (bGR (B i) 1 (by norm_num)).isClosed hsub cW
    apply Set.disjoint_left.mpr
    intro x hx fq
    exact fq.2 (hinner hx)
  · have heq : (B i).closedBall = (B j).closedBall :=
      Set.Subset.antisymm (hmin.le_of_le (Set.mem_univ j) hsub) hsub
    obtain ⟨x, hx⟩ := (f4V (B i)).nonempty
    exact (Set.disjoint_left.mp cW hx (heq ▸ hx)).elim
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem aafM
    (hcount : 0 < (F.event T hT).w6) :
    Nonempty (aN6 F T hT P).carrier :=
  ⟨(cUQ F T hT P ⟨0, hcount⟩).map 0⟩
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
  (S R : Set (Fin (F.event T hT).w6)) (hSR : S ⊆ R)
noncomputable local instance afxn
    (U : Set (Fin (F.event T hT).w6)) :
    ChartedSpace cZ (by9 F T hT P U) :=
  fr9 F T hT P U
theorem aafS (j : efJ F T hT P S R) :
    letI : Nonempty (efL F T hT P S R hSR j) :=
      fsa F T hT P R (gQl F T hT P S R hSR j)
    letI := (efL F T hT P S R hSR j).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (eZT F T hT P S R hSR j) := by
  cases j with
  | inl y =>
      letI : Nonempty (blE F T hT P R (.inl y)) :=
        fsa F T hT P R (.inl y)
      letI := (blE F T hT P R
        (.inl y)).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      intro x
      let e := a9w F T hT P R (.inl y)
      let d : PartialDiffeomorph (𝓡 3) (𝓡 3)
          (blE F T hT P R (.inl y)) (aEE F T hT P R) ∞ := {
        toPartialEquiv := e.toPartialEquiv
        open_source := e.open_source
        open_target := e.open_target
        contMDiffOn_toFun := (gPR F T hT P R (.inl y)).1
        contMDiffOn_invFun := (gPR F T hT P R (.inl y)).2 }
      have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x :=
        ⟨d, by change x ∈ e.source; rw [eZF]; exact Set.mem_univ _,
          fun _ _ => rfl⟩
      have hi := mBD (F.slice (F.event T hT).kQ)
        (aEE F T hT P R) (aEE F T hT P S)
        (iKO F T hT P S R hSR) (e x)
      have ho := iKT F T hT P S
        (dfJ F T hT P S R hSR (e x))
      exact hd.comp (𝓡 3) (by9 F T hT P S)
        (hi.comp (𝓡 3) (by9 F T hT P S) ho)
  | inr a =>
      exact iKS F T hT P S (.inr a)
theorem aafT :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (efK F T hT P S R hSR) := by
  intro p
  obtain ⟨j, x, hx⟩ := Set.mem_iUnion.mp p.property
  letI : Nonempty (efL F T hT P S R hSR j) :=
    fsa F T hT P R (gQl F T hT P S R hSR j)
  letI := (efL F T hT P S R hSR j).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let q : efL F T hT P S R hSR j → bM9 F T hT P S R hSR :=
    fun z => ⟨dXi F T hT P S R hSR j z, Set.mem_iUnion.mpr ⟨j, Set.mem_range_self z⟩⟩
  have hq := qJk (aN5 F T hT P R)
    (bM9 F T hT P S R hSR) q x
    (iKS F T hT P R (gQl F T hT P S R hSR j) x)
  have heq : efK F T hT P S R hSR ∘ q =
      eZT F T hT P S R hSR j :=
    funext (iLw F T hT P S R hSR j)
  have h := hq.of_comp (f := efK F T hT P S R hSR) (by
    rw [heq]
    exact aafS F T hT P S R hSR j x)
  have hp : q x = p := Subtype.ext hx
  rwa [hp] at h
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A D : l5.{u}}
theorem qHL (B₀ B₁ : ahm A)
    (e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier D.carrier ∞) :
    e '' (B₀.closedBall ∪ B₁.closedBall)ᶜ =
      ((dXd B₀ e).closedBall ∪
        (dXd B₁ e).closedBall)ᶜ := by
  rw [Set.image_compl_eq (f := fun x => e x) e.bijective, Set.image_union,
    qHM, qHM]
noncomputable def aacJ (B₀ B₁ : ahm A)
    (e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier D.carrier ∞) :
    ak4 A D (B₀.closedBall ∪ B₁.closedBall)ᶜ
      ((dXd B₀ e).closedBall ∪
        (dXd B₁ e).closedBall)ᶜ where
  map := e
  inverse := e.symm
  aoi := qHL B₀ B₁ e
  axZ := by
    rw [← qHL B₀ B₁ e]
    exact e.symm_image_image _
  tA := fun x _ => e.symm_apply_apply x
  z7 := fun y _ => e.apply_symm_apply y
  agA := e.contMDiff.contMDiffOn
  yF := e.symm.contMDiff.contMDiffOn
theorem aacK
    (L : cZ ≃L[ℝ] cZ) {b R : ℝ}
    (hb : 0 < b) (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ z : aZ, ∀ t : ℝ, 1 < t → t < 1 + ε →
        aFY t ≤ 5 / 4 ∧
          R ≤ 4 / (b * aFY t * ‖L z.val‖) := by
  let M : ℝ := ‖(L : cZ →L[ℝ] cZ)‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let c : ℝ := min 1 (4 / (b * M * (R + 1)))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hn : {t : ℝ | aFY t < c} ∈ 𝓝 (1 : ℝ) :=
    (kap.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds
      (by change aFY 1 < c
          simpa only [mA2] using hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro z t ht htop
  have bxE : t ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht)]
    have hδ' := min_le_left δ (1 / 4)
    linarith
  have huc : aFY t < c := hball bxE
  have hu : 0 < aFY t := (fsh t).mpr ht
  have hu1 : aFY t < 1 := huc.trans_le (min_le_left _ _)
  have huR : aFY t < 4 / (b * M * (R + 1)) :=
    huc.trans_le (min_le_right _ _)
  have hprod : aFY t * (b * M * (R + 1)) < 4 :=
    (lt_div_iff₀ (by positivity)).mp huR
  have hnorm : ‖L z.val‖ ≤ M := by
    have h := (L : cZ →L[ℝ] cZ).le_opNorm z.val
    simp only [show ‖z.val‖ = 1 by simp, mul_one] at h
    exact h.trans (by dsimp only [M]; linarith)
  have fes : 0 < ‖L z.val‖ := norm_pos_iff.mpr (cDJ L z)
  have hq : 0 < b * aFY t * ‖L z.val‖ :=
    mul_pos (mul_pos hb hu) fes
  refine ⟨hu1.le.trans (by norm_num), (le_div_iff₀ hq).mpr ?_⟩
  calc
    R * (b * aFY t * ‖L z.val‖) ≤
        (R + 1) * (b * aFY t * M) :=
      mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_left hnorm (mul_pos hb hu).le) hq.le (by positivity)
    _ ≤ 4 := by nlinarith [hprod]
theorem aaca
    (B₀ B₁ : ahm aqG.{u})
    (hdisjoint : Disjoint (B₀.map '' Metric.ball 0 2) (B₁.map '' Metric.ball 0 2)) :
    ∃ C : ae2 (B₀.closedBall ∪ B₁.closedBall)ᶜ,
    ∃ a : vG,
    ∃ L₀ L₁ : cZ ≃L[ℝ] cZ,
    ∃ b r ε : ℝ,
      0 < b ∧ 0 < r ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ z : aZ, ∀ t : ℝ, 1 < t → t < 1 + ε →
        C.inverse (B₁.map (t • z.val)) = (a4P L₁ z, 1 - 1 / t)) ∧
      (∀ z : aZ, ∀ t : ℝ, 1 < t → t < 1 + ε →
        C.inverse (B₀.map (t • z.val)) =
          (cDN a L₀ z,
            1 - r * b * aFY t * ‖L₀ z.val‖ / 4)) := by
  obtain ⟨e, L₀, b, hderiv, hb, hb1, he0, hnormal, hfix⟩ :=
    aacL B₀
  let D₀ := dXd B₀ e
  let D₁ := dXd B₁ e
  let a := (B₀.map 0).down
  have hD : Disjoint (D₀.map '' Metric.ball 0 2) (D₁.map '' Metric.ball 0 2) := by
    dsimp only [D₀, D₁]
    rw [iLf, iLf]
    exact Set.disjoint_image_of_injective e.injective hdisjoint
  obtain ⟨K, L₁, r, R, hr, hrR, hinner, afxg, o9, afxh⟩ :=
    aacM (f5d D₀ D₁ hD)
  obtain ⟨ε, hε, iLg, aT9⟩ :=
    aacK L₀ hb (hr.trans hrR)
  let E := aacJ B₀ B₁ e
  let C := qED E (iLh D₀ D₁ hD K)
  have hcenter : (D₀.map 0).down = a := congrArg ULift.down he0
  have dL1 : ∀ x : cZ, ‖x‖ ≤ 5 / 4 →
      D₀.map x = ULift.up (blF (-a) (L₀ (b • x))) := hnormal
  refine ⟨C, a, L₀, L₁, b, r, ε, hb, hr, hε, iLg, ?_, ?_⟩
  · intro z t ht htop
    change (iLh D₀ D₁ hD K).inverse (D₁.map (t • z.val)) = _
    exact aacN D₀ D₁ hD K L₁ hinner z ht (by linarith)
  · intro z t ht htop
    change (iLh D₀ D₁ hD K).inverse (D₀.map (t • z.val)) = _
    obtain ⟨bJg, acH⟩ := aT9 z t ht htop
    exact aacO D₀ D₁ hD a L₀ hb hcenter dL1
      K o9 z ht (by linarith) bJg acH
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
def fsb (A : l5.{u}) :
    aAF (fun _ : Fin 1 => A) A where
  region := fun _ => Set.univ
  aKS := fun _ => isOpen_univ
  by2 := fun _ => isClosed_univ
  identify := fun _ => {
    map := id
    inverse := id
    aoi := Set.image_id _
    axZ := Set.image_id _
    tA := fun _ _ => rfl
    z7 := fun _ _ => rfl
    agA := contMDiff_id.contMDiffOn
    yF := contMDiff_id.contMDiffOn }
  pairwise_disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
  cover := Set.eq_univ_of_forall
    (fun x => Set.mem_iUnion.mpr ⟨0, Set.mem_univ x⟩)
theorem kaH {A C : l5.{u}}
    (h : Relation.ReflTransGen bhQ A C) (hC : Nonempty C.carrier) :
    Nonempty A.carrier := by
  rcases h.cases_head with heq | ⟨B, hstep, _⟩
  · exact heq.symm ▸ hC
  · obtain ⟨D, E, ⟨U⟩, ⟨S⟩⟩ := hstep
    exact ⟨(U.identify 0).map (S.aP1.map 0)⟩
noncomputable def aadH {n : ℕ} {pieces : Fin n → l5.{u}}
    {A : l5.{u}} (S : aAG pieces A)
    (D : l5.{u}) (hA : Nonempty A.carrier) (hD : Nonempty D.carrier) :
    aAG (Fin.append pieces (fun _ : Fin 1 => D))
      (a5Y A D) where
  initial := a5Y S.initial D
  disjoint_union := kaf S.disjoint_union (fsb D)
    (kaH S.operations hA) hD
  operations := kaI S.operations D
noncomputable def aaan {n : ℕ}
    {pieces : Fin n → l5.{u}} {A B C : l5.{u}}
    (S : aAG pieces A) (K : a66 A B C) :
    aAG (Fin.append pieces (fun _ : Fin 1 => B)) C :=
  (aadH S B ⟨K.aP1.map 0⟩ ⟨K.aYi.map 0⟩).tail
    ⟨A, B, ⟨qFH A B ⟨K.aP1.map 0⟩ ⟨K.aYi.map 0⟩⟩, ⟨K⟩⟩
def aaao {m n k : ℕ}
    {p : Fin m → l5.{u}}
    {q : Fin n → l5.{u}}
    {r : Fin k → l5.{u}} {A : l5.{u}}
    (S : aAG (Fin.append (Fin.append p q) r) A) :
    aAG (Fin.append p (Fin.append q r)) A := by
  let e := finCongr (Nat.add_assoc m n k).symm
  have heq : (fun i => Fin.append (Fin.append p q) r (e i)) =
      Fin.append p (Fin.append q r) := by
    funext i
    rw [Fin.append_assoc]
    change Fin.append p (Fin.append q r) (Fin.cast (Nat.add_assoc m n k) (e i)) =
      Fin.append p (Fin.append q r) i
    rfl
  exact heq ▸ S.mA9 e
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem kab
    {A : l5.{u}} (B : ahm A)
    {U : Set A.carrier} (hU : IsOpen U) (hBU : B.closedBall ⊆ U) :
    ∃ D : ahm A,
      D.closedBall = B.closedBall ∧ D.map 0 = B.map 0 ∧
        D.map '' Metric.ball 0 2 ⊆ U := by
  let V : Set cZ := Metric.ball 0 2 ∩ B.map ⁻¹' U
  have hV : IsOpen V :=
    (gPN B).isOpen_inter_preimage hU
  have hBV : Metric.closedBall (0 : cZ) 1 ⊆ V := by
    intro x hx
    exact ⟨Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hx,
      hBU (Set.mem_image_of_mem _ hx)⟩
  obtain ⟨a, ha, ha1, haV⟩ := ka9 (by norm_num : (0 : ℝ) < 1) hV hBV
  refine ⟨coE ha ha1 B,
    dW9 ha ha1 B,
    aafC ha ha1 B, ?_⟩
  rw [kba]
  rintro _ ⟨x, hx, rfl⟩
  exact (haV hx).2
theorem aafj
    {A : l5.{u}} (B : ahm A)
    {I : Type*} [Finite I] (f : I → A.carrier → A.carrier)
    (hf : ∀ i, Qg (f i))
    (hdisjoint : ∀ i, Disjoint B.closedBall (f i '' B.closedBall)) :
    ∃ D : ahm A,
      D.closedBall = B.closedBall ∧ D.map 0 = B.map 0 ∧
        ∀ i, Disjoint (D.map '' Metric.ball 0 2)
          (f i '' (D.map '' Metric.ball 0 2)) := by
  obtain ⟨U, hU, hBU, hsep⟩ := qJg
    (bGR B 1 (by norm_num)) f hf hdisjoint
  obtain ⟨D, hD, hcenter, hDU⟩ := kab B hU hBU
  exact ⟨D, hD, hcenter, fun i => (hsep i).mono hDU (Set.image_mono hDU)⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace Poincare.Topology.czc
variable (M : Type u) [Qc M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
noncomputable def aOU (g : PoincareMT.RiemannianMetric 3 M) :
    letI := chartedSpace M
    letI := isManifold M
    PoincareMT.RiemannianMetric 3 (TotalSpace M) := by
  let := chartedSpace M
  let := isManifold M
  exact g.atF (proj M) (isLocalDiffeomorph M)
theorem eRu (g : PoincareMT.RiemannianMetric 3 M) :
    letI := chartedSpace M
    letI := isManifold M
    ∀ (p : TotalSpace M) (u v : TangentSpace (𝓡 3) p),
      (aOU M g).inner p u v = g.inner (proj M p) u v := by
  let := chartedSpace M
  let := isManifold M
  intro p u v
  change g.inner (proj M p) (mfderiv (𝓡 3) (𝓡 3) (proj M) p u)
    (mfderiv (𝓡 3) (𝓡 3) (proj M) p v) = _
  rw [iJI]
  rfl
theorem zYs (g : PoincareMT.RiemannianMetric 3 M)
    (D : PoincareMT.aO g) :
    letI := chartedSpace M
    letI := isManifold M
    ∀ (p : TotalSpace M) (u v : TangentSpace (𝓡 3) p),
      (aOU M g).abj.oH p u v =
        D.oH (proj M p) u v := by
  let := chartedSpace M
  let := isManifold M
  intro p u v
  have h := (aOU M g).abj.cyk D
    (f := proj M) isOpen_univ (isLocalDiffeomorph M).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ p) u v
  rw [iJI] at h
  exact h
theorem tt5
    (g : PoincareMT.RiemannianMetric 3 M) (D : PoincareMT.aO g)
    (hsec : D.bR0) :
    letI := chartedSpace M
    letI := isManifold M
    (aOU M g).abj.bR0 := by
  let := chartedSpace M
  let := isManifold M
  intro p u v hu hv huv
  rw [eRu] at hu hv huv
  rw [zYs M g D]
  exact hsec (proj M p) u v hu hv huv
end Poincare.Topology.czc
end
